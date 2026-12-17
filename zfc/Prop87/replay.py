"""Replay Proposition 8.7 and its one-term negative control with Lean 4.36.

Usage: python3 Prop87/replay.py path/to/proof.ndjson output_dir
The proof and binaries are hashed at runtime. This checks replay and
corruption detection; it does not authenticate the source of the binaries.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

TARGET = "ZF.TypeCardinal.proposition_8_7"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
ACCEPT = {
    "leanchecker": r"Lean default kernel accepts the solution",
    "leanchecker-paranoid": r"Lean (?:default|paranoid) kernel accepts the solution",
    "lean4lean": r"checked [1-9]\d* declarations",
    "nanoda_bin": r"Checked [1-9]\d* declarations with no errors",
    "con-leche": r"con-leche: accepted [1-9]\d* declarations \(--verified\)",
    "con-ron": r"con-ron: accepted [1-9]\d* declarations \(--verified\)",
}


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def corrupt(proof, damaged):
    """Resolve the full Lean name and replace only the theorem body by 0 : Nat."""
    names = {0: ()}
    zero = change = None
    axioms = set()
    with proof.open("rb") as src, damaged.open("xb") as dst:
        head = next(src)
        if json.loads(head)["meta"]["lean"]["version"] != "4.36.0":
            raise ValueError("Expected a Lean 4.36.0 export")
        dst.write(head)
        for n, line in enumerate(src, 2):
            if b'"in"' in line:
                row = json.loads(line)
                if "in" in row:
                    node = row.get("str", row.get("num"))
                    names[row["in"]] = names[node["pre"]] + (node.get("str", node.get("i")),)
            if zero is None and b'"natVal"' in line:
                row = json.loads(line)
                if row.get("natVal") == "0":
                    zero = row["ie"]
            if b'"axiom"' in line:
                decl = json.loads(line).get("axiom")
                if decl is not None:
                    ax = ".".join(names[decl["name"]])
                    if decl["isUnsafe"] or ax not in AXIOMS:
                        raise ValueError(f"Unexpected axiom {ax}")
                    axioms.add(ax)
            if b'"thm"' in line:
                row = json.loads(line)
                thm = row.get("thm")
                if thm is not None and names[thm["name"]] == tuple(TARGET.split(".")):
                    if change is not None or zero is None or zero == thm["value"]:
                        raise ValueError("Cannot construct an unambiguous control")
                    change = {"target": TARGET, "line": n, "type": thm["type"],
                              "original_value": thm["value"], "replacement_value": zero}
                    thm["value"] = zero
                    line = json.dumps(row, separators=(",", ":")).encode() + b"\n"
            dst.write(line)
    if change is None or axioms != AXIOMS:
        raise ValueError(f"Missing {TARGET} or unexpected axiom set: {sorted(axioms)}")
    return change


def verdict(name, negative, code, text):
    accepted = re.search("^" + ACCEPT[name] + "$", text, re.M)
    if not negative:
        return code == 0 and bool(accepted) and "PANIC" not in text
    if accepted:
        return False
    if name == "nanoda_bin":
        # NanoDa uses a Rust assertion failure instead of printing the theorem name.
        return (code == 101 and "panicked at src/tc.rs:" in text and
                "assertion failed: self.def_eq(u, v)" in text)
    if code != 1:
        return False
    # Lean4Lean can recover from this pretty-printer warning on a bad term.
    # Require the actual named kernel mismatch even in that case.
    for line in text.splitlines():
        if "PANIC" in line and not (
            name == "lean4lean" and "Lean.EnvExtension.getStateImpl" in line
            and "invalid environment extension has been accessed" in line
        ):
            return False
    if name.startswith("con-"):
        return ("type mismatch" in text and "(--verified)" in text and
                bool(re.search(r"\[at (?:theorem|thm) " + re.escape(TARGET) + r",", text)))
    return (f"declaration type mismatch, '{TARGET}' has type" in text and
            "but it is expected to have type" in text and
            bool(re.search(r"^\s*Nat\s*$", text, re.M)))


def replay(name, binary, tool_hash, path, proof_hash, work, output, negative):
    test = "negative" if negative else "positive"
    cfg = work / f"{test}.json"
    commands = {
        "leanchecker": ["--from-export", path],
        "leanchecker-paranoid": ["--from-export", path],
        "lean4lean": ["--import", path],
        "nanoda_bin": [cfg],
        "con-leche": ["--verified", "--jobs=2", path],
        "con-ron": ["--verified", "--jobs=2", path],
    }
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1", LEAN_NUM_THREADS="2")
    if negative and name == "lean4lean":
        env.pop("LEAN_ABORT_ON_PANIC")
    start = time.monotonic()
    result = subprocess.run([binary, *commands[name]], env=env, capture_output=True,
                            text=True, errors="replace", timeout=1200)
    seconds = round(time.monotonic() - start, 2)
    text = result.stdout + "\n" + result.stderr
    ok = (verdict(name, negative, result.returncode, text) and
          digest(path) == proof_hash and digest(binary) == tool_hash)
    status = f"{name} exit={result.returncode} seconds={seconds}"
    (output / f"{name}-{test}.txt").write_text(
        f"{status}\ntool_sha256 {tool_hash}\ninput_sha256 {proof_hash}\n{text}", encoding="utf-8")
    print("PASS" if ok else "FAIL", test, status, flush=True)
    return {"tool": name, "test": test, "exit": result.returncode, "seconds": seconds,
            "input_sha256": proof_hash, "tool_sha256": tool_hash, "passed": ok}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, choices=[1, 2, 3], default=2)
    a = parser.parse_args()
    proof = a.proof.resolve(strict=True)
    output = a.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.36.0," not in version:
        raise SystemExit(f"Expected Lean 4.36.0, found {version}")
    print(version, flush=True)
    tools = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    hashes = {name: digest(tools / name) for name in ACCEPT}
    original = digest(proof)
    print("Original SHA-256", original, flush=True)
    with tempfile.TemporaryDirectory(prefix="prop87-") as tmp:
        work = Path(tmp)
        bad = work / "bad.ndjson"
        control = corrupt(proof, bad)
        altered = digest(bad)
        if altered == original or digest(proof) != original:
            raise SystemExit("Control integrity check failed")
        print(f"Control replaces {TARGET} proof by 0 : Nat at line {control['line']}", flush=True)
        print("Control SHA-256", altered, flush=True)
        results = []
        with ThreadPoolExecutor(max_workers=a.jobs) as pool:
            for test, path, sha in [("positive", proof, original), ("negative", bad, altered)]:
                config = {"export_file_path": str(path), "permitted_axioms": sorted(AXIOMS),
                          "nat_extension": True, "string_extension": True,
                          "unpermitted_axiom_hard_error": True, "print_success_message": True,
                          "pp_to_stdout": True}
                (work / f"{test}.json").write_text(json.dumps(config))
                pending = [pool.submit(replay, name, tools / name, hashes[name], path, sha,
                                       work, output, test == "negative") for name in ACCEPT]
                results.extend(task.result() for task in pending)
        if digest(proof) != original or digest(bad) != altered:
            raise SystemExit("A replay input changed")
    report = {"version": version, "control": control, "results": results}
    (output / "replay.json").write_text(json.dumps(report, indent=2) + "\n")
    if not all(r["passed"] for r in results):
        raise SystemExit(f"Unexpected kernel result. Inspect logs in {output}")
    print(f"PASS all six accepted the proof and rejected the damaged term in {TARGET}")


if __name__ == "__main__":
    main()
