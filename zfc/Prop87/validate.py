"""Independent checks on the inventory, printed axiom reports and two replays."""
from pathlib import Path
import hashlib
import json
import re
import sys

def require(condition, message):
    if not condition:
        raise SystemExit(message)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def manifest(path):
    return {item: h for h,item in (row.split() for row in Path(path).read_text().splitlines())}

def screen():
    paths = [Path("Prop87.lean")] + sorted(Path("Prop87").glob("*.lean"))
    require(len(paths) == 11, "Unexpected module inventory")
    for path in paths:
        if path.name == "Audit.lean":
            continue  # IO program for walking the imported environment, outside the proof.
        bad = re.search(r"\b(?:sorry|sorryAx|admit|native_decide|implemented_by|unsafe)\b"
                        r"|^\s*(?:(?:private|protected|public)\s+)?(?:axiom|opaque)\s", path.read_text(), re.M)
        require(not bad, f"Unexpected declaration or token in {path}: {bad}")
    print("PASS source screen of the proof, statement checks and semantic tests")

def proof(out):
    names = Path("Prop87/targets.txt").read_text().splitlines()
    require(len(names) == len(set(names)) == 11, "Wrong target inventory")
    expected = {"propext", "Classical.choice", "Quot.sound"}
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", (out/"statements.log").read_text())
    require([n for n,_ in reports] == names and all(set(a.split(", ")) == expected for _,a in reports),
            "Missing or unexpected axiom report")
    path = out/"proof.ndjson"
    sha = digest(path)
    require(sha == manifest("Prop87/Exports.sha256")["proof.ndjson"], "Wrong proof export digest")
    prefixes = {0:()}
    targets, axioms = [], set()
    with path.open("rb") as f:
        for line in f:
            if b'"in":' in line:
                obj = json.loads(line)
                if "in" in obj:
                    node = obj.get("str",obj.get("num"))
                    prefixes[obj["in"]] = prefixes[node["pre"]] + (str(node.get("str",node.get("i"))),)
            if b'"thm":' in line or b'"axiom":' in line:
                obj = json.loads(line)
                for k in ("thm","axiom"):
                    if k not in obj:
                        continue
                    d = obj[k]
                    name = ".".join(prefixes[d["name"]])
                    if k == "axiom":
                        axioms.add(name)
                    elif name in names:
                        require("value" in d and name not in targets, "Bad theorem record " + name)
                        targets.append(name)
    require(axioms == expected and set(targets) == set(names), "Unexpected axioms or theorem inventory")
    print(sha, " proof.ndjson")
    print("PASS exact solution digest, eleven theorem bodies and eleven axiom reports")

def controls(out):
    tools = manifest("TOOLS.sha256")
    exports = manifest("Prop87/Exports.sha256")
    checks = json.loads((out/"controls/replay.json").read_text())
    require(checks["control"]["target"] == "ZF.TypeCardinal.proposition_8_7", "Wrong control target")
    remaining = {(name,kind) for name in tools for kind in ("positive","negative")}
    require(len(remaining)==12, "Incorrect checker count")
    for row in checks["results"]:
        name,kind = row["tool"],row["test"]
        remaining.remove((name,kind))
        proof = exports["proof.ndjson" if kind == "positive" else "damaged.ndjson"]
        require(row["passed"] and row["tool_sha256"] == tools[name] and row["input_sha256"] == proof,
                f"Unexpected result or hash for {name} on {kind}")
        require((out/"controls"/f"{name}-{kind}.txt").is_file(), "Missing diagnostic")
    require(not remaining, "Missing checker evidence")
    print("PASS six accepted the pinned export and six rejected the pinned damaged proof")

if __name__ == "__main__":
    if sys.argv[1:] == ["screen"]:
        screen()
    else:
        {"proof":proof,"controls":controls}[sys.argv[1]](Path(sys.argv[2]))
