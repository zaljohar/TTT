"""Source hygiene, module coverage, and parse checks for exported sentences.
This is a diagnostic. The theorem proofs use neither Python nor these files.
"""
import pathlib
import re
from collections import Counter

root = pathlib.Path(__file__).resolve().parent.parent
modules = sorted((root / "ZF").glob("*.lean"))
direct = sorted((root / "Direct").glob("*.lean"))
expected = {"import ZF." + p.stem for p in modules}
assert set((root / "ZF.lean").read_text().splitlines()) == expected
print(f"PASS module coverage of {len(modules)} ZF modules")
for p in modules + direct + [root / "ZF.lean", root / "Direct.lean"]:
    text = p.read_text()
    bad = re.search(r"\b(?:sorry|sorryAx|admit|native_decide|implemented_by|unsafe)\b"
                    r"|^\s*(?:(?:private|protected|public)\s+)?(?:axiom|opaque)\s", text, re.M)
    if bad:
        raise ValueError(f"{p.name} unexpected token {bad.group(0)!r}")
print("PASS source screen for proof placeholders, new axioms and selected escape mechanisms")
for path in sorted((root / "formulas").glob("*.prefix")):
    pending = ["read"]
    active = Counter()
    nodes = 0
    for line in path.read_text().splitlines():
        while pending and pending[-1] != "read":
            active[pending.pop()] -= 1
        assert pending and pending.pop() == "read"
        op, *args = line.split()
        assert all(arg.isdigit() for arg in args)
        nodes += 1
        if op == "ex":
            assert len(args) == 1
            active[args[0]] += 1
            pending.extend([args[0], "read"])
        elif op == "imp":
            assert not args
            pending.extend(["read", "read"])
        elif op in {"mem", "eq"}:
            assert len(args) == 2 and all(active[i] > 0 for i in args)
        else:
            assert op == "false" and not args
    assert "read" not in pending
    print(f"PASS {path.name} is one closed pure formula of {nodes} nodes")
