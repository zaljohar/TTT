"""Read exact theorem types from Lean's NDJSON export, independently of the source project."""
from pathlib import Path
import json
import sys

path = Path(sys.argv[1])
names = {0: ""}
types = {}
axioms = set()
expressions = {}
required = {
    "ZF.zfc_proves_con_nf": "ZF.Code.NFConsistency",
    "ZF.Code.Route.zfc_con_nf": "ZF.Code.NFConsistency",
    "ZF.Code.Route.pure_assembly": "ZF.Code.Route.Assembly",
    "ZF.Code.Route.pure_transfer": "ZF.Code.Route.Transfer",
    "ZF.Code.Route.zfc_all_bounds": "ZF.Code.Finite.AllBounds",
    "ZF.Beth.pure_construction": "ZF.Beth.Construction",
    "ZF.Beth.pure_bounded_model": "ZF.Beth.BoundedExistence",
    "ZF.Beth.zfc_no_nf_refutation": "ZF.Code.NoNFRefutation",
}
with path.open("rb") as stream:
    header = json.loads(next(stream))["meta"]
    assert header["lean"]["version"] == "4.36.0"
    for line in stream:
        if not any(t in line for t in (b'"in":', b'"const":', b'"app":', b'"axiom":', b'"thm":', b'"def":')):
            continue
        obj = json.loads(line)
        if "in" in obj:
            item = obj.get("str", obj.get("num"))
            prefix = names[item["pre"]]
            names[obj["in"]] = (prefix + "." if prefix else "") + str(item.get("str", item.get("i")))
        if "const" in obj:
            name = names[obj["const"]["name"]]
            if name.startswith(("Direct.", "ZF.BethCalibration.", "ZF.BethCardinal.", "ZFSet.")):
                raise ValueError(name)
            if name in ("ZF.Proves", "ZF.PureZFC") or name in required.values():
                expressions[obj["ie"]] = name
        if "app" in obj:
            f, x = obj["app"]["fn"], obj["app"]["arg"]
            if f in expressions and x in expressions:
                expressions[obj["ie"]] = (expressions[f], expressions[x])
        if "axiom" in obj:
            assert not obj["axiom"]["isUnsafe"]
            axioms.add(names[obj["axiom"]["name"]])
        if "def" in obj:
            assert obj["def"]["safety"] == "safe"
        if "thm" in obj:
            item = obj["thm"]
            name = names[item["name"]]
            if name in required:
                assert name not in types
                types[name] = expressions.get(item["type"])
assert axioms == {"propext", "Classical.choice", "Quot.sound"}
print("PASS export axiom set", sorted(axioms))
for name, sentence in required.items():
    assert types.get(name) == (("ZF.Proves", "ZF.PureZFC"), sentence), (name,types.get(name))
    print("PASS", name, "has exact type ZF.Proves ZF.PureZFC", sentence)
