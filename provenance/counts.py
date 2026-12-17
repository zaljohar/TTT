"""Count NDJSON declaration objects and embedded constructor/recursor records."""
from collections import Counter
import json
from pathlib import Path

kinds = {"def", "thm", "opaque", "axiom", "quot", "inductive"}
for file in ("frozen/statements.ndjson", "frozen/proof.ndjson", "frozen/altered-control.ndjson"):
    names = {0: ""}
    counts = Counter()
    axioms = []
    with Path(file).open() as stream:
        for line in stream:
            obj = json.loads(line)
            if "in" in obj:
                component = obj["str"] if "str" in obj else obj["num"]
                prefix = names[component["pre"]]
                suffix = component["str"] if "str" in component else str(component["i"])
                names[obj["in"]] = prefix + ("." if prefix else "") + suffix
            for kind in obj.keys() & kinds:
                counts[kind] += 1
                if kind == "inductive":
                    for subkind in ("types", "ctors", "recs"):
                        counts[subkind] += len(obj[kind][subkind])
                if kind == "axiom":
                    axioms.append(names[obj[kind]["name"]])
    expected = {"propext", "Classical.choice", "Quot.sound"}
    if file != "frozen/proof.ndjson":
        expected.add("sorryAx")
    if set(axioms) != expected or len(axioms) != len(expected):
        raise ValueError((file, axioms))
    objects = sum(counts[kind] for kind in kinds)
    records = sum(counts.values()) - counts["inductive"]
    print(file)
    print("  counts", dict(sorted(counts.items())))
    print("  axiom names", axioms)
    print("  expanded constant records", records)
    print("  top-level declaration objects", objects)
    print("  top-level objects with Quot grouped", objects - counts["quot"] + 1)
    print("  top-level objects excluding Quot", objects - counts["quot"])
