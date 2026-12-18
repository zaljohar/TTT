#!/usr/bin/env python3
"""Cross-check proof graph edges against the official Lean 4.36 NDJSON export.

Usage: python3 verify_export.py safe.ndjson extract.ndjson

Adapted from zaljohar/HANSON-PROOF, Berkeley graph at 2acf73eb23790325b2a407e41bb2b721b27c1e83.
The sibling roots.ndjson file selects the safe local declarations in a second
environment. This reader decodes all direct references from the official
export independently of Extract.lean. Kernel replay is separate.
"""

import argparse
import hashlib
import json
import re
from array import array
from pathlib import Path


# Lean 4.36 Init.Meta.Defs (isIdFirst, isIdRest) and Init.Data.ToString.Name.
# Keep numeric components distinct from strings when removing private prefixes.
_LETTERS = (
    r"A-Za-z_\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2"
    r"\u03a4-\u03a9\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f"
    r"\U0001d49c-\U0001d59f\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
)
_ID = re.compile(
    rf"[{_LETTERS}][{_LETTERS}0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c]*"
)


def _render(parts):
    last = next((p for p in reversed(parts) if isinstance(p, str)), "")
    raw = (last in ("_hyg", "_inaccessible") or "✝" in last
           or str(parts[0]).startswith(("?", "#")))
    return ".".join(
        str(p) if raw or isinstance(p, int) or _ID.fullmatch(p) or "»" in p
        else f"«{p}»" for p in parts
    )


_FIELDS = {
    "app": ("fn", "arg"),
    "lam": ("type", "body"),
    "forallE": ("type", "body"),
    "letE": ("type", "value", "body"),
    "mdata": ("expr",),
    "proj": ("struct",),
    "const": (),
    # Literals have no syntactic constant occurrences. Lean's exporter may
    # separately emit support declarations for literal reduction.
    "bvar": (), "sort": (), "strVal": (), "natVal": (),
}
_KINDS = {"thm": "theorem", "def": "definition", "axiom": "axiom",
          "opaque": "opaque", "quot": "quotient"}
_BLOCK = {"types": "inductive", "ctors": "constructor", "recs": "recursor"}


class _Export:
    """Store only child links, not the expanded dependencies at every subterm."""

    def __init__(self):
        self.parts = {0: ()}
        self.names = {}
        self.declarations = {}
        self.starts = array("I", [0])
        self.links = array("i")
        self.sha = hashlib.sha256()

    def _expression(self, rec):
        index = rec.pop("ie")
        if index != len(self.starts) - 1 or len(rec) != 1:
            raise ValueError(f"Malformed or out-of-order expression {index}")
        kind, val = rec.popitem()
        for key in _FIELDS[kind]:
            child = val[key]
            if not 0 <= child < index:
                raise ValueError(f"Invalid child {child} of expression {index}")
            self.links.append(child)
        # Negative links encode constant names. Projections count the type
        # name and also descend into the structure argument.
        if kind in ("const", "proj"):
            target = val["name" if kind == "const" else "typeName"]
            if target not in self.names:
                raise ValueError(f"Unknown name index {target}")
            self.links.append(-target)
        self.starts.append(len(self.links))

    def _declaration(self, kind, info):
        key = info["name"]
        name = self.names[key]
        if name in self.declarations:
            raise ValueError(f"Duplicate exported declaration {name}")
        self.declarations[name] = kind, info

    def read(self, path):
        with Path(path).open("rb") as stream:
            for number, line in enumerate(stream, 1):
                self.sha.update(line)
                try:
                    rec = json.loads(line)
                    if number == 1:
                        if rec["meta"]["lean"]["version"] != "4.36.0":
                            raise ValueError("Expected Lean 4.36.0")
                        if rec["meta"]["format"]["version"] != "3.1.0":
                            raise ValueError("Expected Lean export format 3.1.0")
                    elif "ie" in rec:
                        self._expression(rec)
                    elif "in" in rec:
                        key = rec["in"]
                        if key != len(self.parts):
                            raise ValueError(f"Malformed name index {key}")
                        val = rec.get("num") or rec["str"]
                        part = val["i"] if "i" in val else val["str"]
                        parts = self.parts[val["pre"]] + (part,)
                        self.parts[key] = parts
                        self.names[key] = _render(parts)
                    elif "il" in rec:
                        continue  # universe parameters cannot refer to constants
                    elif "inductive" in rec:
                        for tag, kind in _BLOCK.items():
                            for info in rec["inductive"][tag]:
                                self._declaration(kind, info)
                    else:
                        if len(rec) != 1:
                            raise ValueError("Unexpected export record")
                        tag, info = rec.popitem()
                        self._declaration(_KINDS[tag], info)
                except (KeyError, ValueError, IndexError, TypeError) as exc:
                    raise ValueError(f"{path}:{number}: {exc}") from exc

    def dependencies(self, root):
        if not 0 <= root < len(self.starts) - 1:
            raise ValueError(f"Missing expression {root}")
        pending = [root]
        seen = set()
        found = set()
        while pending:
            index = pending.pop()
            if index in seen:
                continue
            seen.add(index)
            for ref in self.links[self.starts[index]:self.starts[index + 1]]:
                if ref < 0:
                    found.add(self.names[-ref])
                else:
                    pending.append(ref)
        return found

    def edges(self, name):
        kind, info = self.declarations[name]
        types = self.dependencies(info["type"])
        values = set()
        extra = set()
        if kind in ("theorem", "definition", "opaque"):
            values = self.dependencies(info["value"])
        elif kind == "inductive":
            extra.update(self.names[i] for i in info["ctors"])
        elif kind == "constructor":
            # ConstantInfo.getUsedConstantsAsSet records the constructor itself.
            extra.add(name)
        elif kind == "recursor":
            extra.update(self.names[i] for i in info["all"])
            for rule in info["rules"]:
                extra.add(self.names[rule["ctor"]])
                extra.update(self.dependencies(rule["rhs"]))
        return {"typeDeps": types, "valueDeps": values, "extraDeps": extra}


def _same(label, expected, actual):
    if actual != expected:
        missing = sorted(expected - actual)
        extra = sorted(actual - expected)
        raise ValueError(
            f"{label}: missing {len(missing)} {missing[:6]!r}, "
            f"unexpected {len(extra)} {extra[:6]!r}"
        )


def verify(path, nodes):
    """Validate every project declaration and its full dependency closure.

    LeanExport emits whole inductive blocks even if only one member occurs
    in the graph. Compute reachability from the project's roots using the
    export alone, so extra exported siblings do not create spurious edges.
    """
    export = _Export()
    export.read(path)
    project = {name for name, row in nodes.items() if row["project"]}
    roots = {}
    excluded = set()
    with Path(path).with_name("roots.ndjson").open("rb") as stream:
        for record in map(json.loads, stream):
            module = record["module"]
            if module in roots or module.split(".")[0] not in {"Direct", "ZF", "Prop87"}:
                raise ValueError(f"Unexpected or duplicate module {module}")
            roots[module] = set(record["roots"])
            excluded.update(record["excluded"])
    for family in ("Direct", "ZF", "Prop87"):
        if family not in roots:
            raise ValueError(f"Missing umbrella module {family}")
    declared = set().union(*roots.values())
    _same("Project declarations", declared, project)
    for name in project:
        if name not in roots.get(nodes[name]["module"], set()):
            raise ValueError(f"Unexpected source module for {name}")
    if excluded.intersection(nodes):
        raise ValueError("Excluded unsafe or partial declaration occurs in the graph")
    if not declared.issubset(export.declarations):
        raise ValueError(f"Missing exported declarations: {sorted(declared - set(export.declarations))[:4]}")
    groups = {}
    for family in ("Direct", "ZF", "Prop87"):
        local = [v for k, v in roots.items() if k.split(".")[0] == family]
        groups[family] = {"modules": len(local), "distinct": len(set().union(*local)),
                          "occurrences": sum(map(len, local))}
    report = {
        "status": "pass",
        "sha256": export.sha.hexdigest(),
        "expressions": len(export.starts) - 1,
        "exportedDeclarations": len(export.declarations),
        "projectDeclarations": len(project),
        "modules": len(roots),
        "components": groups,
        "excluded": len(excluded),
        "projectTheorems": 0,
        "theoremTypeEdges": 0,
        "theoremProofEdges": 0,
        "checkedEdges": dict.fromkeys(("typeDeps", "valueDeps", "extraDeps"), 0),
    }
    pending = list(declared)
    checked = set()
    while pending:
        name = pending.pop()
        if name in checked:
            continue
        checked.add(name)
        if name not in nodes:
            raise ValueError(f"Missing extracted dependency {name}")
        row = nodes[name]
        kind, _ = export.declarations[name]
        if row["name"] != name or row["kind"] != kind:
            raise ValueError(f"{name}: expected {kind}, got {row['name']} ({row['kind']})")
        edges = export.edges(name)
        for category, expected in edges.items():
            if not isinstance(row[category], list):
                raise ValueError(f"{name} {category}: expected a list")
            actual = set(row[category])
            if len(actual) != len(row[category]):
                raise ValueError(f"{name} {category}: duplicate dependency")
            _same(f"{name} {category}", expected, actual)
            report["checkedEdges"][category] += len(expected)
            for dep in expected:
                if dep not in export.declarations:
                    raise ValueError(f"{name}: dependency {dep} absent from export")
                pending.append(dep)
        if kind == "theorem" and name in project:
            report["projectTheorems"] += 1
            report["theoremTypeEdges"] += len(edges["typeDeps"])
            report["theoremProofEdges"] += len(edges["valueDeps"])
    _same("Reachable declarations", checked, set(nodes))
    report["reachableDeclarations"] = len(checked)
    report["exportOnlyDeclarations"] = len(export.declarations) - len(checked)
    if not report["projectTheorems"]:
        raise ValueError("No project theorems in export")
    # Reconstruct axiom sets independently via the reverse graph. This also
    # handles cycles between a type, its constructors and its recursors.
    actual_axioms = {n for n in checked if nodes[n]["kind"] == "axiom"}
    _same("Foundational axioms", {"Classical.choice", "Quot.sound", "propext"}, actual_axioms)
    parents = {n: set() for n in checked}
    for n in checked:
        for field in ("typeDeps", "valueDeps", "extraDeps"):
            for dep in nodes[n][field]:
                parents[dep].add(n)
    used = {n: set() for n in checked}
    for axiom in actual_axioms:
        todo = [axiom]
        while todo:
            current = todo.pop()
            if axiom not in used[current]:
                used[current].add(axiom)
                todo.extend(parents[current])
    for name in project:
        _same(f"Axioms for {name}", used[name], set(nodes[name]["axioms"]))
    report["axioms"] = sorted(actual_axioms)
    report["verifiedAxiomSets"] = len(project)
    for root in ("Direct.end_to_end", "ZF.zfc_proves_con_nf", "ZF.TypeCardinal.proposition_8_7"):
        if root not in project or nodes[root]["kind"] != "theorem":
            raise ValueError(f"Missing theorem {root}")
        _same(f"Endpoint axioms for {root}", actual_axioms, used[root])
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("extract", type=Path)
    args = parser.parse_args()
    nodes = {}
    try:
        with args.extract.open("rb") as stream:
            for row in map(json.loads, stream):
                name = row["name"]
                if name in nodes:
                    raise ValueError(f"Duplicate extracted declaration {name}")
                nodes[name] = row
        report = verify(args.export, nodes)
    except (OSError, KeyError, ValueError, TypeError) as exc:
        parser.error(str(exc))
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()

