"""Read the lean4export term graph for paper 03 and check the evidence from the reader.

This is a dependency audit, independent of Lean's reporting commands. Use the
HeatStatements.ndjson from check_external_kernels.py. Nanoda performs type checking.
"""
from __future__ import annotations

import argparse
from array import array
from collections import defaultdict
import csv
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PREFIXES = ("PolarHeat.", "ClassificationStatement.", "_private.PolarHeat.",
            "_private.ClassificationStatement.")
# Lean also generated nine equation and congruence lemmas in the
# namespaces of the library constants they describe.
GENERATED = {
    "ContinuousMap.toLp.congr_simp", "IsContMDiffRiemannianBundle.congr_simp",
    "IsZLattice.congr_simp", "LinearEquiv.smulOfNeZero.congr_simp",
    "MeasureTheory.Measure.addHaar.congr_simp", "MeasureTheory.measureUnivNNReal.eq_1",
    "Metric.sphere.eq_1", "UnitAddTorus.mFourierCoeff.eq_1", "VectorField.mlieBracket.eq_1",
}
# Digest of the sorted proof and value references from StatementAudit.lean,
# omitting runtime-only companions. Pass --lean-report for a row-by-row comparison.
REFERENCES = "34c44d79dc6b928a8a7030b1e67b8585ea7e4686dd86e7bf050b94dce0321fb6"
LIBRARY_TARGET = "IsCoveringMap.monodromy_eq_of_map_eq"


def require(condition, explanation):
    if not condition:
        raise SystemExit(explanation)


@dataclass(slots=True)
class Declaration:
    name: str
    kind: str
    signature: set[int]
    body: set[int]


class Expressions:
    """Three signed integers per expression. Positive children are one-based.
    Zero denotes no child and negative integers denote constant name IDs.
    A timestamp array avoids clearing a large visited set at each traversal.
    """

    def __init__(self):
        self.nodes = array("i", [0, 0, 0])
        self.seen = array("I", [0])
        self.clock = 0

    def add(self, row):
        index = row.pop("ie")
        if index + 1 != len(self.seen):
            raise SystemExit(f"Unexpected expression ID {index}")
        (kind, obj), = row.items()
        a = b = c = 0
        if kind == "const":
            a = -obj["name"]
        elif kind == "app":
            a, b = obj["fn"] + 1, obj["arg"] + 1
        elif kind in ("forallE", "lam"):
            a, b = obj["type"] + 1, obj["body"] + 1
        elif kind == "letE":
            a, b, c = obj["type"] + 1, obj["value"] + 1, obj["body"] + 1
        elif kind == "proj":
            # Only the projected expression contributes constant nodes.
            a = obj["struct"] + 1
        elif kind not in ("bvar", "sort", "natVal", "strVal"):
            raise SystemExit(f"Unhandled expression {kind}")
        if a > index or b > index or c > index:
            raise SystemExit(f"Forward expression reference at {index}")
        self.nodes.extend((a, b, c))
        self.seen.append(0)

    def refs(self, root):
        self.clock += 1
        now, seen, nodes = self.clock, self.seen, self.nodes
        todo, out = [root + 1], set()
        while todo:
            i = todo.pop()
            if seen[i] == now:
                continue
            seen[i] = now
            p = 3 * i
            a = nodes[p]
            if a < 0:
                out.add(-a)
            elif a:
                todo.append(a)
                if nodes[p + 1]:
                    todo.append(nodes[p + 1])
                    if nodes[p + 2]:
                        todo.append(nodes[p + 2])
        return out


def read_export(path):
    expr = Expressions()
    names = [""]
    declarations = {}

    def record(kind, obj):
        uid = obj["name"]
        require(uid not in declarations, f"Repeated declaration {names[uid]}")
        refs = expr.refs(obj["type"]) if kind != "quot" else set()
        if kind == "inductive":
            refs.update(obj["ctors"])
        body = expr.refs(obj["value"]) if kind in ("def", "thm", "opaque") else set()
        declarations[uid] = Declaration(names[uid], kind, refs, body)

    with path.open(encoding="utf-8") as src:
        meta = json.loads(next(src))["meta"]
        require(meta["format"]["version"] == "3.1.0" and meta["lean"]["version"] == "4.32.2",
                "Unexpected export format or toolchain")
        for line in src:
            row = json.loads(line)
            if "ie" in row:
                expr.add(row)
            elif "in" in row:
                require(len(names) == row["in"], "Unexpected name ID")
                obj = row.get("str") or row["num"]
                prefix = names[obj["pre"]]
                atom = obj["str"] if "str" in obj else str(obj["i"])
                names.append((prefix + "." if prefix else "") + atom)
            elif "il" in row:
                # Universe levels cannot refer to declarations.
                continue
            elif "inductive" in row:
                for field, kind in [("types", "inductive"), ("ctors", "ctor"), ("recs", "rec")]:
                    for obj in row["inductive"][field]:
                        record(kind, obj)
            else:
                (kind, obj), = row.items()
                require(kind in ("thm", "def", "opaque", "axiom", "quot"), f"Unknown entry {kind}")
                record(kind, obj)
    print(f"Read {len(expr.seen)-1} expression nodes and {len(declarations)} declarations.")
    return declarations


PROPEXT_ONLY = {
    "PolarHeat.Exceptional.Table.residues",
    "PolarHeat.Exceptional.Table.columns_six",
    "PolarHeat.Exceptional.Table.columns_seven",
    "PolarHeat.Exceptional.Table.columns_eight",
    "PolarHeat.Exceptional.Table.balanced",
    "PolarHeat.Exceptional.Table.prices",
    "PolarHeat.Exceptional.Diagram.counts",
    "PolarHeat.Exceptional.Ray.bins6",
    "PolarHeat.Exceptional.Ray.bins7",
}


def file_rows(name):
    with (HERE / name).open(encoding="utf-8") as src:
        return list(csv.DictReader(src, delimiter="\t"))


def printed(name):
    return re.findall(r"^#print axioms (\S+)$", (LEAN / name).read_text(encoding="utf-8"), re.M)


def selected(index):
    audited = printed("Audit.lean")
    readers = {"ClassificationStatement." + x for x in printed("ClassificationStatement.lean")}
    tests = readers | set(audited)
    require(len(readers) == 196 and len(audited) == 1320 and len(tests) == 1516,
            "Unexpected set of axiom tests")
    require(tests <= index.keys(), "An audit target is missing from the export")
    return readers, {index[n] for n in tests}


def check_axioms(graph, targets):
    """Compute the reverse closure of each postulate through types and terms."""
    postulates = {k.name: i for i, k in graph.items() if k.kind == "axiom"}
    require(postulates.keys() == AXIOMS, f"Unexpected postulates {postulates}")
    reverse = defaultdict(list)
    for i, node in graph.items():
        for ref in node.signature | node.body:
            reverse[ref].append(i)
    require(reverse.keys() <= graph.keys(), "Unresolved constant references")
    observed = {i: set() for i in targets}
    for axiom, root in postulates.items():
        seen = {root}
        todo = [root]
        while todo:
            for uid in reverse.get(todo.pop(), ()):
                if uid not in seen:
                    seen.add(uid)
                    todo.append(uid)
        for i in seen & targets:
            observed[i].add(axiom)
    for i, axioms in observed.items():
        name = graph[i].name
        expected = {"propext"} if name in PROPEXT_ONLY else AXIOMS
        require(axioms == expected, f"Unexpected axiom closure {name} {sorted(axioms)}")
    print(f"Checked all {len(observed)} selected axiom closures from the exported expressions.")


def check_statements(graph, index):
    """Follow project types, constructors and definitions. Leave theorem proofs out."""
    expected = defaultdict(dict)
    for row in file_rows("statement-scope.tsv"):
        expected["ClassificationStatement." + row["reader"]][row["name"]] = row["kind"]
    require(len(expected) == 17 and sum(map(len, expected.values())) == 1679, "Statement inventory")
    kinds = {"thm": "lemma", "def": "definition", "ctor": "constructor", "rec": "recursor"}
    for name, reviewed in expected.items():
        todo = list(graph[index[name]].signature)
        observed = {}
        while todo:
            entry = graph[todo.pop()]
            if entry.name not in index or entry.name in observed:
                continue
            observed[entry.name] = kinds.get(entry.kind, entry.kind)
            todo.extend(entry.signature)
            if entry.kind != "thm":
                todo.extend(entry.body)
        if observed != reviewed:
            diff = sorted(observed.items() ^ reviewed.items())
            raise SystemExit(f"Statement changed at {name} {diff[:6]}")
    print("Recovered 1,679 statement entries for 17 public theorems.")


def paths(graph, source):
    """Breadth-first search in references of values and proofs only."""
    parents = {source: None}
    todo = [source]
    for item in todo:
        for child in graph.get(item, ()):
            if child not in parents:
                parents[child] = item
                todo.append(child)
    return parents


def chain(parents, end):
    order = []
    while end is not None:
        order.append(end)
        end = parents[end]
    return " -> ".join(reversed(order))


def check_readers(graph, readers, theorems):
    table = defaultdict(dict)
    for row in file_rows("reader-routes.tsv"):
        table["ClassificationStatement." + row["reader"]]["PolarHeat." + row["goal"]] = row["path"]
    require(table.keys() == readers, "Missing reader")
    count, direct = 0, 0
    for source, routes in table.items():
        parents = paths(graph, source)
        first = {n for n in graph[source] if n.startswith("PolarHeat.") and n in theorems}
        require(first == {n for n, s in routes.items() if s.count(" -> ") == 1},
                f"Changed direct references from {source}")
        direct += len(first)
        for dest, route in routes.items():
            require(dest in parents and chain(parents, dest) == route, f"Changed route {route}")
            count += 1
    require((direct, count) == (415, 565), "Unexpected number of proof paths")
    print(f"Recovered {count} reader paths including {direct} direct references.")


def check_dependencies(graph):
    """Read the name pairs from the Lean driver, without reading its output."""
    def resolve(name):
        if name == LIBRARY_TARGET or name.startswith("PolarHeat."):
            return name
        return "PolarHeat." + name

    text = (LEAN / "Dependencies.lean").read_text(encoding="utf-8")
    rows = re.findall(r"run_cmd checkPath \x60\x60(\S+)\s+\[([^\]]+)\]", text)
    pairs = set()
    for raw, entries in rows:
        source = resolve(raw)
        found = paths(graph, source)
        for target in entries.split(","):
            match = re.fullmatch(r"\s*\x60\x60(\S+)\s*", target)
            require(match is not None, "Unexpected dependency syntax")
            name = resolve(match[1])
            require(name in found, f"Missing dependency {source} -> {name}")
            pairs.add((source, name))
    require(len(rows) == 726 and len(pairs) == 3470, "Dependency inventory")
    print(f"Reached {len(pairs)} additional source/target pairs.")


def check_references(records, report):
    rows = "".join("\t".join([name, tag, *sorted(refs)]) + "\n"
                   for name, (tag, refs) in sorted(records.items()))
    require(len(records) == 23625 and sum(len(refs) for _, refs in records.values()) == 141966,
            "Unexpected size of the proof reference inventory")
    require(sha256(rows.encode()).hexdigest() == REFERENCES, "Changed proof reference inventory")
    print("Verified the digest of 141,966 references in 23,625 proofs and values.")
    if report is None:
        return
    compare, runtime = {}, set()
    for line in report.read_text(encoding="utf-8-sig").splitlines():
        if not line.startswith("uses\t"):
            continue
        _, tag, name, *refs = line.split("\t")
        if name.endswith("._unsafe_rec"):
            require(tag == "value" and name.removesuffix("._unsafe_rec") in records, name)
            runtime.add(name)
        else:
            require(name not in compare, f"Repeated proof body {name}")
            compare[name] = (tag, set(refs))
    require(len(runtime) == 11 and compare == records, "Mismatch with the Lean report")
    print("All reference sets agree with the supplied Lean report.")


def check_inventory(graph, index):
    """The exporter emits all recursors of an inductive, even unused ones."""
    def closure(seeds):
        visited = set(seeds)
        todo = list(visited)
        while todo:
            node = graph[todo.pop()]
            for dep in node.signature | node.body:
                if dep not in visited:
                    visited.add(dep)
                    todo.append(dep)
        return visited

    project = {i for n, i in index.items() if n.startswith(("PolarHeat.", "_private.PolarHeat."))
               or n in GENERATED}
    readers = set(index.values()) - project
    base = closure(project)
    both = closure(base | readers)
    extra = {graph[i].name for i in both - base - readers}
    require((len(project), len(readers)) == (24723, 201) and base.isdisjoint(readers),
            "Reader and project declarations are not separated")
    require(len(base) == 101689 and extra == {"Matrix.finiteDimensional"}, "Unexpected closure")
    unused = graph.keys() - both
    require(len(unused) == 849 and all(graph[i].kind == "rec" for i in unused),
            "Unexpected entries outside the expression closure")
    print("Reached 101,689 constants from the logical project, 101,891 with the reader.")


def check(graph, report=None):
    require(len(graph) == 102740, "Unexpected export total")
    require(len({d.name for d in graph.values()}) == len(graph), "Ambiguous names")
    index = {d.name: i for i, d in graph.items()
             if d.name.startswith(PREFIXES) or d.name in GENERATED}
    require(len(index) == 24924, "Unexpected number of distinct project and reader constants")
    readers, targets = selected(index)
    check_axioms(graph, targets)
    check_inventory(graph, index)
    check_statements(graph, index)
    theorems = {n for n, i in index.items() if graph[i].kind == "thm"}
    require(len(theorems) == 19035 and (readers | GENERATED) <= theorems, "Theorem inventory")
    records = {}
    edges = {}
    for name, i in index.items():
        if graph[i].kind in ("thm", "def", "opaque"):
            tag = "proof" if name in theorems else "value"
            all_refs = {graph[k].name for k in graph[i].body}
            records[name] = (tag, all_refs & index.keys())
            edges[name] = sorted(r for r in all_refs if r in index or r == LIBRARY_TARGET)
    check_references(records, report)
    check_readers(edges, readers, theorems)
    check_dependencies(edges)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="HeatStatements.ndjson to inspect")
    parser.add_argument("--lean-report", type=Path,
                        help="UTF-8 output of lake env lean StatementAudit.lean")
    args = parser.parse_args()
    check(read_export(args.export), args.lean_report)


if __name__ == "__main__":
    main()
