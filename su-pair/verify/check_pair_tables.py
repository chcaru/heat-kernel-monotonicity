"""Match the two manuscripts to their verification inputs and optional logs.

Run python verify/check_pair_tables.py --logs DIRECTORY after a full
run of verify/run_pair.py. This compares records. It cannot replace the proofs.
"""

from argparse import ArgumentParser
from ast import literal_eval
from pathlib import Path
import re

from check_su_center import ROOTS

ROOT = Path(__file__).resolve().parents[1]


def check(test, label):
    if not test:
        raise ValueError(label)


def read(path):
    data = path.read_bytes()
    # Windows PowerShell redirection may write UTF-16LE with a BOM.
    return data.decode("utf-16" if data.startswith(b"\xff\xfe") else "utf-8-sig")


def capture(regex, s):
    m = re.search(regex, s, re.M)
    check(m, f"record not found: {regex}")
    return tuple(map(int, m.groups()))


def rows(pattern, log):
    return [tuple(map(int, row)) for row in re.findall(pattern, log, re.M)]


def statistics(records, low, high):
    xs = [x for n in range(low, high + 1) for x in records[n]]
    return (
        len(xs),
        max(x[1] for x in xs),
        sum(x[1] + 1 for x in xs),
        sum(x[3] for x in xs),
    )


def panels(log):
    rows = re.findall(r"^(?:panels )?(\d+) (\[\(.*\)\]) [\d.]+\s*$", log, re.M)
    check(len(set(n for n, _ in rows)) == len(rows), "repeated degree")
    return {int(n): literal_eval(data) for n, data in rows}


def degree_four(logs):
    from check_su4_interval import TABLE

    tex = read(ROOT / "paper/su-projections.tex")
    proof = tex.split(r"\label{prop:ray4}", 1)[1].split(r"\section{", 1)[0]
    rows = re.findall(r"^(\d+)&[^&\n]+&(-?\d+)&(-?\d+)&(\d+)\\\\", proof, re.M)
    expected = [(p, *values) for p, values in TABLE.items()]
    check([tuple(map(int, r)) for r in rows] == expected, "SU(4) derivative table")
    check("2592,4096,800,4050,7200,2500" in proof, "SU(4) width-three masses")
    print("SU(4) derivative bounds at all six Casimir levels agree")
    if logs:
        exact = read(logs / "check_su4_interval.log").replace("\r\n", "\n")
        audit = read(logs / "audit_su4_interval.log").replace("\r\n", "\n")
        observed = re.findall(r"^(\d+) +(-?\d+) +(-?\d+) +(\d+)$", exact, re.M)
        check([tuple(map(int, r)) for r in observed] == expected, "SU(4) exact bounds")
        locations = re.findall(
            r"^t= *(\S+) +(0\.\d+) < minimum location < (0\.\d+)$", audit, re.M
        )
        check([r[0] for r in locations] == ["1.5", "2", "3", "5", "10", "infinity"],
              "SU(4) times")
        records = read(ROOT / "results/su-projections.md")
        check(all(f"| {lo} | {hi} |" in records for _, lo, hi in locations),
              "SU(4) minimum records")
        check(all(x in proof for row in (locations[0], locations[-1]) for x in row[1:]),
              "SU(4) moving minimum")
        check("16 strips cover" in audit and "120 characters" in audit, "SU(4) cover")
        print("Both SU(4) minimum brackets and the independent strip count agree")


def angular(logs):
    p = " ".join(read(ROOT / "paper/su-n-heat-kernel.tex").split())
    values, directions = capture(
        r"agree on (\d+) values and (\d+) strictly negative directional derivatives", p
    )
    (symmetry,) = capture(r"also checks (\d+) symmetry conditions", p)
    expected = (values, directions, symmetry)
    check(expected == (553, 756, 252), "low-degree numerical totals")
    check(r"absolute bound below $10^{-78}$" in p, "angular tolerance")
    if logs:
        s = read(logs / "check_low_angles.log")
        runs = rows(r"^n=(\d+) t=.* values=(\d+) negative derivatives=(\d+) symmetry checks=(\d+)", s)
        check([row[0] for row in runs] == [2]*7 + [3]*7, "low-degree coverage")
        check(tuple(map(sum, zip(*(row[1:] for row in runs), strict=True))) == expected, "angular totals")
        check("All residuals contain zero and have magnitude below 1e-78." in s, "angular bound")
        print(f"Low degrees {values} values, {directions} negative derivatives, {symmetry} symmetries")


def su(logs):
    center = read(ROOT / "results/su-center.md")
    edge = read(ROOT / "results/su-edge.md")
    main = read(ROOT / "paper/su-n-heat-kernel.tex")
    shared = read(ROOT / "paper/su-center-sections.tex")
    roots = re.findall(r"(\d+)\s*&\s*(\d{9,11})\b", shared)
    check(
        len(roots) == 13 and {int(n): int(a) for n, a in roots} == ROOTS,
        "transition bracket integers",
    )
    central = {}
    boundary = {}
    spatial = {}
    for line in center.splitlines():
        if re.match(r"^ *\d+ +\d+/", line):
            n, *data = line.split()
            central[int(n)] = [tuple(map(int, x.split("/"))) for x in data]
        if "±" in line and line.startswith("| "):
            n, *data = [s.strip() for s in line.strip("|").split("|")]
            spatial[int(n)] = [s.replace("±", "+/-") for s in data]
    for line in edge.splitlines():
        if re.match(r"^\| \d+ \| \d+, ", line):
            n, *data = [s.strip() for s in line.strip("|").split("|")]
            boundary[int(n)] = [tuple(map(int, x.split(","))) for x in data if x != "—"]
    check(
        set(central) == set(range(4, 49)) and set(boundary) == set(range(5, 49)),
        "degree ranges",
    )
    check(set(spatial) == ROOTS.keys(), "transition degrees")
    for name, data, low, note in (
        ("Center", central, 4, center),
        ("Edge", boundary, 5, edge),
    ):
        total, largest, nodes, leaves = statistics(data, low, 48)
        check(re.search(rf"\b{total}\b.*?{nodes:,}.*?{leaves:,}", note, re.S), name)
        print(
            f"{name} {total} panels, degree through {largest}, {nodes} nodes, {leaves} leaves"
        )
    for lo, hi in [(5, 10), (11, 20), (21, 32), (33, 48)]:
        row = capture(rf"^{lo}--{hi}" + r"\s*&\s*(\d+)" * 4, main)
        check(row == statistics(boundary, lo, hi), f"Appendix B, {lo} to {hi}")
    print(
        "13 center brackets and four Appendix B rows agree with the proof inputs and records"
    )
    if logs:
        log = read(logs / "check_su_center.log")
        check(panels(log) == central, "central panel log")
        check(panels(read(logs / "check_su_edge.log")) == boundary, "edge panel log")
        jets = {
            int(n): re.findall(r"\[(.*?)\]", text)
            for n, text in re.findall(r"^transition (\d+) (.*)$", log, re.M)
        }
        check(jets == spatial, "transition time and spatial derivatives")
        for name, start, note in (("center", 4, center), ("edge", 5, edge)):
            log = read(logs / f"audit_su_{name}.log")
            rows = re.findall(r"^(\d+) (\d+) (?:weights,|\[)", log, re.M)
            check([int(n) for n, _ in rows] == list(range(start, 49)), "weight ranges")
            count = sum(int(k) for _, k in rows)
            check(f"{count:,}" in note, "weight total")
            print(f"Spectral comparison {name} {count} weights")
        print(
            "All panel parameters, subdivision counts and 39 transition enclosures reproduced"
        )


def pieri_transcript(logs):
    if logs:
        recorded = read(ROOT / "submission/verification/su4-pieri.txt")
        fresh = read(logs / "check_su4_pieri.log")
        check(fresh.splitlines() == recorded.splitlines(), "SU(4) exterior-power transcript")
        print("The SU(4) exterior-power brackets and values match the separate transcript")


def analytic(logs):
    """Check all three groups of comparison tables, including displayed rounding."""
    from fractions import Fraction as Q
    import audit_su_analytic as large
    import audit_su_low as low
    import audit_su_low_exact as exact
    import audit_su_middle as mid

    tex = read(ROOT / "paper/su-center-sections.tex")
    records = []
    for line in tex.splitlines():
        line = line.strip().removesuffix(r"\\")
        if "&" in line and re.match(r"^\d", line):
            records.append([q.strip() for q in line.split("&")])

    def contains(values):
        check(records.count(values) == 1, f"table data mismatch {values}")

    def numbers(values):
        row = list(map(Q, values))
        hits = [r for r in records if len(r) == len(row) and
                all(re.fullmatch(r"[0-9.]+", x) for x in r) and list(map(Q, r)) == row]
        check(len(hits) == 1, f"numeric data mismatch {values}")

    for line in large.ROWS.strip().splitlines():
        numbers(line.split())
    check("183/9520" in tex, "printed margin")
    for (L, a), data in mid.upper.items():
        numbers([L, Q(a, 100), *data])
    for index, (L, l, u, *data) in enumerate(mid.rows):
        if index < 5:
            numbers([Q(l, 100), Q(u, 100), *data[:8]])
        else:
            numbers([Q(l, 100), *data[:8]])
        numbers([index+1 if index < 5 else index-4, *data[8:]])
    for i, row in enumerate(low.START):
        m, values = (str(i+4) if i < 4 else r"8\text{--}12"), row
        a, b, c, d, e, f = values
        matches = [r for r in records if r[0] == m and len(r) == 7]
        check(any([Q(x) for x in r[1:]] ==
                  [Q(a,100), Q(b,1000), Q(c,1000), d, Q(e,1000), Q(f,1000)]
                  for r in matches), "small z bounds "+m)
    for n, row in enumerate(exact.TABLE, 5):
        b, levels, p, s, e, lower, upper = row
        count, *rest = low.LAST[n-5]
        check([levels, p, s, e] == rest, f"threshold inputs n={n}")
        numbers([n, Q(b, 100), count, levels, Q(p, 100), Q(s, 100), Q(e, 100),
                 Q(lower, 10000), Q(upper, 10000)])
    if logs:
        out = read(logs / "audit_su_low.log").splitlines()
        for n in range(5, 14):
            i, = [i for i, line in enumerate(out) if re.match(rf"^{n} \d+ \d+ \[", line)]
            contains([str(n), r"\texttt{" + out[i+1] + "}"])
        check("183/9520" in read(logs / "audit_su_analytic.log"), "exact margin")
        check("dual orbits and levels (148, 140)" in out, "degree counts")
    print("10 analytic margins, 9 five-test comparisons, low-degree z and character tables agree")


def illustrated(logs):
    paper = read(ROOT / "paper/su-projections.tex")
    for x in ("0.980141904774616", "0.980147722870810"):
        check(x in paper, "illustrated density "+x)
        if logs:
            for name in ("check_heat_normalization", "check_su4_pieri"):
                from decimal import Decimal
                values = re.findall(r"\[([01]\.\d{16,}) \+/- [\d.e+-]+\]", read(logs / (name+".log")))
                check(any(abs(Decimal(y)-Decimal(x)) < Decimal("5e-16") for y in values),
                      name+" density "+x)
    check("5.818096" in paper, "illustrated increase")
    if logs:
        check("5.818096" in read(logs / "check_su4_pieri.log"), "illustrated increase")
    print("SU(4) illustrated point values agree")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path)
    args = parser.parse_args()
    for test in (degree_four, angular, su, pieri_transcript, analytic, illustrated):
        test(args.logs)
