"""Cross-check the published SU, sphere, flat and type C3 tables against input data and optional stdout.

Run python verify/check_printed_tables.py [--logs DIR] from the root.
For --logs save stdout from each of the named programs in DIR/<stem>.log,
using the pinned python-flint version for the precise subdivision counts.
This detects transcription errors. Run the actual sign proofs separately.
"""

from argparse import ArgumentParser
from ast import literal_eval
from pathlib import Path
import re

from audit_isolated import LEFT as SECOND_LEFT
from check_isolated import LEFT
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


def short_rises(logs):
    from check_edge_persistence import EDGES, ERROR, SCALES, WINDOW

    paper = read(ROOT / "paper/short-rises.tex")
    part = paper.split(r"\subsection{Checking the time derivative}", 1)[1]
    edges = ",".join(f"({n},{j})" for n, j in EDGES)
    scales = ",".join(f"1/{k}" for k in SCALES)
    check(f"(n,j)={edges}" in part and f"d={scales}" in part, "persistence inputs")
    check(all(f"d(1{s}{WINDOW}d)/2" in part for s in "-+"), "onset interval")
    check(f"<{ERROR}d" in part and f"within ${ERROR}d$" in part, "persistence errors")
    if not logs:
        return
    early = read(logs / "check_short_rises.log")
    pers = read(logs / "check_edge_persistence.log")
    audit = read(logs / "audit_short_rises.log")
    results = read(ROOT / "results/short-rises.md")
    for run, data, names, count in (
        (early, paper.split(r"\section{One ray", 1)[0], (4, 6, 8), 15),
        (pers, part, (4, 6, 8), 12),
    ):
        rows = [tuple(map(int, g)) for g in
                re.findall(r"^(\d+) (\d+) (\d+) endpoint ", run, re.M)]
        pairs = [tuple(map(int, g)) for g in
                 re.findall(r"\((\d+),(\d+)\)", data.split("$(n,", 1)[1].split("$", 1)[0])]
        check(sorted(set(n for n, _ in pairs)) == list(names), "sample degrees")
        check(len(rows) == count and rows == [(n, j, k) for n, j in pairs for k in SCALES],
              "short-time sample list")
    check("12 endpoint sign changes and 60 positive time derivatives" in pers,
          "persistence derivatives")
    checks = re.findall(r"^degree / maximizing m for slope and gain (\d+) (\d+) (\d+)", audit, re.M)
    check(len(checks) == 5 and all(f"| {n} | {i} | {j} |" in results for n, i, j in checks),
          "short-time extremal faces")
    print("Short-time checks agree for 15 brackets, 60 time derivatives and five face maxima")


def schedule(logs):
    from check_ray_schedule import EDGES, POWERS, SCALES

    paper = read(ROOT / "paper/short-rises.tex")
    part = paper.split(r"\subsection{Testing the correction}", 1)[1]
    edges = ",".join(f"({n},{j})" for n, j in EDGES)
    scales = ",".join(f"1/{k}" for k in SCALES)
    powers = ",".join(str(i) for i in POWERS)
    check(f"(n,j)={edges}" in part and f"u={scales}" in part, "rational ray inputs")
    check(f"i={powers}" in part and r"T_*+2\sigma^3" in part, "rational ray onset")
    check(r"\pm8t^2" in part and "1792-bit" in part, "rational ray width and precision")
    if not logs:
        return
    run = read(logs / "check_ray_schedule.log")
    widths = [(n, j, k) for n, j in EDGES for k in SCALES]
    onsets = [(*p, i) for p in widths for i in POWERS]
    for pattern, expected in (
        (r"^(\d+) (\d+) (\d+) (\d+) T .* onset signs ", onsets),
        (r"^(\d+) (\d+) (\d+) t .* width signs ", widths),
    ):
        check([tuple(map(int, g)) for g in re.findall(pattern, run, re.M)] == expected,
              "rational ray sign rows")
    check(f"{len(onsets)} onset sign changes and {len(widths)} width sign changes" in run,
          "two-term checks")
    chord = read(logs / "check_chord_schedule.log")
    check(r"T_*-2\sigma^3" in part and "double the formula" in part, "gain scales")
    for pattern, expected in (
        (r"^(\d+) (\d+) (\d+) (\d+) sigma .* normalized gains ", onsets),
        (r"^(\d+) (\d+) (\d+) t .* width gains ", widths),
    ):
        check(rows(pattern, chord) == expected, "direct endpoint comparison rows")
    check(f"{len(onsets)} onset and {len(widths)} width sign changes" in chord,
          "two-term gain checks")
    print("The 24 onset and eight width brackets agree for both slopes and endpoint comparisons")


def onset(logs):
    from fractions import Fraction

    import audit_su4_mellin as second
    import audit_su4_onset as audit
    import audit_su4_ray as other
    import check_su4_chord as chord
    import check_su4_mellin as mellin
    import check_su4_onset as main
    import check_su4_ray as ray

    paper = read(ROOT / "paper/short-rises.tex")
    part = paper.split(r"\label{sec:eleven}", 1)[1]
    times = ray.CROSSINGS
    moments = mellin.TESTS
    check(times == other.CROSSINGS and moments == second.BINS, "two ray calculations")
    check(times[1] == chord.LEFT and times[2] == main.LEFT == audit.LEFT, "three thresholds")
    den = 10**12
    check(all(m.DEN == den for m in (ray, main, audit, chord, mellin, second)), "units")
    check(r"(5,5,1,-11)/16" in part and "[143/144,1]" in part, "ray and interval")

    def decimal(n):
        q, r = divmod(abs(n), den)
        return ("-" if n < 0 else "") + f"{q}.{r:012}"

    results = read(ROOT / "results/short-rises.md").replace("−", "-")
    radius = 979851165330
    for name, x in [
        *zip(("t_a", "t_0", "t_*"), times, strict=True),
        *zip((r"\beta_a", r"\beta_0", r"\beta_*", "s_0"), moments, strict=True),
        (r"s_\infty", radius),
    ]:
        left, right = decimal(x), decimal(x+1)
        check(f"{left} < {name} < {right}" in part.replace("&", ""), name + " in preprint")
        check(left in results and right in results, name + " in results")
    check(r"$(89,350)$" in part and (ray.ORDER-1, ray.DEGREE) == (89, 350), "Bernstein degrees")
    check((ray.HEAD, ray.WIDTH, ray.CUT, ray.L) == (12, 14, 320, 19), "ray cutoffs")
    check((mellin.WIDTH, second.CUT, second.DEPTH, second.PANELS) == (65, 69, 180, 10),
          "Mellin cutoffs")
    check("47905 characters" in part and "4504 nonconstant levels" in part and
          "57154 nonconstant confluent alternants" in part, "character totals")
    if not logs:
        return

    a = read(logs / "check_su4_onset.log")
    b = read(logs / "audit_su4_onset.log")
    line = f"{decimal(main.LEFT)} < threshold < {decimal(main.LEFT+1)}"
    check(line in a and line in b and "First 32 coefficients" in a, "onset times")
    check(b.count("T from") == 4 and b.count("image log slope") == 2, "second calculation")
    a = read(logs / "check_su4_chord.log")
    b = read(logs / "audit_su4_chord.log")
    check(f"{decimal(chord.LEFT)} < endpoint threshold < {decimal(chord.LEFT+1)}" in a and
          "First 1536 coefficients" in a, "endpoint certificate")
    check(re.findall(r"^(\d+) / 1e12 ", b, re.M) == [str(chord.LEFT+i) for i in range(2)] and
          "12 Taylor panels" in b, "independent endpoint tests")
    a = read(logs / "check_su4_ray.log")
    b = read(logs / "audit_su4_ray.log")
    check(rows(r"^(\d+) < 10\^12 times threshold (\d+) < (\d+)", a) ==
          [(n, j, n+1) for j, n in enumerate(times, 1)], "three ray brackets")
    check(re.findall(r"^(\d+) \[(-?)\d", b, re.M) ==
          [(str(n+i), sign) for n in times for i, sign in enumerate(("-", ""))],
          "three independent ray tests")
    check("423, 28 and 39 rectangles" in part and
          all(f"{tag} {count} rectangles" in b for tag, count in
              (("mixed", 423), ("second", 28), ("first", 39))), "Taylor subdivision")
    c = read(logs / "audit_su4_interval.log")
    check(f"{decimal(radius)} < minimum location < {decimal(radius+1)}" in c, "large-time limit")

    def balls(record):
        values = re.findall(r"^Test (\d+) (-?\d+) \[([-\d.e]+) \+/- ([\d.e-]+)\]", record, re.M)
        check([(int(i), int(n)) for i, n, _, _ in values] ==
              [(i, x+j) for i, x in enumerate(moments, 1) for j in (0, 1)], "order samples")
        return [(Fraction(v), Fraction(e)) for _, _, v, e in values]

    a = read(logs / "check_su4_mellin.log")
    b = read(logs / "audit_su4_mellin.log")
    check(a.count("47905 characters and 4504 levels") == 4 and
          b.count("57154 nonconstant alternants") == 4, "two character counts")
    for i, ((x, e), (y, f)) in enumerate(zip(balls(a), balls(b), strict=True)):
        sign = 1 if i % 2 else -1
        check(sign*x-e > Fraction("5e-18")+2*Fraction("1e-21") and
              sign*y-f > Fraction("5e-18")+4*Fraction("1e-23"), "order sign margin")
        check(abs(x-y) <= e+f+2*Fraction("1e-21")+4*Fraction("1e-23"), "order enclosures")
    print("SU(4) agrees on three time and three order brackets, two radii and eight Mellin signs")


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


def isolated(logs):
    paper = read(ROOT / "paper/isolated.tex")
    note = read(ROOT / "results/isolated.md")
    ticks = tuple(map(int, re.findall(r"&(\d{12})\b", paper)))
    check(
        len(ticks) == 23 and ticks == tuple(LEFT) == tuple(SECOND_LEFT),
        "sphere brackets",
    )
    examples = [
        (int(m), int(a), int(b))
        for m, a, b in re.findall(r"^(\d+)&0\.(\d{12})&0\.(\d{12})", paper, re.M)
    ]
    check(
        examples == [(m, k, k + 1) for m, k in enumerate(ticks[:4], 2)],
        "early examples",
    )
    print(
        "All 23 sphere brackets match both spatial programs and the first four examples"
    )
    if not logs:
        return
    proof = read(logs / "check_isolated_times.log")
    audit = read(logs / "audit_isolated_times.log")
    found = [
        tuple(map(int, row))
        for row in re.findall(
            r"dimension +(\d+) lower tick (\d+), upper tick (\d+)", audit
        )
    ]
    check(
        found == [(m, k, k + 1) for m, k in enumerate(ticks, 2)],
        "independent sphere roots",
    )
    rows = []
    for name in ("check_isolated", "audit_isolated"):
        log = read(logs / f"{name}.log")
        cells = [
            (int(k), int(d))
            for k, d in re.findall(r"(?:leaves|cells) (\d+) depth (\d+)", log)
        ]
        check(len(cells) == 24, "number of covers")
        rows.append((sum(k for k, _ in cells), max(d for _, d in cells)))
    rows.extend(
        [
            capture(r"Endpoint comparisons: (\d+) maximum depth (\d+)", proof),
            capture(r"Early through dimension 255 (\d+) intervals, depth (\d+)", audit),
            capture(r"^Late intervals: (\d+) maximum depth (\d+)", proof),
            capture(r"Late L=2 (\d+) intervals, depth (\d+)", audit),
            capture(r"Four-factor late intervals: (\d+) maximum depth (\d+)", proof),
            capture(r"Late L=3 (\d+) intervals, depth (\d+)", audit),
        ]
    )
    for name in ("check_radii", "audit_radii"):
        log = read(logs / f"{name}.log")
        cells = [tuple(map(int, x)) for x in re.findall(r"\((\d+), (\d+)\)", log)]
        check(len(cells) == 8, "radius comparisons")
        for i in (0, 1):
            rows.append(
                (sum(k for k, _ in cells[i::2]), max(d for _, d in cells[i::2]))
            )
    sphere = read(logs / "check_sphere_codes.log")
    jet = read(logs / "audit_sphere_codes.log")
    fourier = read(logs / "audit_sphere_fourier.log")
    geometry = read(logs / "audit_sphere_geometry.log")
    early, n, d = capture(r"Early steps: (\d+); spectral steps: (\d+), maximum depth (\d+)", sphere)
    rows.extend([
        (n, d),
        capture(r"Taylor signs verified on (\d+) intervals, maximum depth (\d+)", jet),
        capture(r"Verified (\d+) reciprocal intervals, maximum depth (\d+)", fourier),
    ])
    for output, label, target in [
        (sphere, "Early intervals", early),
        (sphere, "Spectral intervals", n),
        (jet, "Time jets", rows[-2][0]),
        (fourier, "Integer Fourier checks", rows[-1][0]),
    ]:
        line, = re.findall(rf"^{label} by dimension: ([\d ]+)\r?$", output, re.M)
        values = list(map(int, line.split()))
        check(len(values) == 46 and sum(values) == target, label)
    check(r"1\,733$ intervals" in paper and "719 intervals" in paper and
          "383 intervals" in paper and r"3\,801$ reciprocal" in paper and
          [early] + [r[0] for r in rows[-3:]] == [1733, 719, 383, 3801],
          "sphere code computations in manuscript")
    check("200 equatorial intervals" in sphere and "differentiation: 113 intervals" in fourier
          and "Codes through length seven: 32501" in geometry and "(29212, 1850, 3495)" in geometry,
          "equatorial checks and binary census")
    printed = [
        (int(a.replace(",", "")), int(b))
        for a, b in re.findall(r"^\|[^|]+\| ([\d,]+) \| (\d+) \|", note, re.M)
    ]
    check(rows == printed, "sphere cover sizes and depths")
    print("Independent time brackets and all 15 sphere verification totals reproduced")


def type_c3(logs):
    from audit_c3_signs import CASES
    from audit_psp3 import LEFT as tick, UNIT
    from check_c3 import cases
    from check_psp3 import T_LEFT, T_DEN

    paper = read(ROOT / "paper/psp3.tex")
    pair = capture(r"0\.(\d{16})<t_\*<0\.(\d{16})", paper)
    check(
        T_LEFT == tick and T_DEN == UNIT == 10**16 and pair == (tick, tick + 1),
        "PSp(3) bracket",
    )
    times = rows(r"^ [^&\r\n]+&(\d)&(\d)&(\d{2})&0\.(\d{14})(?:\\\\)?\r?$", paper)
    check(
        times == [(m, h, 3 + 6 * m + 3 * h, left) for m, h, left, _, _ in cases],
        "C3 times and dimensions",
    )
    check(
        100 * times[2][-1] <= tick and tick + 1 <= 100 * (times[2][-1] + 1),
        "nested group brackets",
    )
    first, second = [
        rows(r"^ (\d)&(\d)" + r"&(\d+)" * i + r"(?:\\\\)?\r?$", paper) for i in [5, 3]
    ]
    check(
        [row[:5] for row in first] == [(m, h, c, n, k) for m, h, c, n, _, k in CASES],
        "C3 first table",
    )
    check([row[:2] for row in second] == [row[:2] for row in first], "C3 second table")
    check(
        cases == [(m, h, t, k, c) for m, h, c, _, t, k in CASES],
        "two sets of C3 inputs",
    )
    check(
        sum(row[3] for row in first) == 2543 and "$2543$" in paper, "polynomial count"
    )
    print("PSp(3) and six C3 time brackets, dimensions, cutoffs and sign changes agree")
    if not logs:
        return
    p = read(logs / "check_psp3.log")
    a = read(logs / "audit_psp3.log")
    for regex, record, source in [
        (r"Spectral weights (\d+)", p, r"\$(\d+)\$ nonconstant triples"),
        (r"Cosine products (\d+)", p, r"gives \$(\d+)\$ nonconstant cosine"),
        (r"Angular products (\d+)", a, r"gives \$(\d+)\$ products and error"),
        (
            r"leaves (\d+) depth (\d+)",
            p,
            r"closes \$(\d+)\$ tetrahedra at maximum depth \$(\d+)\$",
        ),
        (
            r"cells (\d+) depth (\d+)",
            a,
            r"closes \$(\d+)\$ cells at depth at most \$(\d+)\$",
        ),
    ]:
        check(capture(regex, record) == capture(source, paper), regex)
    n, j, k = capture(r"Bernstein coefficients (\d+) one sign change at (\d+)/(\d+)", p)
    check(
        n - 1
        == capture(r"agree through degree (\d+)", a)[0]
        == capture(r"Set \$N=(\d+)", paper)[0],
        "group Bernstein degree",
    )
    check(
        j + 1 == k and rf"j\le{j}$" in paper and rf"{k}\le j" in paper,
        "group Bernstein switch",
    )
    log1 = read(logs / "check_c3.log")
    terms = read(logs / "audit_c3.log")
    log2 = read(logs / "audit_c3_signs.log")
    check(
        rows(r"^m \((\d+), (\d+)\) leaves (\d+) depth (\d+)", log1)
        == [row[:2] + row[-2:] for row in first],
        "Arb C3 covers",
    )
    check(
        rows(r"^\((\d+), (\d+)\) (\d+) spherical", terms)
        == [row[:2] + (row[3],) for row in first],
        "input counts",
    )
    check(
        rows(r"^Dimension \((\d+), (\d+)\) cells (\d+) depth (\d+)", log2)
        == [row[:2] + row[-2:] for row in second],
        "integer C3 covers",
    )
    check(
        [int(x) for x in re.findall(r"^Retained (\d+)", log2, re.M)]
        == [row[2] for row in second],
        "product counts",
    )
    expected = [(k, c - (2 + 3 * m + 2 * h) + 1) for m, h, _, k, c in cases]
    check(
        rows(r"^Bernstein (\d+) (\d+)", log1) == expected
        and rows(r"^Algebraic signs (\d+) switch (\d+)", log2)
        == [(n, k) for k, n in expected],
        "Bernstein counts",
    )
    print(
        f"PSp(3) counts and both C3 subdivisions reproduced ({sum(r[-2] for r in first)} and {sum(r[-2] for r in second)} cells)"
    )


def early_c3(logs):
    from check_c3 import cases
    from check_c3_bounds import TABLE
    from check_c3_early import LIMIT

    paper = read(ROOT / "paper/psp3.tex")
    bounds = paper.split(r"\label{eq:threeest}", 1)[1].split(r"\end{array}", 1)[0]
    generated = paper.split(r"\text{generated}&\text{retained}", 1)[1].split(
        r"\end{array}", 1
    )[0]
    kinds = [
        r"\mathrm{CI}",
        r"\mathrm{AIII}",
        r"\text{group}",
        r"\mathrm{DIII}",
        r"\mathrm{CII}",
        r"\mathrm{EVII}",
    ]
    expected = [tuple(map(str, row)) for row in TABLE]
    counts = []

    def row(name, source):
        matches = [
            line.strip().rstrip("\\").split("&")[1:]
            for line in source.splitlines()
            if line.strip().startswith(name + "&")
        ]
        check(len(matches) == 1, f"missing or repeated {name}")
        return matches[0]

    for name, values in zip(kinds, expected, strict=True):
        check(row(name, bounds) == list(values[2:]), "three-value constants " + name)
        counts.append((*values[:2], *row(name, generated)))
    check([(r[0], r[1]) for r in TABLE] == [tuple(r[:2]) for r in cases], "C3 order")
    check(f"$N={LIMIT}$" in paper and "$" + str(LIMIT + 1) + "$" in paper, "C3 degree")
    check(sum(int(r[3]) for r in counts) == 1707225, "C3 weight count")
    print("Early C3 degree, six derivative bounds and 1,707,225 retained weights agree")
    if not logs:
        return
    constants = read(logs / "check_c3_bounds.log")
    main = read(logs / "check_c3_early.log")
    audit = read(logs / "audit_c3_early.log")
    check(
        [
            tuple(line.split()[1:6])
            for line in constants.splitlines()
            if line.startswith("Bounds ")
        ]
        == expected,
        "short-time numbers",
    )
    observed = re.findall(
        r"^C3 (\d) (\d) generated (\d+) retained (\d+) compared (\d+) negative (\d+)",
        main,
        re.M,
    )
    check([r[:4] for r in observed] == counts, "Pieri weight counts")
    check(
        sum(int(r[4]) for r in observed) == 2543
        and all(int(r[5]) == LIMIT + 1 for r in observed),
        "Pieri comparisons",
    )
    other = re.findall(r"^Adjoint (\d) (\d) retained (\d+) negative (\d+)", audit, re.M)
    check(
        other == [(r[0], r[1], r[3], str(LIMIT + 1)) for r in counts],
        "second sign calculation",
    )

    def fingerprints(s):
        return re.findall(r"^Spectrum (\d) (\d) ([0-9a-f]{64})\s*$", s, re.M)

    entries = fingerprints(main)
    check(
        [r[:2] for r in entries] == [v[:2] for v in expected]
        and entries == fingerprints(audit),
        "mismatched exact Q[sqrt(2)] spectra",
    )
    print("Both Pieri calculations agree on all six spectra and 216,006 strict signs")


def flat_tables(logs):
    """Read the displayed numbers, including zero polynomial coefficients."""
    from fractions import Fraction as F
    from math import comb

    import check_flat_coordinates as axes
    import check_flat_duals as star
    import check_flat_roots as root

    paper = read(ROOT / "paper/flat-surfaces.tex")
    part = paper.split(r"\label{typeE}", 1)[1]
    arrays = re.findall(r"\\begin\{array\}\{[^}]*\}(.*?)\\end\{array\}", part, re.S)
    check(len(arrays) == 10, "missing or repeated flat table")

    def data(i):
        body = arrays[i].split(r"\midrule")[-1].strip().rstrip(".")
        return [re.sub(r"\s+", "", s).split("&") for s in body.split(r"\\")]

    def numbers(x):
        return tuple(map(F, x.strip("()").split(",")))

    def polynomial(row, expected, var, upper):
        label, coeffs = row
        check(label.endswith(var), label)
        scale = int(label.removesuffix(var) or 1)
        values = tuple(y/scale for y in numbers(coeffs))
        check(values == tuple(expected), "integer coefficients of " + label)
        n = len(values)-1
        minimum = min(sum(values[j]*upper**j*F(comb(i, j), comb(n, j))
                          for j in range(i+1)) for i in range(n+1))
        check("$" + str(minimum) + "$" in part, f"{label} Bernstein minimum")
        return minimum

    minima = {}
    for index, n in enumerate((6, 7, 8)):
        label, marks, edge, t, q2, d2, sign = data(0)[index]
        a, b, h, _, s, upper = root.DATA[n]
        check(label == f"E_{n}" and numbers(edge) == (a, b) and F(t) == h
              and int(sign) == s, "E edge and sign")
        _, g, q, d, norm = root.geometry(n)
        check(numbers(marks) == tuple(g[{6: 1, 7: 0, 8: 7}[n]]), "E marks")
        check(F(q2) == norm and F(d2) == root.dot(d, root.mul(g, d)), "E norms")
        minima[str(n)] = polynomial(data(1)[index], root.IMAGE[n], f"P_{n}", upper)
        name, *pars, losses = data(2)[index]
        check(name == label and tuple(map(F, pars)) == root.DUAL[n], "E Fourier parameters")
        check(losses == ",".join(f"({j},{y})" for j, y in root.LOSSES[n].items()),
              "E Fourier losses")
        if n != 8:
            minima[f"{n}*"] = polynomial(
                data(4)[index], star.IMAGE[n], f"P_{n}^*", F(1, 10-n))
    dual = part.split("coefficientwise lower bounds are", 1)[1].split(r"\]", 1)[0]
    check(list(map(numbers, re.findall(r"\(([-.,\d]+)\)", dual)))
          == list(star.DUAL.values()), "dual E frequency polynomials")
    text = " ".join(part.split())
    for table in (root.COUNTS, star.COUNTS):
        images, duals = zip(*table.values())
        for values, label in ((images, "images"), (duals, "frequencies")):
            check("$" + ",".join(map(str, values)) + "$ " + label in text,
                  "E vector counts " + label)
    check(data(5) == [
        ["2", "[s_0,4]", "67", "(2,5)", ".953"],
        ["2", r"[4,\infty)", "67", "(2,5)", ".949"],
        [r"\ge3", r"[s_0,\infty)", "371", "(3,47)", ".926"],
    ], "finite type A comparison")
    check(data(6) == [
        ["2", "(3,1,0,0,-1,-3)", "6q"],
        ["3", "(2,2,-4,0,0,0)", "(2,2,2,-2,-2,-2)"],
    ], "A5 vectors")
    check(data(7) == [
        ["2", r"\text{image}", "368", "5/9", "1/3", "1/4", "1/9", ".039"],
        ["2", r"\text{frequency}", "1703", "3/2", "1/2", "17/50", "2/3", ".395"],
        ["3", r"\text{image}", "237", "5/6", "1/6", "1/2", "1", ".562"],
        ["3", r"\text{frequency}", "2343", "4/3", "1/3", "1/2", "4", ".993"],
    ], "A5 coefficients and counts")
    limits = re.search(r"minima of these lower bounds exceed, in row order,\s*\$([^$]+)\$",
                       part)
    check(limits, "coordinate table lower bounds")
    lower = numbers(limits[1])
    check(len(lower) == len(data(9)) == 4, "four coordinate ranges")
    displayed = []
    for span, a, b in data(9):
        lo, hi = numbers(span.strip("{}[]"))
        displayed.append((100*lo, 100*hi, 1000*F(a), 1000*F(b)))
    check(displayed == list(axes.ROWS), "coordinate constants in the printed table")
    check(lower == numbers("1.0112,1.1557,1.1779,1.0808"), "rounded coordinate bounds")
    print("Five exceptional polynomials, Bernstein minima, frequency, type A and circle tables agree")
    if not logs:
        return
    for label, v in minima.items():
        name = "check_flat_duals" if label.endswith("*") else "check_flat_roots"
        run = read(logs / (name + ".log"))
        pat = rf"^E{re.escape(label)} image: .*minimum .*{v}$"
        check(re.search(pat, run.replace("\r", ""), re.M), f"E{label} minimum in output")
    a = read(logs / "check_flat_intermediate.log")
    observed = rows(r"^Range \d: (\d+) rows, worst at \(k,d\)=\((\d+),(\d+)\), "
                    r"share <= (\d+)/100000", a)
    check(len(observed) == 3, "expected three finite comparisons")
    for (_, _, count, pair, limit), (total, k, d, ratio) in zip(data(5), observed):
        check(total == int(count) and numbers(pair) == (k, d) and F(ratio, 100000) < F(limit),
              "finite type A output")
    check("10512 intervals for 438 pairs" in read(logs / "audit_flat_intermediate.log")
          and "1796 comparisons" in read(logs / "audit_flat_exchange.log"),
          "second calculation and duality samples")
    run = read(logs / "check_flat_coordinates.log")
    results = rows(r"^(\d+)\.\.(\d+) A=(\d+) B=(\d+) min>(\d+)/100000 at j=(\d+)", run)
    check(len(results) == 4, "expected four coordinate comparisons")
    for i, (a, b, A, B, bound, j) in enumerate(results):
        # The log records a strict lower bound, rounded down to five places.
        check((a, b, A, B) == displayed[i] and F(bound, 100000) >= lower[i]
              and 50 <= j <= 399, "computed circle bounds")
    calc = read(logs / "audit_flat_coordinates.log")
    boxes, direct = capture(r"(\d+) boxes, minimum exceeds (\d+)/10000", calc)
    samples = sum(map(int, re.findall(r"(\d+)(?: derivative)? comparisons", calc)))
    cases, = capture(r"sets through rank five: (\d+)", read(logs / "audit_flat_codes.log"))
    check(direct > 10000 and (boxes, samples, cases) == (1188000, 924, 2068),
          "independent Fourier proof and sample counts")
    check(r"$1{,}188{,}000$ boxes" in text and "924 choices" in text
          and "2068 sets" in text, "printed circle and code counts")
    print("The progression estimates and five exceptional minima match the recorded output")
    print("All four rows, 1188000 boxes, 924 comparisons and 2068 binary sets match the logs")


def pieri_transcript(logs):
    if logs:
        recorded = read(ROOT / "submission/verification/su4-pieri.txt")
        fresh = read(logs / "check_su4_pieri.log")
        check(fresh.splitlines() == recorded.splitlines(), "SU(4) exterior-power transcript")
        print("The SU(4) exterior-power brackets and values match the separate transcript")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path)
    args = parser.parse_args()
    isolated(args.logs)
    degree_four(args.logs)
    short_rises(args.logs)
    schedule(args.logs)
    onset(args.logs)
    angular(args.logs)
    su(args.logs)
    type_c3(args.logs)
    early_c3(args.logs)
    flat_tables(args.logs)
    pieri_transcript(args.logs)
