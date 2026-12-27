"""Check the exact printed coordinates and density rounding of the SU(4) plot."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re

from flint import arb, ctx

import check_su4_pieri as pieri
import check_heat_normalization as heat


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    ctx.prec = 384
    root = Path(__file__).resolve().parents[1]
    tex = (root / "paper/su-projections.tex").read_text(encoding="utf-8")
    coords = tex.split("% Checked SU(4) coordinates", 1)[1].split("% End coordinates", 1)[0]
    points = re.findall(r"\((\d+),([0-9]+\.\d{5})\)", coords)
    assert [int(x) for x, _ in points] == list(range(21))
    t, T = arb(3)/2, 2*arb.pi()**2/3
    assert pieri.W == (-1, 11, -5, -5)
    data = pieri.aggregate(pieri.characters())
    cut = heat.characters(4, t, arb("1e-65"))
    values = {}
    for index, y in points:
        i = int(index)
        q = heat.Q(1980+i, 2000)
        a = pieri.estimate(data, t, arb(q))
        with redirect_stdout(StringIO()):
            b = heat.compare([q*heat.Q(k, 16) for k in pieri.W], 0, T, cut)
        assert a.overlaps(b)
        for z in (a, b):
            assert abs((z-arb("0.980140"))*10**6-arb(y)) < arb("5e-6")
        values[i] = a.union(b)
        print(q, values[i].str(22), y)
    for i, label in [(10, "0.980141904774616"), (18, "0.980147722870810")]:
        assert label in tex and abs(values[i]-arb(label)) < arb("5e-16")
        assert ("(%d,%s)" % (i, points[i][1])) in tex.split("% End coordinates", 1)[1]
    diff = (values[18]-values[10])*10**6
    assert "5.818096" in tex and abs(diff-arb("5.818096")) < arb("5e-7")
    print("SU(4) plot passed. 21 enclosures, 2 labels and a rise in millionths of", diff.str(22))


if __name__ == "__main__":
    main()
