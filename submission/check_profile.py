"""Recreate and check the sample values in the offline proof guide.

Run from the project root with the numerical paper requirements installed.
This illustrates Theorem 9.1 of short-rises.tex. None of its proof or the
formal SU(n) theorem depends on the illustration.
"""
from collections import defaultdict
from fractions import Fraction
import json
from pathlib import Path
import sys

from flint import arb, ctx, fmpq as Q

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verify"))
import check_su4_pieri as pieri  # noqa: E402
import check_radial_values as radial  # noqa: E402
import check_low_angles as low  # noqa: E402

TIMES = ("0.75", "1", "1.25", "1.5", "1.6", "2")
SCALE = 10**15
DEN = 10000
FIRST = 9900


def real(q):
    return arb(q.numerator)/q.denominator


def nearest(x):
    integer = (SCALE*x+arb(1)/2).floor().unique_fmpz()
    assert integer is not None and abs(SCALE*x-integer) < arb(1)/2
    return int(integer)


def via_shells(data, t):
    # Collect frequencies once per time for the whole graph.
    weights = defaultdict(arb)
    for p, row in data.items():
        scale = (-t*p/4).exp()
        for k, v in row.items():
            if k >= 0:
                weights[k] += scale*(v if k == 0 else 2*v)
    series = [(arb.pi()*k/8, v) for k, v in weights.items()]

    def at(s, derivative=False):
        total = arb(0)
        for omega, weight in series:
            h = omega*s
            total += weight*(-omega*h.sin() if derivative else h.cos())
        # The check in pieri.estimate on each time and order bounds
        # the absolute tail uniformly in s by 1e-65.
        return total+arb(0, arb("1e-65"))

    for k in (0, 1):
        for r in (arb(199)/200, arb(999)/1000):
            assert at(r, k).overlaps(pieri.estimate(data, t, r, k))
    return at


def from_lifts(s, t):
    """Differentiate the confluent Gaussian sum along the same ray.

    The velocity is in turns. At the endpoint, three eigenvalues agree
    because their turns differ by integers. Symmetry of the heat kernel
    projects the velocity to its average on that cluster. The lift
    calculation takes radians as input, so convert the slope at the end.
    """
    v = (Q(-1, 16), Q(11, 16), Q(-5, 16), Q(-5, 16))
    assert 0 < s <= 1
    velocity = v if s < 1 else (v[0], Q(1, 48), Q(1, 48), Q(1, 48))
    y, dy = low.lift_data([s*a for a in v], arb.pi()**2/t)(velocity)
    return y, dy*2*arb.pi()


def line(data, time):
    t = real(Fraction(time))
    first = via_shells(data, t)
    cut = radial.characters(4, t, arb("1e-26"))

    def comparison(q, check_value=True):
        # Two expansions in characters and the separate sum over lifts.
        s = arb(q)
        a, da = first(s), first(s, True)
        c, dc = from_lifts(q, t)
        for delta in (a-c, da-dc):
            assert delta.contains(0) and abs(delta) < arb("1e-63"), (time, q, delta)
        if not check_value:
            return dc
        b = radial.spectral(4, cut, arb(1)/4, s)
        for delta in (a-b, b-c):
            assert delta.contains(0) and abs(delta) < arb("1e-24")
        result = nearest(a)
        assert 0 < result < 2**53 and result == nearest(b) == nearest(c)
        return result

    samples = [comparison(Q(i, DEN)) for i in range(FIRST, DEN+1)]
    left = comparison(Q(143, 144))
    # On this part of the ray, positive curvature and the pattern
    # of signs are the conclusions of the theorem in paper 06.
    assert all(a+c > 2*b for a, b, c in zip(samples, samples[1:], samples[2:]))
    if time == "0.75":
        assert first(arb(1), True) < 0
        foot = None
    else:
        j = 10**12
        a, b = 39*j//40, j
        while b-a > 1:
            k = (a+b)//2
            slope = first(arb(k)/j, True)
            if slope < 0:
                a = k
            else:
                assert slope > 0
                b = k
        assert first(arb(a)/j, True) < 0 < first(arb(b)/j, True)
        assert comparison(Q(a, j), False) < 0 < comparison(Q(b, j), False)
        assert (2*a+1000)//2000 == (2*b+1000)//2000
        foot = a
    if time == "1.5":
        assert foot == 993431899454
        assert (samples[50], samples[90]) == (980141904774616, 980147722870810)
    assert samples[-1] != left and (samples[-1] > left) == (time not in ("0.75", "1"))
    slope = first(arb(143)/144, True)
    assert slope > 0 if time in ("1.6", "2") else slope < 0
    print("Time", time, "minimum lower tick", foot, "rounded difference in 1e-15",
          samples[90]-samples[50])
    return {"time": time, "samples": samples, "at143": left, "minimum": foot}


def generate():
    if not __debug__:
        raise RuntimeError("Enable assertions for this check")
    ctx.prec = 522
    data = pieri.aggregate(pieri.characters())
    rows = [line(data, t) for t in TIMES]
    count = len(rows)*(DEN-FIRST+2)
    print("Three enclosures agree for", count, "Haar densities at 15 decimals.")
    print("Character and lift derivatives agree at all samples and both ends of five minimum brackets.")
    return {"scale": SCALE, "denominator": DEN, "start": FIRST, "profiles": rows}


if __name__ == "__main__":
    text = json.dumps(generate(), separators=(",", ":"))+"\n"
    output = Path(__file__).with_name("su4-profile.json")
    if sys.argv[1:] == ["--write-new"]:
        with output.open("x", encoding="ascii", newline="\n") as stream:
            stream.write(text)
    elif sys.argv[1:]:
        raise SystemExit("Run without flags to check the saved values.")
    if output.read_text(encoding="ascii") != text:
        raise ValueError("Stale SU(4) profile in the guide")
    print("Offline guide data verified.")
