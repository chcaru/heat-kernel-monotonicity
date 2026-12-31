"""Independent exact expansion of the three-coordinate calculation in section 12."""
from itertools import combinations, product
from sympy import Matrix, Poly, Rational, Symbol, cot, csc, expand, limit, pi, symbols, trigsimp


def cross_terms():
    # Treat the nine values of p as indeterminates, keeping only oddness.
    e = [tuple(int(i == j) for j in range(3)) for i in range(3)]
    pairs = list(combinations(range(3), 2))
    signs = (-1, 1)

    def add(x, y):
        return tuple(a + b for a, b in zip(x, y))

    def mul(t, x):
        return tuple(t * a for a in x)

    long = [add(e[i], mul(s, e[j])) for i, j in pairs for s in signs]
    roots = e + long
    coeff = dict(zip(roots, symbols('p:9')))
    C = Symbol("C")

    def p(x):
        return coeff[x] if x in coeff else -coeff[mul(-1, x)]

    def phi(x, y):
        return (p(x) + p(y))*p(add(x, y)) - p(x)*p(y)

    trace = 0
    grad = Matrix.zeros(3, 1)
    for r in roots:
        k = 1 if r in e else Rational(1, 2)
        grad += k*p(r)*Matrix(r)
        trace -= k*Matrix(r).dot(Matrix(r))*(p(r)**2 + C)
    short_long = [phi(e[i], mul(s, e[j])) for i, j in pairs for s in signs]
    long_long = [phi((1, u, 0), (0, -u, v)) for u, v in product(signs, repeat=2)]
    diagonal = -9*C - sum(p(r)**2 for r in long)/2
    residue = expand(trace + grad.dot(grad) - diagonal - sum(short_long) - sum(long_long)/2)
    if not Poly(residue, C, *coeff.values()).is_zero:
        raise ValueError(residue)
    total = 9 + len(short_long) + Rational(len(long_long), 2)
    if (total, total - len(long)//2) != (17, 14):
        raise ValueError(total)
    print("Nine-root polynomial identity checked. The two constants are 17 and 14.")


def primitive():
    y = Symbol('y', real=True)
    g = pi*cot(pi*y)/y - 1/y**2
    if limit(g, y, 0) != -pi**2/3 or trigsimp(g + y*g.diff(y) - 1/y**2 + pi**2*csc(pi*y)**2) != 0:
        raise ValueError("Invalid radial primitive")
    if not 405 - 27*Rational(7, 4)*Rational(22, 7) - 24*Rational(22, 7)**2 > 0:
        raise ValueError("Positive lower bound failed")
    print("The primitive, its value at zero and the positive lower bound agree.")


if __name__ == "__main__":
    cross_terms()
    primitive()
