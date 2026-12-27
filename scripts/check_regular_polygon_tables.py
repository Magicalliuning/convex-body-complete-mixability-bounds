"""Exact checks for the probability tables in either language of the note.

Usage: python3 -I -B -O check_regular_polygon_tables.py path/to/note.md
Python 3.9+ standard library. The argument is read as text, never evaluated.
The geometric and probabilistic proof is in the note.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import total_ordering
from pathlib import Path
import re
import sys


class Invalid(ValueError):
    pass


def need(test, label):
    if not test:
        raise Invalid(label)


def field(k):
    """Q(t) in the power basis, t = 2 cos(pi/k)."""
    need(k in (5, 7), "polygon")
    # t^d = sum(rel[i] * t^i). Both defining polynomials are irreducible
    # by the rational root test. Each has one root in (3/2, 2).
    rel = (1, 1) if k == 5 else (-1, 2, 1)
    d = len(rel)

    def poly(x):
        return x**d - sum(a*x**i for i, a in enumerate(rel))

    # Give the positive root a certified rational bracket for sign tests.
    lo, hi = Q(3, 2), Q(2)
    need(poly(lo) < 0 < poly(hi), "root bracket")
    for _ in range(64):
        mid = (lo + hi) / 2
        if poly(mid) < 0:
            lo = mid
        else:
            hi = mid
    bounds = [(lo**i, hi**i) for i in range(d)]

    @total_ordering
    class Number:
        def __init__(self, *v):
            need(1 <= len(v) <= d and all(isinstance(c, (int, Q)) for c in v),
                 "rational coefficients")
            self.a = tuple(map(Q, v)) + (Q(0),) * (d-len(v))

        def __add__(self, y):
            return Number(*(a+b for a, b in zip(self.a, lift(y).a)))

        __radd__ = __add__

        def __neg__(self):
            return Number(*(-a for a in self.a))

        def __sub__(self, y):
            return self + (-lift(y))

        def __rsub__(self, y):
            return lift(y) - self

        def __mul__(self, y):
            u = [Q(0)] * (2*d-1)
            for i, a in enumerate(self.a):
                for j, b in enumerate(lift(y).a):
                    u[i+j] += a*b
            for j in range(2*d-2, d-1, -1):
                for i, a in enumerate(rel):
                    u[j-d+i] += a*u[j]
            return Number(*u[:d])

        __rmul__ = __mul__

        def __truediv__(self, y):
            z = lift(y)
            # Product over the other roots. Check the result of inversion.
            u = Number(1)
            for x in others:
                value = Number(0)
                for a in reversed(z.a):
                    value = value*x+a
                u = u*value
            norm = (u*z).a
            need(norm[0] and not any(norm[1:]), "norm")
            inverse = Number(*(a/norm[0] for a in u.a))
            need(inverse*z == 1, "inverse")
            return self*inverse

        def __rtruediv__(self, y):
            return lift(y) / self

        def __eq__(self, y):
            return self.a == lift(y).a

        def __lt__(self, y):
            v = (self-y).a
            if not any(v):
                return False
            lower = sum(a*(l if a >= 0 else r) for a, (l, r) in zip(v, bounds))
            upper = sum(a*(r if a >= 0 else l) for a, (l, r) in zip(v, bounds))
            need(lower > 0 or upper < 0, "sign undecided")
            return upper < 0

    def lift(y):
        return y if isinstance(y, Number) else Number(y)

    t = Number(0, 1)
    others = [2-t*t] if k == 5 else [2-t*t, t*t-t-1]
    return Number, t


def weight(formula, t):
    """Recognize only sums of signed integer multiples of 1, t, t^2."""
    term = r"(?:[0-9]*t(?:\^2)?|[0-9]+)"
    need(re.fullmatch(r"[+-]?" + term + r"(?:[+-]" + term + r")*", formula),
         "weight syntax")
    result = 0*t
    for token in re.findall(r"[+-]?[^+-]+", formula):
        s = -1 if token.startswith("-") else 1
        a, _, b = token.lstrip("+-").partition("t")
        result += s*int(a or "1")*(t*t if b else t if "t" in token else 1)
    return result


def read_table(doc):
    groups = defaultdict(list)
    for line in doc.splitlines():
        if not line.startswith("| $(") or line.startswith("| $(k,n)$ |"):
            continue
        fields = [z.strip() for z in line.split("|")[1:-1]]
        need(len(fields) == 5, "matrix fields")
        pair = re.fullmatch(r"\$\(([0-9]+),([0-9]+)\)\$", fields[0])
        need(pair and re.fullmatch(r"\$[^$]+\$", fields[4]), "matrix line")
        need(all(re.fullmatch(r"`[A-G]+`", r) for r in fields[1:4]), "row syntax")
        groups[tuple(map(int, pair.groups()))].append(
            ([r[1:-1] for r in fields[1:4]], fields[4][1:-1]))
    need({p: len(g) for p, g in groups.items()} == {(5, 4): 2, (7, 4): 4, (7, 5): 3},
         "three groups")
    return groups


def geometry(k):
    number, t = field(k)
    A, B, D, E = -t, number(-1), t*t-2, number(2)
    C, F, G = 1+t-t*t, D-1, number(1)
    knots = dict(A=A, B=B, D=D, E=E)
    if k == 7:
        knots.update(C=C, F=F, G=G)
    order = "ABDE" if k == 5 else "ABCFGDE"
    xs = [knots[a] for a in order]
    need(all(a < b for a, b in zip(xs, xs[1:])), "knot order")
    # Generate the vertices by the double-angle recurrence rather than
    # interpolating from the quoted formula alone.
    points = [(E, number(0)), (D, t)]
    for _ in range(2, k//2+1):
        points.append(tuple(D*x-y for x, y in zip(points[-1], points[-2])))
    points.reverse()
    expected = [(A, 1), (D, t), (E, 0)]
    if k == 7:
        expected.insert(1, (C, t*t-1))
    need(points == expected, "vertices")
    segs = list(zip(points, points[1:]))
    area = sum((b-a)*(p+q) for (a, p), (b, q) in segs)
    moment = sum((b-a)*((2*a+b)*p+(a+2*b)*q) for (a, p), (b, q) in segs)/3
    slopes = [(q-p)/(b-a) for (a, p), (b, q) in segs]
    need(area == k*t and moment == 0, "geometry integrals")
    need(all(a > b for a, b in zip(slopes, slopes[1:])), "concavity")

    def height(x):
        for (a, p), (b, q) in segs:
            if a <= x <= b:
                return ((b-x)*p+(x-a)*q)/(b-a)
        raise Invalid("outside polygon")

    H = max(y for x, y in points)
    if k == 7:
        z = 2*t-4
        need(2*E+2*A+z == 0 and C < z < D, "example levels")
        need(height(z)-2 == 2*(2-t)/(D-C) > 0, "example obstruction")
    return t, knots, height, H


def density(c, x):
    a, b, d = c
    if x < a or x > d:
        return 0*x
    if x < b:
        return 2*(x-a)/((b-a)*(d-a))
    return 2*(d-x)/((d-a)*(d-b))


def jump(cols, knot):
    value = 0*knot
    for col in cols:
        if knot in col:
            a, b = [x for x in col if x != knot]
            value += 1/((knot-a)*(knot-b))
    return value


def verify_group(pair, matrices, geo):
    k, n = pair
    t, knots, height, H = geo
    A = knots["A"]
    support = "ABDE" if k == 5 else "ACFGDE" if n == 4 else "ABCDE"
    weights = [weight(f, t) for _, f in matrices]
    need(min(weights) > 0, "positive weights")
    need(sum(weights) == k, "weight total")
    columns = []
    slack = []
    for rows, _ in matrices:
        need(all(len(r) == n and set(r) <= set(support) for r in rows), "shape")
        arr = [[knots[a] for a in r] for r in rows]
        for r in arr:
            need(sum(r) == 0, "row sum")
            slack.append(sum(height(a) for a in r)-2*H)
            need(slack[-1] > 0, "row slack")
        cols = [sorted(c) for c in zip(*arr)]
        need(all(a < b < d or a == b == A < d for a, b, d in cols), "column")
        columns.append(cols)

    # Compare the two piecewise affine functions at EVERY relevant knot.
    # No reliance here on the moment or slope-jump shortcuts.
    for letter in support:
        x = knots[letter]
        value = sum(w*sum(density(c, x) for c in cols)
                    for w, cols in zip(weights, columns))/(k*n)
        need(value == 2*height(x)/(k*t), f"density {pair} at {letter}")

    # Also check the displayed jump identities matrix by matrix.
    if pair == (7, 4):
        C, D, F, G = (knots[a] for a in "CDFG")
        jf = [(F-A)*(F-C)*jump(cols, F) for cols in columns]
        jg = [jump(cols, G) for cols in columns]
        need(jf == [1, A-F, 1, A-F], "F jumps")
        need(jg == [D, 2*F, t-3, t-3], "G jumps")
    if pair == (7, 5):
        jb = [3*jump(cols, knots["B"]) for cols in columns]
        need(jb == [2*t-2, 2*t-2, 1-2*t-t*t], "B jumps")
    return (f"{pair}  matrices={len(matrices)}  rows={len(slack)}  "
            f"columns={n*len(matrices)}  knots={support}  PASS")


def controls(doc, groups, geo):
    """Reject corruptions, including some preserving zero sums and weights."""
    target = {}
    for pair, items in groups.items():
        for i, (rows, formula) in enumerate(items):
            target[pair, i] = " | ".join("`"+r+"`" for r in rows)+" | $"+formula+"$"

    def trial(name, edits, reason):
        mutated = doc
        for pair, i, old, new in edits:
            sample = target[pair, i]
            need(mutated.count(sample) == 1 and old in sample, "control anchor")
            mutated = mutated.replace(sample, sample.replace(old, new, 1), 1)
        try:
            altered = read_table(mutated)
            for p in {item[0] for item in edits}:
                verify_group(p, altered[p], geo[p[0]])
        except Invalid as exc:
            need(str(exc).startswith(reason), f"wrong rejection for {name}: {exc}")
            print(f"REJECT {name} ({exc})")
            return
        raise Invalid(f"accepted control {name}")

    p, q, r = (5, 4), (7, 4), (7, 5)
    trial("decimal", [(p, 0, "8-4t", "8.0-4t")], "weight syntax")
    trial("total", [(p, 0, "8-4t", "9-4t")], "weight total")
    trial("signed", [(p, 0, "8-4t", "-1"), (p, 1, "4t-3", "6")], "positive")
    trial("length", [(r, 0, "ACDEB", "ACDE")], "shape")
    trial("sum", [(p, 0, "ADEB", "ADEE")], "row sum")
    trial("repeat", [(p, 0, "ADEB", "ADBE")], "column")
    trial("left endpoint", [(p, 0, "ADEB", "DAEB")], "density (5, 4) at A")
    trial("exchange weights", [(q, 1, "2t-3", "2t^2-t-3"),
                               (q, 2, "2t^2-t-3", "2t-3")], "density (7, 4)")
    trial("replace matrix", [(r, 2, "`BDAEC` | `CEDBA`", "`BCDEA` | `EDABC`")],
          "density (7, 5) at B")


def main(path):
    doc = Path(path).read_text(encoding="utf-8")
    groups = read_table(doc)
    geo = {k: geometry(k) for k in (5, 7)}
    for pair, matrices in groups.items():
        print(verify_group(pair, matrices, geo[pair[0]]))
    controls(doc, groups, geo)
    print("PASS exact tables, all knot densities, row bounds and nine controls")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Supply one Markdown note.")
    try:
        main(sys.argv[1])
    except (Invalid, OSError) as err:
        raise SystemExit(f"FAIL: {err}")
