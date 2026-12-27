"""Exact author-side checks for the three matrices printed in the proof.

Python 3.9+, standard library only.  No floats, sampling or code evaluation.
Pass the path to the Markdown note as the only argument.  Its three LaTeX
matrices and weight tuple are the data.  See the note for the measure argument.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering
from itertools import combinations
from pathlib import Path
import re
import sys


class Invalid(ValueError):
    pass


def need(ok, reason):
    if not ok:
        raise Invalid(reason)


def sign(x):
    return int(x > 0) - int(x < 0)


@total_ordering
@dataclass(frozen=True, eq=False)
class Q:
    """a + b sqrt(5), with rational coefficients."""
    a: F
    b: F = F(0)

    def __post_init__(self):
        for name in ("a", "b"):
            x = getattr(self, name)
            if not isinstance(x, (int, F)):
                raise TypeError("exact rational input required")
            object.__setattr__(self, name, F(x))

    def __add__(self, other):
        y = lift(other)
        return Q(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-lift(other))

    def __rsub__(self, other):
        return lift(other) - self

    def __mul__(self, other):
        y = lift(other)
        return Q(self.a*y.a + 5*self.b*y.b, self.a*y.b + self.b*y.a)

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = lift(other)
        norm = y.a*y.a - 5*y.b*y.b
        return self * Q(y.a/norm, -y.b/norm)

    def __rtruediv__(self, other):
        return lift(other) / self

    def __eq__(self, other):
        if not isinstance(other, (int, F, Q)):
            return NotImplemented
        y = lift(other)
        return (self.a, self.b) == (y.a, y.b)

    def __lt__(self, other):
        d = self - other
        if d.a*d.b >= 0:
            return (d.a + d.b) < 0
        return sign(d.a)*sign(d.a*d.a - 5*d.b*d.b) < 0

    def __abs__(self):
        return -self if self < 0 else self

    def __str__(self):
        return f"({self.a}, {self.b})"


def lift(x):
    return x if isinstance(x, Q) else Q(x)


root = Q(0, 1)
m = 1/root
t = (root-1)/2
a = (3*m-1)/2
c = (1+m)/2
knots = (Q(0), a, t, c, Q(1))
symbols = dict(zip("0atc1", knots))
weight_values = {"m": m, "3/5-m": F(3, 5)-m, "2/5": Q(F(2, 5))}


def read_note(path):
    raw = path.read_text(encoding="utf-8")
    compact = re.sub(r"\s+|\\,", "", raw)
    entries = re.findall(r"M_([123])=\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}", compact)
    need([i for i, _ in entries] == ["1", "2", "3"], "matrix labels")
    matrices = []
    for _, data in entries:
        rows = [line.split("&") for line in data.split(r"\\")]
        need(len(rows) == 3 and all(len(row) == 3 for row in rows), "shape")
        matrices.append([[symbols[x] for x in row] for row in rows])
    weights = re.findall(r"\(p_1,p_2,p_3\)=\(([^()]+)\)", compact)
    need(len(weights) == 1, "weight tuple")
    return matrices, [weight_values[x] for x in weights[0].split(",")]


def height(x):
    # Linear interpolation of the transformed pentagon's upper vertices.
    return t+(1-t)*x/t if x <= t else (1-x)/(1-t)


def geometry():
    need(0 < a < m < t < c < 1 and 2*t > 1, "ordering")
    need(t*t == 1-t and c*t == m and c*t*t == 1-c, "golden ratios")
    need(1+2*t == root and m*(1+t*t) == t, "horizontal map")
    need(t+c == 3*m == 1+2*a and 1/t+1/c == 3, "knots")
    need(F(3, 5)-m == 2*m*a and height(c) == c, "coefficients")
    # Integrate twice the height and its first moment by linear segments.
    area, moment = Q(0), Q(0)
    for x, y in ((Q(0), t), (t, Q(1))):
        p, q = height(x), height(y)
        area += (y-x)*(p+q)
        moment += (y-x)*((2*x+y)*p + (x+2*y)*q)/3
    need(area == 1/c and moment == area*m, "area and centroid")
    return area


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def cross(x, y):
    return [x[i-2]*y[i-1] - x[i-1]*y[i-2] for i in range(3)]


def check_sections(rows):
    # Cut the closed lambda triangle by all three equations U_i=t.
    # On each closed cell, each half-width is affine in lambda. Every
    # vertex is the intersection of two independent boundary lines.
    cols = list(zip(*rows))
    lines = [[Q(int(i == j)) for i in range(3)] for j in range(3)]
    lines += [[v-t for v in col] for col in cols]
    vertices = []
    for u, v in combinations(lines, 2):
        vec = cross(u, v)
        if sum(vec) == 0:
            continue
        point = [z/sum(vec) for z in vec]
        if min(point) < 0 or point in vertices:
            continue
        vertices.append(point)
        h = [height(dot(point, col)) for col in cols]
        need(min(h) >= 0 and 2*max(h) <= sum(h), "section triangle")
    need(len(vertices) >= 3, "simplex vertices")
    # Also check the stronger row inequality used in the handwritten proof.
    for row in rows:
        for i in range(3):
            need(t*t*abs(row[i-1]-row[i-2]) <= 1-row[i], "row bound")
    return len(vertices)


def density(col, x):
    lo, mid, hi = sorted(col)
    need(lo < mid < hi or lo == mid == 0 < hi, "column type")
    if x < lo or x > hi:
        return Q(0)
    if x < mid:
        return 2*(x-lo)/((mid-lo)*(hi-lo))
    return 2*(hi-x)/((hi-mid)*(hi-lo))


def check(matrices, weights, shuffled=True, verbose=False):
    area = geometry()
    need(len(matrices) == len(weights) == 3, "count")
    need(min(weights) > 0 and sum(weights) == 1, "probability")
    counts = []
    for rows in matrices:
        for row in rows:
            need(min(row) >= 0 and max(row) <= 1, "range")
            need(sum(row) == 3*m, "row sum")
        counts.append(check_sections(rows))
        need(all(x in knots for row in rows for x in row), "knot set")
    if verbose:
        print("PASS section triangle on all cells; distinct vertices per matrix:", counts)
        print("density coefficients (r, s) stand for r + s sqrt(5)")
    # Match every knot, independently of the two-moment argument.
    for label, x in zip("0atc1", knots):
        g = Q(0)
        for weight, rows in zip(weights, matrices):
            vals = [density(col, x) for col in zip(*rows)]
            g += weight*(sum(vals)/3 if shuffled else vals[0])
        target = 2*height(x)/area
        need(g == target, "density at "+label)
        if verbose:
            print(f"  {label}: {g} = {target}")
    if verbose:
        print("PASS all four affine intervals; all columns atomless")


def negative_tests(matrices, weights):
    from copy import deepcopy

    def reject(label, reason, mats=matrices, probs=weights, shuffled=True):
        try:
            check(mats, probs, shuffled)
        except Invalid as exc:
            need(str(exc) == reason, label+" rejected at unexpected step: "+str(exc))
            print(f"REJECT {label} -> {exc}")
            return
        raise Invalid("negative control accepted: "+label)

    p, q, r = weights
    eps = Q(F(1, 1000000))
    reject("extra mass", "probability", probs=[p+eps, q, r])
    reject("mass preserved", "density at 0", probs=[p+eps, q, r-eps])
    reject("mass and density at zero preserved", "density at a",
           probs=[p+eps, q-a*eps, r-(1-a)*eps])
    reject("no output permutation", "density at 0", shuffled=False)
    bad = deepcopy(matrices)
    bad[0][0][2] = Q(0)
    reject("wrong row sum", "row sum", mats=bad)
    bad[0][0] = [Q(1), Q(0), 2*a]
    reject("same row sum, unbalanced tip", "section triangle", mats=bad)
    bad[0] = [[Q(1), a, a] for _ in range(3)]
    reject("constant column", "column type", mats=bad)
    print("PASS all seven negative controls")


if __name__ == "__main__":
    need(len(sys.argv) == 2, "usage: python3 -I -B check_pentagon.py proof.md")
    path = Path(sys.argv[1])
    print("Input:", path.name)
    mats, probs = read_note(path)
    check(mats, probs, verbose=True)
    negative_tests(mats, probs)
