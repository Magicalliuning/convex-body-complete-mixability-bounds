"""Exact checks for the three positive slice kernels in INTERVAL_KERNELS.md."""
if not __debug__:
    raise RuntimeError("verify_interval_kernels.py must not run with -O/-OO")
from fractions import Fraction as F
from math import factorial, comb

# Sparse polynomials in x (the fixed coordinate), t (the positive sum).
def clean(p):
    return {k:F(c) for k,c in p.items() if c}

class Poly:
    def __init__(self, p):
        self.c = clean(p if isinstance(p, dict) else {(0,0):p})

    def __add__(self, y):
        if not isinstance(y, Poly):
            y = Poly(y)
        u = self.c.copy()
        for k,v in y.c.items():
            u[k] = u.get(k,0)+v
        return Poly(u)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k:-v for k,v in self.c.items()})

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return y + (-self)

    def __mul__(self, y):
        if not isinstance(y, Poly):
            y = Poly(y)
        z = {}
        for (a,b),v in self.c.items():
            for (c,d),w in y.c.items():
                k = (a+c,b+d)
                z[k] = z.get(k,0)+v*w
        return Poly(z)

    __rmul__ = __mul__

    def __pow__(self, n):
        if not (isinstance(n, int) and n >= 0):
            raise ValueError(f"exponent must be nonnegative int, got {n!r}")
        p = Poly(1)
        for _ in range(n):
            p = p*self
        return p

    def integ(self, a, b):
        z = Poly(0)
        for (i,j),v in self.c.items():
            z += (v/(j+1))*(X**i)*(b**(j+1)-a**(j+1))
        if not all(k[1] == 0 for k in z.c):
            raise ValueError(f"non-constant T exponent remains in integral: {z.c}")
        return z

X = Poly({(1,0):1})
T = Poly({(0,1):1})

def kernel3(t,a):
    # a and t-a have the same sign after reflection to positive values.
    return 2+21*t**2-12*t**3+(12*t-6)*a*(t-a)

def g(n,t):
    if n==4:
        return 3+12*t**5
    if n==5:
        return 4+255*t-594*t**2+346*t**3
    raise ValueError

def h(n,t):
    if n==4:
        return 5+4*sum(t**i for i in range(1,6))
    if n==5:
        return 13+12*t
    raise ValueError

def spline(r,t,k):
    # Density of the sum of r independent U[0,1] on k<t<k+1.
    if k<0 or k>=r:
        return Poly(0)
    return sum(F((-1)**i*comb(r,i),factorial(r-1))*(t-i)**(r-1)
               for i in range(k+1))

def slice_mass(n, corrupt=False):
    if n==3:
        z = kernel3(X,T).integ(0,X)+2*kernel3(T,X).integ(X,1)
        return z - (X*X if corrupt else 0)
    z = g(n,X)*spline(n-1,X,0)
    for j in range(1,n-1):
        for a,b,k,l in [(X,1,0,0),(1,1+X,0,1),(1+X,2,1,1)]:
            term = spline(j,T-X,k)*spline(n-1-j,T,l)
            w = g(n,T) if not l else h(n,T-1)
            if corrupt and l:
                w += T-1
            z += comb(n-1,j)*(term*w).integ(a,b)
    return z

def main():
    if not (21 - 12 - F(6, 4) > 0):
        raise ValueError("kernel3 positivity check failed")
    if not (4 * 255 * 346 - 594**2 > 0):
        raise ValueError("g(5,t) discriminant positivity check failed")
    for n, floor, bound in [(3,2,25),(4,3,25),(5,4,605)]:
        z = slice_mass(n)
        if not (set(z.c) == {(0, 0)} and z.c[0, 0] > 0):
            raise ValueError(f"slice_mass({n}) not positive constant: {z.c}")
        if not any(i for i, j in slice_mass(n, True).c):
            raise ValueError(f"corrupt slice_mass({n}) was not detected")
        norm = 2*z.c[0,0]
        print(n,'one-coordinate density', z.c[0,0], 'mass', norm,
              'normalized lower', F(floor)/norm, 'upper', F(bound)/norm)

if __name__=='__main__':
    main()
