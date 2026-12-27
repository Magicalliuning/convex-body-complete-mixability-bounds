"""Rational lower bounds in CUBE_TV.md. Run with Python 3 and no packages."""
if not __debug__:
    raise RuntimeError("verify_cube_tv.py must not run with -O/-OO")
from fractions import Fraction as F

def right_inverse(d, q):
    if not (isinstance(d, int) and d >= 1 and isinstance(q, int) and 2 <= q <= 4):
        raise ValueError(f"invalid (d, q): ({d!r}, {q!r})")
    a = F(9,8)
    r = 1-a/q
    L = d*a/r
    S = 1+F(q,q+1)
    j = 1
    while j==1 or L>q**j or L*L*q>2*q**(2*j):
        first = min(F(1), L/q**j)
        second = F(1) if j==1 else min(F(1), L*L*q/(2*q**(2*j)))
        S += 2*(q**j*second+first)
        j += 1
    S += 2*(L+L*L*q/2)*F(1,q**(j-1)*(q-1))
    return S

def cert(d,n):
    if n not in (3, 4, 5):
        raise ValueError(f"n must be in (3, 4, 5), got {n!r}")
    q = n-1
    c = {3:F(1,12),4:F(7,90),5:F(4,143)}[n]**d
    upper = {2:F(1,2),3:F(1,2),4:F(35,54)}[q]
    V = 2**d
    r = 1-F(9,8*q)
    M = (2*r)**(-d)
    B = (upper/r**(q-1))**d
    S = right_inverse(d,q)
    e = min(1/(4*n*q*M*V*S), c/(2*n*n*q*B*M*S))
    p = q*M*V*e
    theta = n*p*S
    if not (0 < p < 1 and 0 < theta <= F(1, 4)):
        raise ValueError(f"p/theta out of bounds: p={p}, theta={theta}")
    if not (n * n * q * B * M * S * e < c * (1 - p) * (1 - theta)):
        raise ValueError(f"repair inequality failed for d={d}, n={n}, e={e}")
    return e

def ceiling_recip(e):
    k = (e.denominator + e.numerator-1)//e.numerator
    if not (k * e >= 1 and (k - 1) * e < 1):
        raise ValueError(f"ceiling_recip check failed for e={e}, k={k}")
    return k

def thresholds(d):
    es=[cert(d,n) for n in (3,4,5)]
    e0=min(es)
    e1=min(F(1,34), e0/(1+F(17*d,16)))
    t=e1/(2*d)
    if not (0 < t < F(1, 16) and 2 * d * t == e1):
        raise ValueError(f"t bound check failed for d={d}, t={t}, e1={e1}")
    if not (1 - ((1 - t) / (1 + t)) ** d <= e1):
        raise ValueError(f"ratio bound check failed for d={d}, t={t}, e1={e1}")
    if not (F(17, 8) * e1 <= F(1, 16)):
        raise ValueError(f"scaled e1 check failed for d={d}, e1={e1}")
    return [ceiling_recip(x) for x in es+[e1,t]]

if __name__=='__main__':
    for d in (1,2,3,4,5,8,10,16):
        print(d, *thresholds(d))
