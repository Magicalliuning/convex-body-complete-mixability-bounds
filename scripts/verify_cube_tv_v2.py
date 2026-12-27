"""Rational lower bounds in CUBE_TV.md. Run with Python 3 and no packages."""
if not __debug__:
    raise RuntimeError("This verifier requires standard Python without -O or -OO")
from fractions import Fraction as F

def right_inverse(d, q):
    if not (d>=1 and 2<=q<=4):
        raise ValueError("failed inequality d>=1 and 2<=q<=4")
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
    if not (n in (3,4,5)):
        raise ValueError("failed inequality n in (3,4,5)")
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
    if not (0<p<1 and 0<theta<=F(1,4)):
        raise ValueError("failed inequality 0<p<1 and 0<theta<=F(1,4)")
    if not (n*n*q*B*M*S*e < c*(1-p)*(1-theta)):
        raise ValueError("failed inequality n*n*q*B*M*S*e < c*(1-p)*(1-theta)")
    return e

def ceiling_recip(e):
    k = (e.denominator + e.numerator-1)//e.numerator
    if not (k*e>=1 and (k-1)*e<1):
        raise ValueError("failed inequality k*e>=1 and (k-1)*e<1")
    return k

def thresholds(d):
    es=[cert(d,n) for n in (3,4,5)]
    e0=min(es)
    e1=min(F(1,34), e0/(1+F(17*d,16)))
    t=e1/(2*d)
    if not (0<t<F(1,16) and 2*d*t==e1):
        raise ValueError("failed inequality 0<t<F(1,16) and 2*d*t==e1")
    if not (1-((1-t)/(1+t))**d<=e1):
        raise ValueError("failed inequality 1-((1-t)/(1+t))**d<=e1")
    if not (F(17,8)*e1 <= F(1,16)):
        raise ValueError("failed inequality F(17,8)*e1 <= F(1,16)")
    return [ceiling_recip(x) for x in es+[e1,t]]

EXPECTED = {
    1: [9508,14118,101238,208803,417605],
    2: [295933,290040,5711639,17848869,71395476],
    3: [7107825,5724584,326147964,1365744598,8194467585],
    4: [140533731,109807452,18404626365,96624288416,772994307323],
    5: [2731134502,1680376652,1033668937732,6525035169430,65250351694297],
}

def check():
    for d,expected in EXPECTED.items():
        if thresholds(d)!=expected:
            raise ValueError(f"table mismatch at d={d}")

if __name__=='__main__':
    check()
    for d in (1,2,3,4,5,8,10,16):
        print(d, *thresholds(d))
