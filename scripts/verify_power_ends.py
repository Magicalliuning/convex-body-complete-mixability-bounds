"""Rational interval proof for the endpoint inequality in POWER_ENDS.md.
All functions below are one-sided estimates. No sampling or floating point.
"""
from fractions import Fraction as Q
from math import factorial
from functools import lru_cache


def ensure(c):
    if not c:
        raise ArithmeticError("bound failed")


def ceil6(x):
    return Q(-((-x.numerator*10**6)//x.denominator),10**6)


def floor6(x):
    return Q((x.numerator*10**6)//x.denominator,10**6)


@lru_cache(None)
def series(x,shift,upper):
    # sum x^j/(j+shift)!  with nonnegative x<=4
    ensure(0<=x<=4 and shift in (0,1,2))
    L=18
    val=Q(0)
    for j in range(L,-1,-1):
        val=val*x+Q(1,factorial(j+shift))
    if upper:
        val+=x**(L+1)/factorial(L+1+shift)/(1-x/(L+2+shift))
        return ceil6(val)
    return floor6(val)


def upper_E(x):
    # Integral from 0 to 1 of exp(-x*t); even Taylor polynomial is an upper bound.
    ensure(0<=x<=4)
    val=Q(0)
    for j in range(18,-1,-1):
        val=-val*x+Q(1,factorial(j+1))
    return ceil6(val)


@lru_cache(None)
def upper_log(z):
    # log(1+2z)/z, including z=0 by continuity
    q=z/(1+z)
    U=sum(q**(2*j)/(2*j+1) for j in range(8))
    U+=q**16/17/(1-q*q)
    return ceil6(2*U/(1+z))


def upper_Y(L):
    # L = upper lambda, y in [0,1] is reciprocal of b.
    # The expression grows with lambda, and E is decreasing.
    M=120
    return max(L*(1+2*Q(i+1,M))*upper_E(L*Q(i,M)) for i in range(M))


def check():
    zcount=50
    ensure(Q(19,10)*series(Q(19,10),2,True)<2)
    best=Q(0)
    tailbest=Q(0)
    count=0
    skipped=0
    for j in range(zcount):
        z=Q(j,zcount)
        Z=Q(j+1,zcount)
        e=series(upper_log(z),0,True)/series(Q(4),0,False)
        v=e*(Z+Q(1,4))*(32+24/(1+z)+8/((1+z)*(1+2*z)))/4
        tailbest=max(tailbest,v)
    for i in range(76,160):
        l,L=Q(i,40),Q(i+1,40)
        Y=upper_Y(L)
        ensure(Y>=2)
        for j in range(zcount):
            z,Z=Q(j,zcount),Q(j+1,zcount)
            if L*series(L*Z,2,True)<2:
                skipped+=1
                continue
            C=1/(l*series(l*z,1,False))
            e=series(upper_log(z),0,True)/series(l,0,False)
            P=Y**2*(Y-2)+2*C*Y**2*(Y-1)/(1+z)+2*C*C*Y**3/((1+z)*(1+2*z))
            ratio=e*(Z+C)*P/4
            if ratio>best:
                best=ratio
                where=(i,j)
            count+=1
    print("active",count,"excluded",skipped,"tail",zcount)
    print("upper bounds rounded up",ceil6(best),ceil6(tailbest),"largest box",where)
    ensure(count+skipped==4200 and best<Q(99,100) and tailbest<Q(99,100))


if __name__=="__main__":
    check()
