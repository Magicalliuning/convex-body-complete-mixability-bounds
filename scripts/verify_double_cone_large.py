"""Exact rational bounds used in DOUBLE_CONE_LARGE.md; no external packages."""
if not __debug__:
    raise RuntimeError("use standard Python, without -O or -OO")
from fractions import Fraction as Q

def demand(condition, reason):
    if not condition:
        raise ValueError(reason)

def elo(x, t=70):
    # For x>=0, exp(-x) >= inverse of an upper bound on exp(x).
    x = Q(x)
    demand(0 <= x < t+2, "Taylor range")
    term, s = Q(1), Q(1)
    for j in range(1,t+1):
        term = term*x/j
        s += term
    return 1/(s+term*x/(t+1)/(1-x/(t+2)))

def ehi(x, t=70):
    x = Q(x)
    demand(0 <= x, "Taylor sign")
    term, s = Q(1), Q(1)
    for j in range(1,t+1):
        term = term*x/j
        s += term
    return 1/s

def check():
    a0=Q(64,65)
    L=Q(171,100)
    mass=1-(1+L)*ehi(L)
    demand(mass > Q(509,1000), "left mass")
    m=33
    J=Q(3,10)*m
    G=Q(14,100)
    H=Q(44,1000)
    rg=Q(4,5)
    rh=Q(3,2)
    tiny=Q(15,100000)
    demand((J/rg+2+rg/J)/(4*m*rg)<G, "first group reserve")
    demand((J/rh+2+rh/J)/(2*(2*m+1)*rh)<H, "second group reserve")
    demand(m*(1+J)*ehi(J)<Q(183,10000), "partners total")
    demand((m+1)*(1+J)*ehi(J)<Q(19,1000), "peeled mass")
    b=Q(12,5)
    v=b+m*(b-L-Q(3,10))
    demand(m*(1+v)*ehi(v)<tiny, "partners on left")
    demand(Q(509,1000)+G*(a0+rg-L)-H*(a0+L+rh-Q(384,100))-tiny>Q(1,2),
           "left mass after subtracting reserves")
    nodes=[a0-rg,Q(68,100),Q(23,10),Q(33,10),Q(45,10)]
    rates=[G, G+H+Q(31,1000), H+Q(31,1000), H]
    for i,c in enumerate(rates):
        for x in nodes[i:i+2]:
            z=max(x*x-2*x+x*x/64,Q(0))/(2*(64-x))
            demand(x*elo(x+z)>c, f"minimum for interval {i}")
    worst=Q(-1)
    for j in range(64):
        u=Q(j,4096)
        v=Q(j+1,4096)
        Z=elo(L)*(1-L*L*v/(2*(1-L*v)))
        num=1-(1+L+(1+u)**2*L**2)*Z
        demand(num<0,"sign of numerator")
        bound=num/((1+v)*(1+2*v))
        a=1/(1+u)
        bound+=G*rg*(a+rg-L)+H*Q(1,200)+Q(3,2)*tiny
        worst=max(worst,bound)
        demand(bound < -Q(1,1000), "truncated first moment")
    demand(G*rg+H*Q(3,5)<Q(509,1000),"monotonicity in a")
    print("OK 64 rational intervals; worst bound scaled up to 1/1000000:",
          -((-1000000*worst)//1))
    print("OK 8 endpoint bounds, 2 reserves, 3 tail bounds, left mass")

if __name__=='__main__':
    check()
