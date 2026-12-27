"""Independent height validation by even moments. No LP or spline evaluator."""
if not __debug__:
    raise RuntimeError("run without -O or -OO")
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from math import comb
from copy import deepcopy
import json

ROOT=Path(__file__).resolve().parent
CASES=(("height4_4.json",4,4),("height4_5.json",4,5),("height5_5.json",5,5))


def need(condition,msg):
    if not condition:
        raise ValueError(msg)


def unique(items):
    d=dict(items)
    need(len(d)==len(items),"duplicate key")
    return d


def reject_numeric(_):
    raise ValueError("only JSON integers")


def check_half(W,j,sign,D,N,n):
    # F(x)=sum |x_i|-(N-1)|x_j| is convex on a fixed sign half.
    if not any(sign*r[j]>0 for r in W):
        return
    corners=[r for r in W if sign*r[j]>=0]
    for a,b in combinations(W,2):
        if a[j]*b[j]<0:
            corners.append([Q(a[j]*y-b[j]*x,a[j]-b[j]) for x,y in zip(a,b)])
    cap=(n-N+1)*D
    def phi(x):
        return sum(map(abs,x))-(N-1)*abs(x[j])
    need(all(phi(x)<=cap for x in corners),"unsafe sign half")
    center=[Q(sum(t),len(corners)) for t in zip(*corners)]
    need(phi(center)<cap,"flat equality on sign half")


def moments(t,r):
    # coefficients of product_i (1-z*t_i)^(-1)
    v=[1]+[0]*(2*r-2)
    for a in t:
        for j in range(1,len(v)):
            v[j]+=a*v[j-1]
    return v[::2]


def verify(obj,N,n):
    need(type(obj) is dict and set(obj)=={"N","n","D","atoms"},"schema")
    D=obj["D"]
    need(type(D) is int and D>0 and type(obj["N"]) is int and type(obj["n"]) is int
         and (obj["N"],obj["n"])==(N,n) and n>=N>=4,"parameters")
    A=obj["atoms"]
    need(type(A) is list and len(A)>=2,"atom list")
    r=D*(n-1)
    tot=[Q(0)]*r
    for h,item in enumerate(A):
        need(type(item) is list and len(item)==2 and type(item[0]) is str,"atom")
        w=Q(item[0])
        need(w>0 and str(w)==item[0],"weight")
        W=item[1]
        need(type(W) is list and len(W)==n,"rows")
        for row in W:
            need(type(row) is list and len(row)==n and all(type(x) is int and abs(x)<=D
                 for x in row) and sum(row)==0,"vertex")
        if h==0:
            need(W==[[int(i==j)-int(j==(i+1)%n) for j in range(n)] for i in range(n)]
                 and D==n-1,"central cycle")
        for j,t in enumerate(zip(*W)):
            need(min(t)<max(t),"point mass")
            for sign in (-1,1):
                check_half(W,j,sign,D,N,n)
            for i,x in enumerate(moments(t,r)):
                tot[i]+=w*x
    for i,z in enumerate(tot):
        need(z*comb(N+2*i-1,2*i)==n*D**(2*i)*comb(n+2*i-1,2*i),
             "moment "+str(2*i))
    return len(A),r


def controls(obj,N,n):
    items=[deepcopy(obj) for _ in range(8)]
    items[0]["D"]+=1
    items[1]["atoms"][0][1][0][0]=True
    items[2]["atoms"][1][1][0][0]+=1
    items[3]["atoms"].pop()
    items[4]["atoms"][1][0]="-1"
    items[5]["atoms"][1][1]=[[0]*n for _ in range(n)]
    # Preserve mass and all vertices, but change the even moments.
    u,v=items[6]["atoms"][:2]
    eps=Q(u[0])/2
    u[0],v[0]=str(eps),str(Q(v[0])+eps)
    items[7]["atoms"][0][1].reverse()
    for idx,bad in enumerate(items):
        try:
            verify(bad,N,n)
        except ValueError as exc:
            if idx==6:
                need(str(exc).startswith("moment "),"wrong mutation diagnostic")
            continue
        raise RuntimeError("accepted mutation "+str(idx))
    return len(items)


if __name__=="__main__":
    for filename,N,n in CASES:
        obj=json.loads((ROOT/filename).read_text(encoding="utf8"),object_pairs_hook=unique,
                       parse_constant=reject_numeric,parse_float=reject_numeric)
        print(filename,verify(obj,N,n),"mutations",controls(obj,N,n),flush=True)
