"""非对称多边形必要条件探测。闭胞元允许重合边界，边缘按面积分配。"""
from fractions import Fraction as F
from math import lcm,gcd
from itertools import combinations_with_replacement
from collections import Counter
from functools import reduce
from operator import mul
from pathlib import Path
from exact_phase1 import solve,check
import json,sys


def edges(P):
    return zip(P,P[1:]+P[:1])


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def sub(a,b):
    return a[0]-b[0],a[1]-b[1]


def area(P):
    return sum(det(a,b) for a,b in edges(P))


def centroid(P):
    return tuple(F(sum((a[j]+b[j])*det(a,b) for a,b in edges(P)),3*area(P)) for j in range(2))


def clip(P,j,side,t):
    out=[]
    for a,b in edges(P):
        A,B=(a[j]-t)*side,(b[j]-t)*side
        if A>=0: out.append(a)
        if A*B<0:
            q=F(A,A-B)
            out.append(tuple(x+q*(y-x) for x,y in zip(a,b)))
    return out


def cells(P,k):
    low=[min(x[j] for x in P) for j in range(2)]
    high=[max(x[j] for x in P) for j in range(2)]
    def lines(j):
        return [low[j]+F(i,k)*(high[j]-low[j]) for i in range(k+1)]
    X,Y=lines(0),lines(1)
    for i in range(k):
        Q=clip(clip(P,0,1,X[i]),0,-1,X[i+1])
        for j in range(k):
            R=clip(clip(Q,1,1,Y[j]),1,-1,Y[j+1])
            if area(R)>0: yield (i,j),R


def scaled_ints(seq):
    m=lcm(*(v.denominator for v in seq))
    ints=[int(v*m) for v in seq]
    g=gcd(*ints)
    return [x//g for x in ints] if g else ints


def make(P,k,n):
    if area(P)<=0 or any(det(sub(b,a),sub(t,a))<0 for a,b in edges(P) for t in P):
        raise ValueError("input is not convex ccw")
    c=centroid(P)
    CS=list(cells(P,k))
    if sum(area(Q) for _,Q in CS)!=area(P): raise ValueError("area loss")
    b=scaled_ints([area(Q) for _,Q in CS])
    dirs=[(1,0),(-1,0),(0,1),(0,-1)]
    for a,t in edges(P):
        v=sub(t,a)
        q=(v[1],-v[0])
        if q not in dirs: dirs.append(q)
    HS=[]
    for u in dirs:
        HS.append(scaled_ints([max((x-c[0])*u[0]+(y-c[1])*u[1] for x,y in Q) for _,Q in CS]))
    cols=[]
    for S in combinations_with_replacement(range(len(CS)),n):
        if all(sum(h[i] for i in S)>=0 for h in HS):
            cols.append(tuple(Counter(S).items()))
    return b,cols,CS


def run(P,k,n):
    b,cols,CS=make(P,k,n)
    res=solve(cols,b)
    check(cols,b,res)
    print("n",n,"grid",k,"cells",len(CS),"tuples",len(cols),"simplex",res["steps"],
          "feasible",res["feasible"], "centroid",list(map(str,centroid(P))),flush=True)
    if res["feasible"]:
        res["tuples"]=[[[i for i,c in cols[j] for _ in range(c)],z] for j,z in res.pop("sol").items()]
    return dict(polygon=P,k=k,n=n,b=b,cell_ids=[idx for idx,_ in CS],count=len(cols),**res)


CASES={
    "pentagon":[(0,0),(13,0),(15,5),(8,11),(1,7)],
    "cut_corner":[(0,0),(97,0),(98,1),(1,99),(0,98)],
    "near_triangle":[(0,0),(100,0),(99,2),(3,99),(1,100),(0,99)],
    "heptagon":[(-3,1),(1,-3),(6,-2),(9,1),(8,5),(4,8),(-1,6)],
    "trapezoid":[(0,0),(23,0),(14,7),(6,7)],
    "slanted":[(0,0),(90,87),(102,99),(103,101),(13,15),(0,1)],
    "asymmetric_six":[(-6,1),(0,-4),(9,-2),(11,1),(9,7),(1,6)],
    "thin_tip":[(0,0),(1000,0),(981,20),(190,832),(0,1001)]
}


if __name__=="__main__":
    data=[]
    for name,P in CASES.items():
        print(name,flush=True)
        for n,k in ((3,6),(3,8),(4,4)):
            data.append({"case":name,**run(P,k,n)})
    Path("grid_probe.json").write_text(json.dumps(data,separators=(",",":"))+"\n")
