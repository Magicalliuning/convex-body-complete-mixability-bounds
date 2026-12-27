"""Search for finite rational signed-height matrices."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement,product
from math import gcd,lcm
from pathlib import Path
import json,random,sys
from exact_phase1 import solve,check


def valid(x,D,N):
    return (max(map(abs,x))<=D and sum(x)==0 and
            sum(map(abs,x))-(N-1)*min(map(abs,x))<=(len(x)-N+1)*D)


def pair(a,b,D,N):
    for s,t in zip(a,b):
        if s*t>=0:continue
        if sum(abs(t*x-s*y) for x,y in zip(a,b))>(len(a)-N+1)*D*abs(t-s):
            return False
    return True


def pieces(N,n,D):
    L=lcm(*range(1,2*D+1))
    S=tuple(i for i in range(1,n*D) if i%n)
    X=S+tuple(-s for s in S)
    @lru_cache(None)
    def B(t):
        a,b=t[0],t[-1]
        if b==a:return (0,)*len(X)
        r=L//(b-a)
        if len(t)==2:return tuple(r if n*a<s<n*b else 0 for s in X)
        return tuple(r*((x-n*a)*u+(n*b-x)*v) for x,u,v in zip(X,B(t[:-1]),B(t[1:])))
    @lru_cache(None)
    def row(t):
        g=B(t)
        return tuple((n-1)*(a+b) for a,b in zip(g,g[len(S):]))
    def col(W):
        if any(min(t)==max(t) for t in zip(*W)):return None
        return tuple(map(sum,zip(*(row(tuple(sorted(t))) for t in zip(*W)))))
    scale=n**(n-2)*L**(n-1)
    goal=tuple(n*(N-1)*(n*D-s)**(N-2)*scale//(D*(n*D)**(N-2)) for s in S)
    return col,goal


def anchor(n,D):
    a=(D+n-2)//(n-1)
    return [tuple(a*(int(j==i)-int(j==(i+1)%n)) for j in range(n)) for i in range(n)]


def search(N,n,D,limit=3000,seed=1,reserve=10000,zero=True):
    col,goal=pieces(N,n,D)
    anchor0=anchor(n,D)
    if not all(valid(w,D,N) for w in anchor0):return
    fixed=col(anchor0)
    base=tuple(b*reserve-a for a,b in zip(fixed,goal))
    if min(base)<0:return
    apex=(D,)+(-(D//(n-1)),)*(n-1)
    R=random.Random(seed)
    roots=[]
    for t in combinations_with_replacement(range(-D,D+1),n):
        if valid(t,D,N) and t[-1]>0:roots.append(t)
    print("case",N,n,D,"roots",len(roots),"anchor",reserve,flush=True)
    pool={}
    z=(0,)*n
    for j in range(limit):
        if j%3==0 and sum(apex)==0:
            W=[apex]
        else:W=[]
        if zero:W.append(z)
        for _ in range(100):
            if len(W)==n:break
            if R.random()<0.18 and W:
                w=R.choice(W)
            elif R.random()<0.1:
                w=z
            else:
                w=list(R.choice(roots));R.shuffle(w);w=tuple(w)
            if all(pair(w,u,D,N) for u in W):
                W.append(w)
        if len(W)!=n:continue
        if not zero:
            # Sufficient strictness, possibly with sign changes, checked later.
            if not any(sum(map(abs,w))<(n-N+1)*D for w in W):continue
        v=col(W)
        if v is not None:pool[v]=W
    print("columns",len(pool),flush=True)
    if not pool:return
    div=[gcd(t,*vs) for t,vs in zip(base,zip(*pool))]
    a=[[x//y for x,y in zip(v,div)] for v in pool]
    rhs=[x//y for x,y in zip(base,div)]
    coef=[gcd(*v) for v in a]
    cols=[[(i,v//q) for i,v in enumerate(c) if v] for c,q in zip(a,coef)]
    factors=[max(1,100000//max(v for i,v in c)) for c in cols]
    cols=[[(i,v*w) for i,v in c] for c,w in zip(cols,factors)]
    r=solve(cols,rhs,limit=3000)
    check(cols,rhs,r)
    print("found",r["feasible"],r["steps"],flush=True)
    if not r["feasible"]:return
    allW=list(pool.values())
    atoms=[[str(Q(1,reserve)),anchor0]]
    for i,v in r["sol"].items():
        atoms.append([str(Q(v*factors[i],r["den"]*coef[i]*reserve)),allW[i]])
    if sum(Q(w) for w,_ in atoms)!=1:raise ValueError("mass")
    return dict(N=N,n=n,D=D,atoms=atoms)


if __name__=="__main__":
    gen=[(4,4,3),(5,5,4),(4,5,4)]
    for N,n,D in gen:
        data=search(N,n,D)
        if data:
            print("atoms",len(data['atoms']),flush=True)
            with open("knot_%d_%d.tmp"%(N,n),"w") as f:json.dump(data,f)
