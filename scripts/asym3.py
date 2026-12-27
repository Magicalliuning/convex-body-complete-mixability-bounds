"""Finite height-matrix search, two unequal endpoints."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement,product,permutations,combinations
from math import gcd,lcm
from pathlib import Path
import json,random,sys
from exact_phase1 import solve,check


def pieces(N,n,A,B):
    L=lcm(*range(1,A+B+1))
    X=tuple(i for i in range(1-n*B,n*A) if i%n)
    @lru_cache(None)
    def spline(t):
        a,b=t[0],t[-1]
        if b==a:return (0,)*len(X)
        r=L//(b-a)
        if len(t)==2:return tuple(r if n*a<s<n*b else 0 for s in X)
        return tuple(r*((x-n*a)*u+(n*b-x)*v) for x,u,v in zip(X,spline(t[:-1]),spline(t[1:])))
    def col(W):
        if any(min(t)==max(t) for t in zip(*W)):return None
        return tuple((n-1)*x for x in map(sum,zip(*(spline(tuple(sorted(t))) for t in zip(*W)))))
    scale=n**(n-2)*L**(n-1)
    goal=tuple(n*(N-1)*((n*A-s) if s>0 else (n*B+s))**(N-2)*scale//
               ((A+B)*(n*(A if s>0 else B))**(N-2)) for s in X)
    return col,goal


def search(N,n,A,B,anchor,limit=5000,seed=123,reserve=10**5):
    if n*(A-B)%N:raise ValueError("grid")
    S=n*(A-B)//N
    col,goal=pieces(N,n,A,B)
    cap=(n-N+1)*A*B
    def cost(x):return x*B if x>=0 else -x*A
    def valid(r):return sum(map(cost,r))-(N-1)*min(map(cost,r))<=cap
    def pair(a,b):
        for s,t in zip(a,b):
            if s*t>=0:continue
            if s<t:a1,b1=b,a;s,t=t,s
            else:a1,b1=a,b
            if sum(cost(s*y-t*x) for x,y in zip(a1,b1))>cap*(s-t):return False
        return True
    roots=[]
    for t in combinations_with_replacement(range(-B,A+1),n):
        if sum(t)==S and valid(t):roots.append(t)
    print("case",N,n,A,B,"roots",len(roots),roots[:24],flush=True)
    if not roots:return
    anchor0=[tuple(anchor[i:]+anchor[:i]) for i in range(n)]
    if (sum(anchor)!=S or not valid(anchor) or not all(pair(anchor,r) for r in anchor0)):
        raise ValueError("anchor")
    fixed=col(anchor0)
    base=tuple(b*reserve-a for a,b in zip(fixed,goal))
    if min(base)<0:raise ValueError("reserve")
    R=random.Random(seed)
    pool={}
    seeds=[r for r in roots if A in r or -B in r]
    inner=[r for r in roots if sum(map(cost,r))<cap]
    if not seeds:return
    choices={w:sorted(set(q for r in roots for q in permutations(r) if pair(w,q))) for w in roots}
    def valid_matrix(W):
        if any(t.count(A)>n-N+1 or t.count(-B)>n-N+1 or max(t)==min(t) for t in zip(*W)):return False
        if all(sum(map(cost,w))<cap for w in W):return True
        for j in range(n):
            for sg in (-1,1):
                if not any(sg*w[j]>0 for w in W):continue
                C=[w for w in W if sg*w[j]>=0]
                if any(sum(map(cost,w))-(N-1)*cost(w[j])<cap for w in C):continue
                for w,u in combinations(W,2):
                    if w[j]*u[j]<0:
                        den=abs(w[j]-u[j])
                        C.append(tuple(Q(abs(w[j])*y+abs(u[j])*x,den) for x,y in zip(w,u)))
                x=tuple(map(sum,zip(*C)))
                if sum(map(cost,x))-(N-1)*cost(x[j])>=cap*len(C):return False
        return True
    def add(W):
        v=col(W)
        if v is not None and v not in pool and valid_matrix(W):pool[v]=W
    if not valid_matrix(anchor0):raise ValueError("flat anchor")
    for w in roots:
        for q in choices[w]:
            if all(x!=y for x,y in zip(w,q)):
                for k in range(1,n):
                    add([w]*k+[q]*(n-k))
    for j in range(limit):
        W=[R.choice(seeds)] if j%2==0 else [R.choice(roots)]
        P=choices[W[0]]
        for it in range(30):
            if len(W)==n:break
            if it%6==5 and len(W)>1:w=R.choice(W)
            else:w=R.choice(P)
            if all(pair(w,u) for u in W[1:]):W.append(w)
        if len(W)==n:add(W)
    print("columns",len(pool),flush=True)
    if not pool:return
    div=[gcd(t,*vs) for t,vs in zip(base,zip(*pool))]
    a=[[x//max(y,1) for x,y in zip(v,div)] for v in pool]
    rhs=[x//max(y,1) for x,y in zip(base,div)]
    coef=[gcd(*v) for v in a]
    cols=[[(i,v//q) for i,v in enumerate(c) if v] for c,q in zip(a,coef)]
    big=max(max(v for i,v in c) for c in cols)
    factors=[max(1,big//max(v for i,v in c)) for c in cols]
    cols=[[(i,v*w) for i,v in c] for c,w in zip(cols,factors)]
    r=solve(cols,rhs,limit=2000)
    check(cols,rhs,r)
    print("found",r["feasible"],r["steps"],flush=True)
    if not r["feasible"]:return
    allW=list(pool.values())
    atoms=[[str(Q(1,reserve)),anchor0]]
    for i,v in r["sol"].items():
        atoms.append([str(Q(v*factors[i],r["den"]*coef[i]*reserve)),allW[i]])
    if sum(Q(w) for w,_ in atoms)!=1:raise ValueError("mass")
    return dict(N=N,n=n,A=A,B=B,atoms=atoms)


if __name__=="__main__":
    cases=[(4,4,6,3,[-1,1,1,2])]
    for args in cases:
        o=search(*args,limit=8700)
        if o:
            print("atoms",len(o["atoms"]),flush=True)
            with open("asym_signed_%d_%d.json"%(args[0],args[1]),"x") as f:json.dump(o,f)
