"""Unequal heights. Exact raw moments; no solver or spline evaluation."""
if not __debug__:
    raise RuntimeError("run without -O or -OO")
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
import sys,json
from verify_heights import need, unique, reject_numeric, moments

def cost(x,A,B):
    return max(x*B,-x*A)


def halves(W,A,B,N,n):
    def phi(x):
        return sum(cost(z,A,B) for z in x)-(N-1)*cost(x[j],A,B)
    cap=(n-N+1)*A*B
    for j in range(n):
        for sign in (1,-1):
            if not any(sign*u[j]>0 for u in W):
                continue
            C=[u for u in W if sign*u[j]>=0]
            for a,b in combinations(W,2):
                if a[j]*b[j]<0:
                    C.append([Q(a[j]*y-b[j]*x,a[j]-b[j]) for x,y in zip(a,b)])
            need(all(phi(u)<=cap for u in C),"cap failed")
            need(phi([Q(sum(t),len(C)) for t in zip(*C)])<cap,"flat half")


def complete(t,r):
    h=[1]+[0]*(r-1)
    for x in t:
        for j in range(1,r):
            h[j]+=h[j-1]*x
    return h


def check(o):
    need(type(o) is dict and set(o)=={"N","n","A","B","atoms"},"schema")
    N,n,A,B=(o[k] for k in ("N","n","A","B"))
    need(all(type(x) is int and x>0 for x in (N,n,A,B)) and n>=N>=4,"parameters")
    S=Q(n*(A-B),N)
    atoms=o["atoms"]
    need(type(atoms) is list and len(atoms)>0,"atom list")
    m=len(atoms[0][1])
    need(m>=N,"Dirichlet size")
    r=(m-1)*(A+B)
    totals=[Q(0)]*r
    anchor=False
    for item in atoms:
        need(type(item) is list and len(item)==2 and type(item[0]) is str,"item")
        w=Q(item[0])
        need(w>0 and str(w)==item[0],"weight")
        W=item[1]
        need(type(W) is list and len(W)==m,"height matrix")
        for row in W:
            need(type(row) is list and len(row)==n and all(type(x) is int and -B<=x<=A for x in row)
                 and sum(row)==S,"balance")
        halves(W,A,B,N,n)
        for i,t in enumerate(zip(*W)):
            need(min(t)<max(t),"constant projection")
            for j,h in enumerate(complete(t,r)):
                totals[j]+=w*h
            if min(t)*(n-1)<=S-A and max(t)*(n-1)>=S+B:
                for j in range(n):
                    if any((u[i]-W[0][i])*(v[j]-W[0][j])!=(u[j]-W[0][j])*(v[i]-W[0][i])
                           for u,v in combinations(W[1:],2)):
                        anchor=True
    need(anchor,"no open pair covering the partner heights")
    for j,h in enumerate(totals):
        need((A+B)*h*comb(N+j-1,j)==n*comb(m+j-1,j)*(A**(j+1)-(-B)**(j+1)),
             "raw moment "+str(j))
    return N,n,A,B,len(atoms),r


if __name__=="__main__":
    for p in sys.argv[1:]:
        o=json.loads(Path(p).read_text(encoding="utf8"),object_pairs_hook=unique,
                     parse_constant=reject_numeric,parse_float=reject_numeric)
        print(p,check(o),flush=True)
