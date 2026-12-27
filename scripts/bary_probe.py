"""Integer cell-moment probe, one process. See BARYCENTRIC_TEST.md.
Inputs are convex hulls of listed vertices. A visible-facet triangulation adds
each point in order. Supports may be stopped early ONLY after proving feasibility.
"""
from itertools import combinations, product
from math import gcd
import json
from pathlib import Path
from exact_phase1 import solve, check


def require(cond):
    if not cond:
        raise ArithmeticError("inconsistent exact data")


def det(M):
    if len(M)==1:
        return M[0][0]
    if len(M)==2:
        return M[0][0]*M[1][1]-M[1][0]*M[0][1]
    return sum((-1)**i*a*det([r[:i]+r[i+1:] for r in M[1:]])
               for i,a in enumerate(M[0]) if a)


def orient(V,I):
    return det([list(V[i])+[1] for i in I])


def pull(V):
    d=len(V[0])
    cells=[tuple(range(d+1))]
    require(orient(V,cells[0])!=0)
    for k in range(d+1,len(V)):
        faces={}
        for C in cells:
            for i in C:
                F=tuple(j for j in C if j!=i)
                if F in faces:
                    faces[F]=None
                else:
                    faces[F]=i
        for F,i in faces.items():
            if i is not None and orient(V,F+(k,))*orient(V,F+(i,))<0:
                cells.append(F+(k,))
    return cells


def rhs(V,cells):
    d=len(V[0])
    b=[abs(orient(V,C)) for C in cells for _ in C]
    vs=[V[i] for C in cells for i in C]
    require(min(b)>0)
    G=sum(b)
    N=[sum(w*v[t] for w,v in zip(b,vs)) for t in range(d)]
    g=gcd(G,*N)
    return b,vs,G//g,[z//g for z in N]


def comps(n,r):
    if r==1:
        if n>=1:
            yield (n,)
    else:
        for i in range(1,n-r+2):
            for rest in comps(n-i,r-1):
                yield (i,)+rest


def bases(R,d):
    # r live labels, each has >=1 basic column, r+d basics in all.
    r=len(R)
    for sizes in comps(r+d,r):
        if max(sizes)>d+1:
            continue
        groups=[list(combinations(range(j*(d+1),(j+1)*(d+1)),s))
                for j,s in zip(R,sizes)]
        yield from product(*groups)


def numerator_solutions(M,d,m):
    # Fraction-free elimination, the last m columns are right hand sides.
    prev=1
    for j in range(d):
        if not M[j][j]:
            for k in range(j+1,d):
                if M[k][j]:
                    M[j],M[k]=M[k],M[j]
                    break
            else:
                return
        v=M[j][j]
        for t in range(j+1,d):
            z=M[t][j]
            for k in range(j+1,d+m):
                M[t][k]=(v*M[t][k]-z*M[j][k])//prev
        prev=v
    D=abs(M[-1][d-1])
    for h in range(m):
        x=[0]*d
        for j in range(d-1,-1,-1):
            x[j]=(D*M[j][d+h]-sum(M[j][t]*x[t] for t in range(j+1,d)))//M[j][j]
            if x[j]<0:
                break
        else:
            yield h,D,x


def gen_columns(r,n,vs,G,N):
    d=len(N)
    m=len(vs)//(d+1)
    ks=list(comps(n,r))
    for R in combinations(range(m),r):
        for J in bases(R,d):
            piv=[S[0] for S in J]
            extra=[(p,j) for p,S in enumerate(J) for j in S[1:]]
            M=[[vs[j][t]-vs[piv[p]][t] for p,j in extra] +
               [n*N[t]-G*sum(vs[j][t]*u for j,u in zip(piv,k)) for k in ks]
               for t in range(d)]
            for h,D,x in numerator_solutions(M,d,len(ks)):
                left=[G*D*u for u in ks[h]]
                for (p,_),value in zip(extra,x):
                    left[p]-=value
                if min(left)<0:
                    continue
                z=gcd(*left,*x)
                col=[(j,v//z) for j,v in zip(piv,left) if v]
                col.extend((j,v//z) for (_,j),v in zip(extra,x) if v)
                yield tuple(sorted(col))


def validate_column(col,n,vs,G,N):
    d=len(N)
    S=sum(w for _,w in col)
    require(S>0 and all(w>0 for _,w in col))
    counts={}
    for i,w in col:
        j=i//(d+1)
        counts[j]=counts.get(j,0)+w
    require(all(n*w%S==0 for w in counts.values()))
    require(all(G*sum(w*vs[i][t] for i,w in col)==N[t]*S for t in range(d)))


def instance(name,n,V,cells=None):
    if cells is None:
        cells=pull(V)
    b,vs,G,N=rhs(V,cells)
    print(name,"d",len(N),"n",n,"cells",len(cells),"centroid",N,G,flush=True)
    cols={}
    for r in range(1,min(len(cells),n)+1):
        for col in gen_columns(r,n,vs,G,N):
            if col not in cols:
                validate_column(col,n,vs,G,N)
                cols[col]=True
        A=list(cols)
        res=solve(A,b)
        check(A,b,res)
        print(" through r",r,"columns",len(A),"feasible",res["feasible"],
              "pivots",res["steps"],flush=True)
        if res["feasible"]:
            break
    out=dict(name=name,n=n,vertices=V,cells=cells,volumes=b[::len(N)+1])
    if res["feasible"]:
        out.update(den=res["den"],atoms=[[A[i],v] for i,v in res["sol"].items()])
    else:
        out["separator"]=res["dual"]
    return out


def standard(d,h):
    return [tuple([0]*d)]+[tuple(h*int(i==j) for j in range(d)) for i in range(d)]


def examples():
    C=standard(2,5)+[(3,0),(3,2)]
    yield "control_below",2,C,[(0,3,4),(0,4,2),(3,1,4)]
    yield "control_sharp",3,C,[(0,3,4),(0,4,2),(3,1,4)]
    for name,d,h,extra in [
        ("skew3",3,30,[(8,11,22),(-11,3,7),(3,-15,7)]),
        ("needle3",3,400,[(398,2,7),(-3,3,89),(174,230,-9)]),
        ("flat3",3,53,[(15,34,9),(6,-11,14),(-5,33,3),(2,3,-11)]),
        ("fan3",3,11,[(8,4,7),(-6,7,3),(4,-2,5),(5,5,-2)]),
        ("skew4",4,73,[(1,13,9,60),(-12,5,8,17)]),
        ("thin4",4,101,[(3,90,1,8),(1,-3,9,49),(-6,21,5,10)]),
        ("split4",4,17,[(-4,-7,12,5)]),
        ("skew5",5,89,[(1,32,14,9,44),(-8,7,3,18,2)]),
        ("thin5",5,151,[(146,4,1,2,1),(3,17,-8,1,16)]),
        ("split5",5,37,[(-7,9,11,-3,7)]),
        ("skew6",6,271,[(5,19,207,30,9,10)]),
        ("spike7",7,277,[(1,1,3,2,269,1,7)])]:
        V=standard(d,h)+extra
        cells=pull(V)
        if len(cells)>9:
            raise ValueError("refine instance plan")
        yield name,d+1,V,cells


if __name__=="__main__":
    data=[]
    for args in examples():
        result=instance(*args)
        if ("separator" in result)!=(args[0]=="control_below"):
            raise ArithmeticError("unexpected certificate; inspect")
        data.append(result)
    Path("bary_cells.json").write_text(json.dumps(data,separators=(",",":"))+"\n")
