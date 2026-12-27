"""Exact, stand-alone recheck of positive certificates and the fixed negative control.
No imports from the generator, the LP code, or any third-party package.
"""
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from copy import deepcopy
import json,sys


def need(p,msg):
    if not p:
        raise ValueError(msg)


def reject(*_):
    raise ValueError("nonintegral JSON number")


def unique(items):
    result={}
    for k,v in items:
        need(k not in result,"duplicate object key")
        result[k]=v
    return result


def integer(t):
    return type(t) is int


def orientation(V,index):
    # Exact elimination on differences, independent of the generating routine.
    a=V[index[0]]
    M=[[Fraction(x-y) for x,y in zip(V[i],a)] for i in index[1:]]
    z=Fraction(1)
    for j,row in enumerate(M):
        i=next((i for i in range(j,len(M)) if M[i][j]),None)
        if i is None:
            return 0
        if i!=j:
            M[i],M[j]=M[j],M[i]
            z=-z
        z*=M[j][j]
        for i in range(j+1,len(M)):
            if M[i][j]:
                q=M[i][j]/M[j][j]
                M[i]=[x-q*y for x,y in zip(M[i],M[j])]
    need(z.denominator==1,"orientation not integral")
    return z.numerator


def geometry(V,C,vol):
    d=len(V[0])
    need(2<=d and all(len(v)==d and all(map(integer,v)) for v in V),"dimension")
    need(len(set(map(tuple,V)))==len(V),"duplicate vertex")
    need(len(C)==len(vol)>0,"number of volumes")
    need(len(set(tuple(sorted(J)) for J in C))==len(C),"repeated cell")
    faces=defaultdict(list)
    for J,w in zip(C,vol):
        need(len(J)==len(set(J))==d+1 and all(integer(i) and 0<=i<len(V) for i in J),"cell")
        need(integer(w) and w>0 and abs(orientation(V,J))==w,"cell volume")
        for i in J:
            faces[tuple(sorted(set(J)-{i}))].append(i)
    simple_face=False
    for F,opps in faces.items():
        need(len(opps) in (1,2),"multiplicity")
        z=orientation(V,F+(opps[0],))
        if len(opps)==2:
            need(z*orientation(V,F+(opps[1],))<0,"same side on inner face")
        else:
            vals=[z*orientation(V,F+(j,)) for j in range(len(V)) if j not in F]
            need(min(vals)>=0,"boundary not supporting")
            simple_face|=min(vals)>0
    need(simple_face,"no unique supporting simplex facet")
    return d


def below_control(E):
    need(E["n"]==2 and E["vertices"]==[[0,0],[5,0],[0,5],[3,0],[3,2]] and
         E["cells"]==[[0,3,4],[0,4,2],[3,1,4]],"fixed negative control")
    # A,B: 5-3x, C: 6x-25. The first two sum to zero at x+x'=10/3.
    # C occurs at most once, giving 9x-30<=0 in a balanced pair.
    V,C,u=E["vertices"],E["cells"],E["separator"]
    goal=[(5-3*V[i][0] if j<2 else 6*V[i][0]-25) for j,J in enumerate(C) for i in J]
    need(all(map(integer,u)) and u==goal,"separator")
    need(sum(w*sum(u[3*j:3*j+3]) for j,w in enumerate(E["volumes"]))>0,"separator objective")


def verify(E,quiet=False):
    base={"name","vertices","cells","volumes","n"}
    name=E["name"]
    isneg=(name=="control_below")
    need(type(name) is str and set(E)==base|({"separator"} if isneg else {"den","atoms"}),"schema")
    V,C,n,vol=E["vertices"],E["cells"],E["n"],E["volumes"]
    d=geometry(V,C,vol)
    need(integer(n) and n==(2 if isneg else d+1),"copy count")
    if isneg:
        below_control(E)
        if not quiet:
            print(name,"fixed below-threshold separator checked")
        return
    b=[w for w in vol for _ in range(d+1)]
    W=sum(b)
    vectors=[V[i] for J in C for i in J]
    moment=[sum(w*v[t] for w,v in zip(b,vectors)) for t in range(d)]
    den=E["den"]
    need(integer(den) and den>0,"denominator")
    total=[0]*len(b)
    for col,z in E["atoms"]:
        need(integer(z) and z>0,"atom weight")
        need(len(col)>0,"empty column")
        u=[0]*len(b)
        for i,w in col:
            need(integer(i) and 0<=i<len(u) and u[i]==0,"index")
            need(integer(w) and w>0,"entry")
            u[i]=w
            total[i]+=w*z
        s=sum(u)
        need(all(n*sum(u[j:j+d+1])%s==0 for j in range(0,len(u),d+1)),"fractional row count")
        need(all(W*sum(w*v[t] for w,v in zip(u,vectors))==s*moment[t]
                 for t in range(d)),"atom balance")
    need(total==[w*den for w in b],"cell barycentric mass")
    if not quiet:
        print(name,"d",d,"n",n,"simplices",len(C),"balanced atoms",len(E["atoms"]))


def main():
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("bary_cells.json")
    data=json.loads(path.read_text(),parse_float=reject,parse_constant=reject,object_pairs_hook=unique)
    need(isinstance(data,list) and data,"empty archive")
    need(len({E["name"] for E in data})==len(data),"duplicate instance name")
    for E in data:
        verify(E)
    if path.name=="bary_cells.json":
        names=set("control_below control_sharp skew3 needle3 flat3 fan3 skew4 thin4 split4 skew5 thin5 split5 skew6 spike7".split())
        need({E["name"] for E in data}==names,"missing instance")
    rejects=0
    for E in data:
        trials=[]
        a=deepcopy(E)
        a["volumes"][0]+=1
        trials.append(a)
        a=deepcopy(E)
        a["cells"][0][0]=a["cells"][0][1]
        trials.append(a)
        a=deepcopy(E)
        a["n"]+=1
        trials.append(a)
        if "atoms" in E:
            a=deepcopy(E)
            a["den"]+=1
            trials.append(a)
            a=deepcopy(E)
            a["atoms"][0][0][0][1]+=1
            trials.append(a)
            a=deepcopy(E)
            a["atoms"][0][1]=0
            trials.append(a)
            a=deepcopy(E)
            a["atoms"].pop()
            trials.append(a)
        else:
            a=deepcopy(E)
            a["separator"][0]+=1
            trials.append(a)
        for bad in trials:
            try:
                verify(bad,True)
            except ValueError:
                rejects+=1
            else:
                raise ArithmeticError("mutated data accepted")
    print("instances",len(data),"corruptions rejected",rejects)


if __name__=="__main__":
    main()
