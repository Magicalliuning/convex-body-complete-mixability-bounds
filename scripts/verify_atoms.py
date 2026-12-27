"""Exact, stand-alone verifier for triangle coupling certificates, Python 3.9+."""
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
from copy import deepcopy
from math import gcd
import sys,json


def need(b,msg):
    if not b: raise ValueError(msg)


def uniq(pairs):
    d=dict(pairs)
    need(len(d)==len(pairs),"duplicate key")
    return d


def point(p):
    need(type(p) is list and len(p)==2 and all(type(x) is int for x in p),"integer point")
    return tuple(p)


def edges(P):
    return zip(P,P[1:]+P[:1])


def det(p,q):
    return p[0]*q[1]-p[1]*q[0]


def diff(a,b):
    return a[0]-b[0],a[1]-b[1]


def area2(P):
    return sum(det(a,b) for a,b in edges(P))


def add_boundary(flow,P,mult):
    # 用格点定向原始短边表示每条有向边。
    for p,q in edges(P):
        u,v=diff(q,p)
        d=gcd(u,v)
        need(d>0,"zero edge")
        h,k=u//d,v//d
        a=p
        for _ in range(d):
            b=a[0]+h,a[1]+k
            if a<b: flow[a,b]+=mult
            else: flow[b,a]-=mult
            a=b


def verify(obj):
    need(type(obj) is dict and set(obj)=={"polygon","n","atoms"},"schema")
    n=obj["n"]
    need(type(n) is int and n>=3,"copy count")
    P=[point(p) for p in obj["polygon"]]
    D=area2(P)
    need(len(set(P))==len(P)>=3 and D>0,"vertices/area")
    need(all(det(diff(b,a),diff(p,a))>0 for a,b in edges(P) for p in P if p not in (a,b)),
         "strict ccw hull")
    S=[Q(n*sum(det(a,b)*(a[j]+b[j]) for a,b in edges(P)),3*D) for j in range(2)]
    flow=defaultdict(Q)
    add_boundary(flow,P,Q(-1,D))
    mass=Q(0)
    sizes=set()
    for atom in obj["atoms"]:
        need(set(atom)=={"w","rows"} and type(atom["w"]) is str,"atom")
        w=Q(atom["w"])
        need(w>0 and str(w)==atom["w"],"positive rational")
        mass+=w
        rows=[[point(p) for p in row] for row in atom["rows"]]
        need(len(rows)==3 and all(len(row)==n for row in rows),"array shape")
        for row in rows:
            need([sum(coords) for coords in zip(*row)]==S,"row sum")
            for p in row:
                need(all(det(diff(b,a),diff(p,a))>=0 for a,b in edges(P)),"containment")
        for T in zip(*rows):
            a=area2(T)
            need(a!=0,"flat triangle")
            sizes.add(abs(a))
            add_boundary(flow,T if a>0 else T[::-1],w/(n*abs(a)))
    need(mass==1,"normalization")
    need(all(t==0 for t in flow.values()),"nonzero boundary")
    return len(P),n,str(tuple(map(str,S))),len(obj["atoms"]),sorted(sizes)


def controls(o):
    bad=[]
    for _ in range(7): bad.append(deepcopy(o))
    bad[0]["n"]+=1
    bad[1]["polygon"][0][0]+=1
    bad[2]["atoms"][0]["w"]="-1"
    bad[3]["atoms"].pop()
    bad[4]["atoms"][0]["rows"][1][0][0]+=1
    bad[5]["atoms"][0]["rows"][0]=bad[5]["atoms"][0]["rows"][1]
    # 保持总质量和各行和，移一小部分权重到另一个不同密度的原子。
    A=bad[6]["atoms"]
    need(len(A)>=2,"test requires two atoms")
    delta=Q(A[0]["w"])/2
    A[0]["w"]=str(delta)
    A[1]["w"]=str(Q(A[1]["w"])+delta)
    for i,case in enumerate(bad):
        try: verify(case)
        except ValueError as e:
            if i==6: need(str(e)=="nonzero boundary","boundary control")
            continue
        raise RuntimeError("mutation survived: "+str(i))
    print("rejected_mutants",len(bad))


if __name__=="__main__":
    for path in sys.argv[1:] or ["atom_p0.json"]:
        data=json.loads(Path(path).read_text(encoding="utf8"),object_pairs_hook=uniq)
        print(path,verify(data))
        controls(data)
