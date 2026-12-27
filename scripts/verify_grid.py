"""复算 grid_probe.json 指定的有限松弛，无需重新运行单纯形法。"""
from fractions import Fraction as F
import json,sys
from pathlib import Path
from grid_probe import CASES,cells,area,centroid,edges,sub,det,scaled_ints


def need(v,msg):
    if not v: raise ValueError(msg)


def verify(item):
    name,k,n=item["case"],item["k"],item["n"]
    P=CASES[name]
    need([list(t) for t in P]==item["polygon"],"body")
    need((n,k) in [(3,6),(3,8),(4,4)],"grid")
    need(item["feasible"] is True,"only primal format")
    c=centroid(P)
    parts=list(cells(P,k))
    need([list(t) for t,_ in parts]==item["cell_ids"],"cells")
    areas=[area(Q) for _,Q in parts]
    need(sum(areas)==area(P) and min(areas)>0,"areas")
    rhs=scaled_ints(areas)
    need(rhs==item["b"],"rhs")
    den=item["den"]
    need(type(den) is int and den>0,"denominator")
    cnt=[0]*len(parts)
    for S,v in item["tuples"]:
        need(type(v) is int and v>0 and len(S)==n,"atom")
        for i in S:
            need(type(i) is int and 0<=i<len(parts),"cell index")
            cnt[i]+=v
        polys=[parts[i][1] for i in S]
        # For each inward normal use actual cell edges, and check the lower support.
        ns=set(sub(t,a) for Q in polys for a,t in edges(Q))
        for w in ns:
            need(sum(min(det(w,x) for x in Q) for Q in polys)<=n*det(w,c),"Minkowski")
    need(cnt==[den*z for z in rhs],"mass balance")
    return name,n,k


if __name__=="__main__":
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("grid_probe.json")
    obj=json.loads(path.read_text())
    keys=[verify(item) for item in obj]
    need(sorted(keys)==sorted((name,n,k) for name in CASES for n,k in ((3,6),(3,8),(4,4))),"inventory")
    print("primal relaxation certificates",len(keys),"bodies",len(CASES))
