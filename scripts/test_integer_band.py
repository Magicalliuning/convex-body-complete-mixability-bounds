"""Tests for integer_band.py. The two separating tables are below the stated n."""
if not __debug__:
    raise RuntimeError("run without -O or -OO")
from integer_band import (need,inspect,verify,parse,minimum,unique,bad_number,
                          Q,json,product,factorial)
from copy import deepcopy


def simplex(d,n,k,l):
    return dict(points=[[0]*d]+[[int(i==j) for j in range(d)] for i in range(d)],
                den=1,n=n,k=k,l=l,cost=[[[k-1]+[0]*(d-1),-1]])


def brute(data):
    S=data["L"]
    v=None
    for word in product(S,repeat=data["n"]):
        total=tuple(map(sum,zip(*(p for _,p in word))))
        if all(a<=x<=b for a,x,b in zip(data["lo"],total,data["hi"])):
            c=sum(a for a,_ in word)
            if v is None or c<v:
                v=c
    need(v==data["minimum"],"min-plus mismatch")


def error(call):
    try:
        call()
    except ValueError:
        return
    raise RuntimeError("bad input survived")


def trial():
    # Same geometric data above and below the critical copy count.
    for d,k,l in [(2,4,12),(3,5,5)]:
        o=simplex(d,d,k,l)
        low=inspect(o,control=True)
        need(low["volume"]==Q(1,factorial(d)),"simplex volume")
        need(low["centroid"]==[Q(1,d+1)]*d,"centroid")
        need(low["expectation"]==-Q(1,k**d),"cap")
        need(low["separates"] and low["minimum"]==0 and low["b"]==-1,"missed control")
        need((0,(l,)+(0,)*(d-1)) in low["L"],"vertex-only cell")
        error(lambda:verify(o))
        brute(low)
        print("outside problem",d,d,len(low["L"]),low["lo"],low["hi"],low["minimum"],low["b"],flush=True)
        o["n"]=d+1
        sharp=inspect(o)
        need(not sharp["separates"] and sharp["minimum"]==-1,"threshold")
        print("critical",d,d+1,len(sharp["L"]),sharp["minimum"],sharp["b"],flush=True)
    # Mixed signs, non-coprime input coordinates, distinct non-nested scales.
    q=dict(points=[[-2,-1],[1,-1],[1,2],[-2,2],[0,0]],den=3,n=3,k=2,l=3,
           cost=[[[-1,0],-4],[[0,-1],3]])
    res=inspect(q)
    need(res["volume"]==1 and res["centroid"]==[-Q(1,6),Q(1,6)],"rectangle")
    need(res["expectation"]==-1+Q(1,3),"rectangle integral")
    need((0,(-2,2)) in res["L"] and (0,(1,2)) in res["L"],"zero volume labels")
    need(not res["separates"],"rectangle cannot separate")
    brute(res)
    print("signed rectangle",len(res["L"]),res["lo"],res["hi"],res["minimum"],res["b"],flush=True)
    # A nonsimplicial polytope, rationally scaled. Face recursion is needed.
    box=dict(points=[list(v) for v in product((0,1),repeat=3)],den=2,n=4,k=1,l=1,
             cost=[[[0,0,0],-7]])
    b=inspect(box)
    need(b["volume"]==Q(1,8) and b["centroid"]==[Q(1,4)]*3,"3-cube geometry")
    need(b["minimum"]==b["b"]==-28 and not b["separates"],"3-cube")
    need(minimum(2,[(1,(4,0))],(0,0),(1,1)) is None,"empty word set")
    error(lambda:verify(box))
    for field,value in [("n",2),("n",True),("k",False),("l",0),("den",-3),
                        ("points",[[0,0],[1,1],[2,2]]),("points",[[0,0],[1,0],[1,0]]),
                        ("cost",[[[0,1],1],[[0,1],0]]),("cost",[[[1,True],0]]),
                        ("cost",[[[0,1],False]]),("unknown",0)]:
        bad=deepcopy(q)
        bad[field]=value
        error(lambda:verify(bad))
    for text in ('{"n":2,"n":3}','[1.0]','NaN','Infinity'):
        error(lambda:json.loads(text,object_pairs_hook=unique,parse_float=bad_number,
                                parse_constant=bad_number))
    print("numeric and schema controls complete")


if __name__=="__main__":
    trial()
