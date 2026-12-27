"""Exact fixed cases, including the central cyclic atom and mutation checks."""
if not __debug__:
    raise RuntimeError("run without -O or -OO")
import json
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
from verify_asym import check, unique, reject_numeric, need, halves

CASES=(("asym_signed_4_4.json",(4,4,6,3,20,27),[-1,1,1,2]),
       ("asym_4_5.json",(4,5,8,4,34,48),[-1,1,1,1,3]))


def read(s):
    return json.loads(s,object_pairs_hook=unique,parse_float=reject_numeric,parse_constant=reject_numeric)


def full(o,expected,anchor):
    N,n,A,B,c,r=expected
    need(check(o)==expected,"wrong fixed parameters")
    w,U=o["atoms"][0]
    need(w=="1/100000" and U==[anchor[i:]+anchor[:i] for i in range(n)],"cyclic anchor")
    S=Q(n*(A-B),N)
    need(all(sum(t)==S and min(t)<0<max(t) for t in zip(*U)),"central column")
    need(all(sum(max(Q(x,A),-Q(x,B)) for x in row)==1 for row in U),"central row")
    need((S-A)/(n-1)<S/n<(S+B)/(n-1),"central height")
    need(min(anchor)*(n-1)<=S-A and max(anchor)*(n-1)>=S+B,"first projection")
    need({(-1,1),(1,1),(max(anchor),-1)}<={tuple(row[:2]) for row in U},"rank two")


def reject(f):
    try:
        f()
    except ValueError:
        return 1
    raise RuntimeError("mutation accepted")


def test(name,expected,anchor):
    s=Path(__file__).with_name(name).read_text(encoding="utf8")
    o=read(s)
    full(o,expected,anchor)
    nbad=0
    for f in [
        lambda a:a["atoms"][0].__setitem__(0,"0"),
        lambda a:a["atoms"][0].__setitem__(0,"-1"),
        lambda a:a["atoms"][0].__setitem__(0,"1/200000"),
        lambda a:a["atoms"][0][1][0].__setitem__(0,True),
        lambda a:a["atoms"][0][1][1].__setitem__(1,2),
        lambda a:a["atoms"].reverse(),
        lambda a:a["atoms"][0][1].reverse(),
        lambda a:a.__setitem__("N",False),
        lambda a:a.__setitem__("unknown",False)
    ]:
        a=deepcopy(o)
        f(a)
        nbad+=reject(lambda:full(a,expected,anchor))
    for bad in ['{"A":1,"A":2}','{"A":0.0}','NaN','Infinity']:
        nbad+=reject(lambda:read(bad))
    print(name,expected,"mutations rejected",nbad,flush=True)


if __name__=="__main__":
    for args in CASES:
        test(*args)
    # A piece with exact balance, pointwise weak cap, but a half is flat.
    V=[[-3,2,2,2],[-3,2,2,2],[-3,2,2,2],[-3,2,2,2]]
    try:
        halves(V,6,3,4,4)
    except ValueError as e:
        if str(e)!="flat half":
            raise
        print("flat half correctly rejected")
    else:
        raise RuntimeError("flat piece accepted")
