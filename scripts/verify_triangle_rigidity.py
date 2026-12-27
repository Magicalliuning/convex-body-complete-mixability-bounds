"""Rigidity witnesses for the four local certificates. Only integer and Fraction arithmetic."""
if not __debug__:
    raise RuntimeError("run without -O or -OO")
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
from verify_atoms import verify, need, uniq, area2, edges, diff

HERE = Path(__file__).resolve().parent
P0 = ((0,6),(2,3),(4,3),(6,5),(4,6))
P1 = ((0,3),(1,1),(7,3),(7,5),(0,7))
FILES = [("atom_p0.json",P0,3)] + [("tri_big0_n%d.json" % n,P1,n) for n in (3,4,5)]


def symmetric_constraint(T,U):
    # A_T adj(A_U) with edge vectors in columns, in the original vertex order.
    a,c = diff(T[1],T[0])
    b,d = diff(T[2],T[0])
    e,g = diff(U[1],U[0])
    f,h = diff(U[2],U[0])
    return (b*e-a*f, d*e-c*f-a*h+b*g, d*g-c*h)


def independent(rows):
    for (a,b,c),(d,e,f) in combinations(sorted(set(rows)),2):
        i,j,k = b*f-c*e,c*d-a*f,a*e-b*d
        if i or j or k:
            return any(i*x+j*y+k*z for x,y,z in rows)
    return False


def visit(root,graph):
    done = {root}
    todo = [root]
    while todo:
        cur = todo.pop()
        for t in graph[cur]:
            if t not in done:
                done.add(t)
                todo.append(t)
    return done


def normals(poly):
    for a,b in edges(poly):
        x,y = diff(b,a)
        yield y,-x
        yield -y,x


def support(poly,v):
    a,b = v
    return max(a*x+b*y for x,y in poly)


def inside_sum(s,polys):
    return all(v[0]*s[0]+v[1]*s[1] < sum(support(P,v) for P in polys)
               for P in polys for v in normals(P))


def overlapping_component(root,group):
    todo = [root]
    rest = set(group) - {root}
    while todo:
        T = todo.pop()
        found = [U for U in sorted(rest) if
                 inside_sum((0,0), (T,tuple((-x,-y) for x,y in U)))]
        todo.extend(found)
        rest.difference_update(found)
    return group-rest


def swap_component(root,group,atoms,s):
    fwd,back = defaultdict(set),defaultdict(set)
    for row in atoms:
        if not set(row) <= group:
            continue
        for i,T in enumerate(row):
            for U in group-fwd[T]:
                if U != T and inside_sum(s,row[:i]+[U]+row[i+1:]):
                    fwd[T].add(U)
                    back[U].add(T)
    return visit(root,fwd) & visit(root,back)


def touches_partner(P,T,n,s):
    # True means that the open polygon P+(n-1)T contains n times the centroid.
    return inside_sum(s,[P]+[T]*(n-1))


def check(data,P,n):
    verify(data)
    need(tuple(map(tuple,data["polygon"]))==P and data["n"]==n, "wrong polygon or n")
    s = tuple(map(sum,zip(*data["atoms"][0]["rows"][0])))
    # Strict interior inclusion of the full reflected partner polygon.
    for v in normals(P):
        need(v[0]*s[0]+v[1]*s[1]+support(P,(-v[0],-v[1])) < (n-1)*support(P,v),
             "partner on boundary")
    coeff,adj = defaultdict(list),defaultdict(set)
    atoms = []
    for item in data["atoms"]:
        ordered = [tuple(map(tuple,T)) for T in zip(*item["rows"])]
        keys = [tuple(sorted(T)) for T in ordered]
        atoms.append(keys)
        for i,T in enumerate(ordered):
            adj[keys[i]].update(keys)
            coeff[keys[i]].extend(symmetric_constraint(T,U) for U in ordered)
    unseen = set(adj)
    groups = []
    while unseen:
        group = visit(min(unseen),adj)
        unseen -= group
        groups.append(group)
    group = max(groups,key=len)
    seeds = sorted(t for t in group if independent(coeff[t]))
    need(bool(seeds),"no Hessian seed")
    if n==3:
        # A common intercept follows already from open overlap.
        core = max((overlapping_component(t,group) for t in [seeds[0],min(group)]),key=len)
    else:
        core = swap_component(seeds[0],group,atoms,s)
    need(any(set(row)<=core for row in atoms),"no core atom")
    rest = {T for T in set(adj)-core if touches_partner(P,T,n,s)}
    # The sum is an upper bound on relative density from all residual columns.
    b = sum((Q(item["w"])*Q(area2(P),n*abs(area2(T)))
             for item,row in zip(data["atoms"],atoms) for T in row if T in rest),Q(0))
    need(b<1,"insufficient cover of partner polygon")
    return (len(adj),len(group),len(seeds),len(core),len(rest),str(b))


def controls():
    A = ((0,0),(1,0),(0,1))
    need(not independent([(1,0,1),(0,1,2),(1,1,3)]),"rank deficient accepted")
    need(independent([(1,0,1),(0,1,2),(1,1,4)]),"rank three rejected")
    need(symmetric_constraint(A,A)==(0,0,0),"identity")
    B = ((0,0),(3,5),(7,11))
    need(symmetric_constraint(A,B)==(-7,-8,5),"off-diagonal")
    need(inside_sum((1,1),[A]*3),"interior")
    for p in ((0,1),(1,2),(3,0),(1,3),(-1,2)):
        need(not inside_sum(p,[A]*3),"boundary or exterior accepted")
    need(not inside_sum((0,0),[A,((0,0),(-1,0),(-1,1))]),"touching only")
    need(visit(0,defaultdict(set,{0:{1},2:{1}}))=={0,1},"directed reachability")


if __name__=="__main__":
    controls()
    for filename,P,n in FILES:
        obj=json.loads((HERE/filename).read_text(encoding="utf8"),object_pairs_hook=uniq)
        print(filename,check(obj,P,n),flush=True)
