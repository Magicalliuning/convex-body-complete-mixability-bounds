"""Deterministic search for additional pentagon certificates."""
import sys,json
from pathlib import Path
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/"generators"))
from trilp import search_fixed
from verify_atoms import verify
from verify_triangle_rigidity import check, P0
P=tuple((x,3*y) for x,y in P0)
def search(n):
    output=Path("tri_scaled_n%d.json"%n)
    if output.exists(): raise FileExistsError(output)
    for k in range(10):
        seed=123+20*k
        print("seed",seed,flush=True)
        o=search_fixed(list(P),n,20 if n==4 else 4,seed=seed,verbose=True)
        if not o:continue
        t=json.dumps(o,separators=(",",":"))
        data=json.loads(t)
        print(verify(data),flush=True)
        try:
            print(check(data,P,n),flush=True)
        except ValueError as exc:
            print("valid coupling without rigidity check",str(exc),flush=True)
            continue
        with output.open("x",encoding="utf8") as f:
            f.write(t+"\n")
        return
    raise RuntimeError("search exhausted")
if __name__=="__main__":
    if sys.argv[1:] not in (["4"],["5"]): raise ValueError("choose 4 or 5")
    search(int(sys.argv[1]))
