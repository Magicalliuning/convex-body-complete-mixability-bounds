"""Independent of the candidate generator. Run from the package directory."""
if not __debug__:
    raise RuntimeError("run without -O or -OO")
from verify_triangle_rigidity import HERE, P0, check, controls
from verify_atoms import uniq, controls as coupling_controls, need
import json

SCALED=tuple((x,3*y) for x,y in P0)
if __name__=="__main__":
    controls()
    for n in (4,5):
        filename="tri_scaled_n%d.json" % n
        data=json.loads((HERE/filename).read_text(encoding="utf8"),object_pairs_hook=uniq)
        coupling_controls(data)
        out=check(data,SCALED,n)
        need(out==(72,72,65 if n==4 else 69,72,0,"0"),"summary mismatch")
        need(len(data["atoms"])==70,"unexpected number of atoms")
        print(filename,len(data["atoms"]),out,flush=True)
