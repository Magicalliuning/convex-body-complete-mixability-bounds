"""HALF_DISK.md 的标量不等式核验器。仅使用标准库，不验证外部定理。"""
import json
from fractions import Fraction as F
from pathlib import Path
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate key")
    return obj


def atan_bounds(q):
    # atan(1/q) 的交错级数。前 8 项为下界，前 9 项为上界。
    s = sum(F((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(8))
    return s, s + F(1, 17*q**17)


def verify(o):
    keys = ("b c sum_lo sum_hi width_lo width_hi inner_lo inner_hi "
            "slope_lo slope_hi endpoint_speed loss_lip second_width").split()
    require(type(o) is dict and set(o) == set(keys) | {"schema"}, "keys")
    require(o["schema"] == "half-disk-inequalities-v1", "schema")
    for k in keys:
        v = o[k]
        require(type(v) is str and len(v) <= 64, k)
        require(all(c in "0123456789/" for c in v), k)
        require(str(F(v)) == v and F(v) > 0, k)
    b,c,L,H,w,W,a,d,m,M,D,B,e = [F(o[k]) for k in keys]
    # tan(4 atan(1/5)) = 120/119. Subtract atan(1/239) and get tan = 1.
    r = F(1, 5)
    for _ in range(2):
        require(0 < r < 1, "doubling branch")
        r = 2*r / (1-r*r)
    require(r == F(120,119) and (r-F(1,239))/(1+r*F(1,239)) == 1, "Machin")
    x,X = atan_bounds(5)
    y,Y = atan_bounds(239)
    low, high = 16*x-4*Y, 16*X-4*y
    require(F(314,100) < low < high < F(22,7), "pi bounds")
    require(1 < L < 4/high < 4/low < H < F(3,2), "sum bounds")
    require(0 < b < 1 and b < L and H < 2*b, "range")
    require(0 < w < W < 1 and w*w < 1-b*b < W*W, "tip width")
    require(0 < a < d < b, "inner interval")
    require(a < (L-1)/2-c*W and (H-b)/2+c*W < d, "partner positions")
    require(m <= a and d*d < M*M*(1-d*d), "slope bounds")
    require(2*c*M < 1 and 4*(1-d*d)>1, "tip triangle")
    require(c*b/W-F(1,2)>D, "endpoint speeds")
    require(1/(c*D) <= B < m, "loss vs fall")
    require(e*e < 1-(H-b)**2 and e+w>1, "residual triangle")
    require(L/3 > b/3 and H/3 < F(1,2), "mean conditions")
    return {"speed_lower": str(c*b/W-F(1,2)), "lost_slope_upper": str(B),
            "retained_slope_lower":str(m-B), "triangle_slack_lower":str(e+w-1)}


def selftest(obj):
    trials = [("schema","unrelated"), ("b","1"), ("c","5"),
              ("sum_hi","5/4"), ("width_lo","1/20"), ("inner_lo","1/10"),
              ("slope_hi","1/10"), ("endpoint_speed","40"),
              ("loss_lip","1/100"), ("second_width","9/10")]
    for k,v in trials:
        bad = dict(obj)
        bad[k] = v
        try:
            verify(bad)
        except ValueError:
            continue
        raise RuntimeError("accepted mutation: "+k)
    # 负对照。(0,S-1,1) 总和正确，却只剩两条不等长的正杆。
    x,X = atan_bounds(5)
    y,Y = atan_bounds(239)
    s0,s1 = 4/(16*X-4*y),4/(16*x-4*Y)
    require(0 < s0-1 < s1-1 < 1 and 1-(s0-1)**2 < 1, "negative control")
    print("rejected_mutants",len(trials),"negative_control=uncut_triangle_fails")


if __name__ == "__main__":
    src = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("half_disk_cert.json")
    data = json.loads(src.read_text(encoding="utf-8"), object_pairs_hook=unique)
    print(json.dumps(verify(data),sort_keys=True))
    selftest(data)
