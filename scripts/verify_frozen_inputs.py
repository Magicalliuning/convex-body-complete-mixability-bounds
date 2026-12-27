"""Read-only integrity preflight for the 16 exact JSON inputs in REPLAY_16.
This validates the frozen inputs and JSON syntax, not the mathematical claims.
Run before the individual verifiers, using standard Python without -O.
"""
if not __debug__:
    raise RuntimeError("use standard Python without optimization")
from hashlib import sha256
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parent
DIGESTS={
    "asym_4_5.json":"399630b03fc104d834cb70e80c4f620b6dbaa4fab8cc80a67babf17d1aaf72ee",
    "asym_signed_4_4.json":"0dea6b417b2877d97717c13376ef180e517613562c0939f486fa41e76fb66647",
    "atom_p0.json":"eca914ef42bed77082c28673c056ab69721d2f6b2b61fa6920bdcf457a8d5de6",
    "bary_cells.json":"6c3ffd37448989c1df63fbd2c09f35c5182780620a19d61ae9f74a5eb9d67ae7",
    "double_ramps.json":"f8e69ac8a59affa22c5c2b310191ff9379085eb6a41efdf28a109ac7182f52f1",
    "grid_probe.json":"698ecb2820607b3d41113ee010f6738a1b3541554505f3da6ef659702d05430e",
    "half_disk_cert.json":"e1514175629c20ec02f65b631b8d8d711767d64edb01ce63932e7d83b74707b0",
    "height4_4.json":"21cb7bce80c835d7a2ba838c361955518b2f5964c94e9f4d99023e0f791d5152",
    "height4_5.json":"35db53800b44218e0ccfda5468918270575d8449d0d6dd99d060f02765889c7a",
    "height5_5.json":"701ccd31017825ddbdbee188cd1626a2b3ff6cfc9eb01c69316ea5670d0e69b2",
    "join_ramps.json":"4eaee526f88df095ed4adbdc979279d1135b4818d075bc33b363a069e00c41e5",
    "tri_big0_n3.json":"ff2c29b1e81ea630b56e6bc75237b06a2eb580ed5c33e743f2b3d9b00bb94ae9",
    "tri_big0_n4.json":"f0ce772e43234a3731a255da2cab22ef093c874a112c3d9faf96d18aad1886d6",
    "tri_big0_n5.json":"715dd6bdc65f30f92db470344edecc5506c20eac0e498f371e38312be3d9ac16",
    "tri_scaled_n4.json":"c04cdf9b6bc1442f5b859c1c5af1765a9348c62c53fc12d9add154bcdbed53bd",
    "tri_scaled_n5.json":"cd31228c67b534d5ba2a5391341de3e0b0eb3085bf1ca243c2d3d63d1a057e9e",
}

def unique(pairs):
    result=dict(pairs)
    if len(pairs)!=len(result):
        raise ValueError("duplicate key")
    return result
def reject(value):
    raise ValueError("nonintegral number or nonfinite value")
def decode(data):
    return json.loads(data.decode("utf8"),object_pairs_hook=unique,
                      parse_float=reject,parse_constant=reject)

def check_leaves(x):
    if type(x) is list:
        for item in x: check_leaves(item)
    elif type(x) is dict:
        for item in x.values(): check_leaves(item)
    elif type(x) not in (int,str):
        raise ValueError("leaves must be integers or strings")


def validate(name, data):
    x=decode(data)
    if name=="grid_probe.json":
        if type(x) is not list or len(x)!=24:
            raise ValueError("grid body count")
        for entry in x:
            if type(entry) is not dict or entry.pop("feasible",None) is not True:
                raise ValueError("expected a true Boolean feasibility flag")
    check_leaves(x)
    if sha256(data).hexdigest()!=DIGESTS[name]:
        raise ValueError("changed file: "+name)


def mutation_test():
    examples=(b'{"a":1,"a":2}',b'{"x":{"a":0,"\\u0061":8}}',b'[true]',
              b'null',b'false',b'NaN',b'Infinity',b'-Infinity',b'1.0',b'1e2',
              b'\xff',b'{"a":0}{"b":1}')
    for example in examples:
        try: check_leaves(decode(example))
        except ValueError: continue
        raise RuntimeError("malformed example accepted")
    for name in DIGESTS:
        b=(ROOT/name).read_bytes()
        try: validate(name,b+b" ")
        except ValueError as e:
            if str(e)!="changed file: "+name: raise
        else: raise RuntimeError("changed bytes accepted")
    return len(examples)+len(DIGESTS)


if __name__=="__main__":
    if len(DIGESTS)!=16: raise RuntimeError("manifest size")
    for name in DIGESTS: validate(name,(ROOT/name).read_bytes())
    print("frozen data",len(DIGESTS),"negative controls",mutation_test())
