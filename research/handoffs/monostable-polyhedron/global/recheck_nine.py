"""Replay the pinned nine-facet certificate, replacing only failed numerical proposals."""

import ast
from hashlib import sha256
from pathlib import Path
import sys
import time

from conic import combine,np
from barycenter import exact_pd

base=Path(__file__).resolve().parents[1]/".desk"/"global"
src=(base/"nine-pinned.py").read_bytes()
assert sha256(src).hexdigest()=="fee1716e111a9ad3bd0e736b79a8d24173492065f6dacdd99cc2bd137ddff57c"
program=ast.parse(src)
entry=program.body.pop()
assert isinstance(entry,ast.If) and ast.unparse(entry.test)=="__name__ == '__main__'"
module={"__name__":"nine_external","__file__":str(base/"nine-pinned.py")}
exec(compile(program,"nine-pinned.py","exec"),module)
original=module["propose"]
counts=[0,0]
start=time.monotonic()


def recover(forms,seed,limit=24):
    counts[0]+=1
    w=original(forms,seed,limit)
    if w is not None:return w
    counts[1]+=1
    raw=-np.asarray(forms,dtype=np.int64)
    scale=np.maximum(1,np.abs(raw).max(axis=(1,2)))
    margin,weights=combine(raw/scale[:,None,None])
    weights=weights/scale
    assert margin>0
    for z in (10**7,10**11,10**14):
        w=[max(0,round(float(x/weights.max())*z)) for x in weights]
        if exact_pd(sum(a*b.astype(object) for a,b in zip(w,raw) if a)):
            if counts[1] in (1,10,100) or counts[1]%200==0:
                print("Independent exact Gram proposals",*counts,"seconds",round(time.monotonic()-start,1),flush=True)
            return w
    raise ArithmeticError("independent Gram proposal is not positive definite")


module["propose"]=recover
exec(compile(ast.Module(body=entry.body,type_ignores=[]),"nine-pinned.py","exec"),module)
print("Gram proposals and replacements",*counts,"seconds",round(time.monotonic()-start,1),flush=True)

