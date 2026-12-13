"""Compute simultaneous directed upper bounds on all conditional shell expectations."""
import json,sys,hashlib
from pathlib import Path
from fractions import Fraction as F
import numpy as np
assert __debug__
B=1<<80
C=10**12
def contract(x,ratios):
    assert x.dtype==object
    for j,p in enumerate(ratios):
        a=x.reshape(-1,2,1<<j)
        a += (a[:,::-1,:]*int(B*p))>>80
    return x
def field():
    a=json.loads(Path('physical.json').read_text())
    owners=np.fromfile('owners.bin',dtype='<u2')
    n=1<<18
    assert owners.size==n and owners.max()<len(a['weights'])
    weights=a['weights'];V=a['vals'];scale=a['scale']
    assert len(weights)==len(V) and min(weights)>0 and max(map(abs,V))<=scale
    ratios=list(map(F,a['ratios']))
    assert all(0<p<1 for p in ratios)
    traces=a['traces']
    assert len(traces)==4 and min(traces)>0
    idx=np.arange(n)
    bits=np.array([x.bit_count() for x in range(n)])
    hits=[bits[mask&idx] for mask in a['masks']]
    # Products use 80-bit downward fixed-point factors.
    def grid(xs):
        return np.array([B*x//max(xs) for x in xs],dtype=object)
    T=grid(traces)
    W=grid(weights)[owners]
    v=np.array([x*B//scale for x in V],dtype=object)[owners]
    results={}
    for c in a['classes']:
        w=W.copy()
        for j,h in enumerate(hits):
            w=(w*T[3-h if c>>j&1 else h])>>80
        num=contract((w*v)>>80,ratios)
        den=contract(w,ratios)
        # Initial error <=19 ulps. Each of 18 contractions obeys
        # e_{j+1} <=2e_j+2^j+1. Bound by 32*2^18 ulps.
        E=32*n
        assert min(den)>E
        # If D is exact and d computed, |N/D - n/d| <= 2E/d since |N|<=D.
        up=1+((num+2*E)*C//den)
        assert max(map(abs,up))<C
        results[str(c)]=up.astype(np.int64)
        results['d'+str(c)]=(den>>42).astype(np.int64)
        print(c, max(up),int(min(den)),flush=True)
    np.savez('cluster.npz',**results)
    print('Done',a['point'],flush=True)
if __name__=='__main__':
    field()

