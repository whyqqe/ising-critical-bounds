"""Regenerate Qiu's 120-row combination at a new coupling. Requires Qiu source."""
import sys,json,hashlib
from pathlib import Path
from fractions import Fraction as F
from itertools import product
root=Path(__file__).resolve().parent/'qdata'/'upper'
sys.path.insert(0,str(root))
import STAGE28_ORDERED_ENDPOINT_precise as q
point=F(sys.argv[1])
print('Building at',point,flush=True)
assert __debug__
assert hashlib.sha256(q.SOURCE.read_text().encode()).hexdigest()=='b8c8cec1644bf8bd29978d514643a7044377eb12fcd0e157d950cd2980bd2cb6'
source=json.loads(q.SOURCE.read_text())
q.base.POINT=point
model,pool,layout=q.base.make_model()
q.base.validate_rows(source['rows'],pool)
print('Residual',flush=True)
vals,scale,err,mass=q.build_residual(model,source)
classes,counts,ratios,traces,words,popcount=layout
assert err>0 and mass>0 and scale>0
assert len(classes)==14 and len(words)==2**18 and len(ratios)==18
assert min(model.weights)>0 and min(traces)>0
sites=list(q.G.BOUNDARY)
masks=[]
for corner,old in zip(product((-1,1),repeat=3),counts):
    mask=sum(1<<i for i,x in enumerate(sites) if sum(abs(a-b) for a,b in zip(x,corner))==1)
    assert mask.bit_count()==3 and (popcount[words&mask]==old).all()
    masks.append(mask)
print('error and mass',float(err),float(mass),'classes',classes,'ratios',list(map(float,ratios)),flush=True)
print('trace',list(map(float,traces)) if int(max(traces)).bit_length()<900 else 'large',flush=True)
print('weight range',float(F(int(max(model.weights)),int(min(model.weights)))), 'residual range', min(vals)/scale,max(vals)/scale,flush=True)
obj=dict(point=str(point),sites=sites,classes=list(map(int,classes)),masks=masks,ratios=list(map(str,ratios)),traces=list(map(int,traces)),weights=list(map(int,model.weights)),vals=list(map(int,vals)),scale=int(scale),err=str(err),mass=str(mass))
Path('physical.json').write_text(json.dumps(obj,sort_keys=True))
Path('owners.bin').write_bytes(model.owners.astype('<u2').tobytes())

