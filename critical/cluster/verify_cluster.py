import numpy as np, json,itertools,sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from itertools import product
import verify_upper as ver
C=10**12
assert __debug__
def matrix(s):
    h=(s*s+s**4)/(1+s**6)
    p=s
    for _ in range(3):
        p=(s+s**4*p)/(1+s**5*p)
    r=p*h*h
    # indices i,j,k, t,q are the two link preferences.
    # the sign 1 is favored by a label or favorable external spins.
    def c(s,k,a,n):
        return (s**(n-k if a else k)-s**n*s**(k if a else n-k))/(1-s**(2*n))
    def axis(a,x,t):
        # column after division by a common power sqrt(eta)
        def entry(b):
            return p**(x!=b)*h**((3*(x!=b)+(t!=b))//2) if x==t else p**(x!=b)*h**(((3*(x!=b)+(t!=b))-1)//2)
        # use p^delta h^{(3delta + single)/2}. sqrt eta factors cancel globally!
        return entry(a)-r*entry(1-a)
    out=[]
    for x,y,u,v,w in product(range(2),repeat=5):
        row=[]
        for bits in range(8):
            a,b,d=bits&1,(bits>>1)&1,bits>>2
            z=0
            for g,t,q in product(range(2),repeat=3):
                if t==q and b!=t:continue
                k=(x!=t)+(y!=q)+(t!=q)
                val=s**(4*(w!=g))*c(s,3*u+g,t,4)*c(s,3*v+g,q,4)
                val*=axis(a,x,t)*axis(d,y,q)*h**(k//2)
                if t!=q:val/=1+h
                # k parity constant for a whole row
                z+=val
            row.append(z)
        assert min(row)>=0
        out.append(row)
    return out

def geometry(sites):
    from collections import defaultdict
    adj=defaultdict(list)
    for i,j in ver.edges(sites):adj[j].append(i)
    blocks=[]
    for j in sorted(adj):
        i,k=adj[j]
        shifts=np.array([(u%2<<i)+((u>>1)%2<<j)+(u>>2<<k) for u in range(8)])
        idx=np.arange(2**18)
        blocks.append(idx[(idx&shifts[-1])==0,None]+shifts)
    return blocks


def prove(v,den,M,B,t):
    # Unnormalized label mass y_f=p_f/D_f. Each entry of cost bounds
    # (u_f-t) times D_f*2^38 from above. All arithmetic is integer.
    x=(v.astype(object)-t)*(den.astype(object)+np.where(v>t,2,-1).astype(object))
    lower,upper=M
    for i in range(4):
        peaks=np.flatnonzero(x>0)
        if not len(peaks):return True
        for k in range(12):
            pat=B[(k*(1-2*(i%2))+i)%12]
            blocks=np.unique(peaks&~pat[-1])[:,None]+pat
            ix=blocks[(x[blocks]>0).any(axis=1)]
            if not len(ix):continue
            val=x[ix]
            pos=np.maximum(0,val)
            neg=pos-val
            A=pos@upper.T
            L=neg@lower.T
            for b,(ar,br) in enumerate(zip(A,L)):
                p,q=0,1
                for a,d in zip(ar,br):
                    if a*q>d*p:
                        p,q=a,d
                        if d==0: break
                if not q:continue
                assert p>0
                if p<=q:
                    val[b]=-neg[b]+(neg[b]*p+q-1)//q
                else:
                    val[b]=pos[b]-(pos[b]*q)//p
            x[ix]=val
    return max(x)<=0

def exact(M):
    assert len(M)==32
    assert all(min(row)>=0 and sum(row)>0 for row in M)
    return (np.array([[v*C//1 for v in row] for row in M],dtype=object),
            np.array([[-((-v*C)//1) for v in row] for row in M],dtype=object))

def inputs():
    a=json.loads(Path('physical.json').read_text())
    r=F(a['point'])
    M=exact(matrix(1/r))
    B=[x[0] for x in geometry(a['sites'])]
    return a,r,M,B

def main():
    import hashlib
    for f,h in [('physical.json','eddb11866582f2a1db9a1225b99ed72eaf0e6b60f0c6c5ac5b9bcadeb5733edc'),
                ('owners.bin','f18d73822bf2857df9f760a5429c8b2937abf1394c8f80504041308709ffcce5')]:
        assert hashlib.sha256(Path(f).read_bytes()).hexdigest()==h
    a,r,M,B=inputs()
    assert r==F(2321,1467) and F(a['mass'])>0
    if sys.argv[1:]!=['--cached']:
        import cluster_fields
        cluster_fields.field()
    else:
        print("Using cached field caps without regeneration.")
    caps={0:17739915,1:-35843144,3:-9099041,6:-20903339,7:-2451234,15:-4391626,
          22:-18124335,23:-16660671,24:-16950732,25:-2351914,27:-1180760,30:-17462366,
          60:-2581075,105:-34957706}
    sizes,pairs=ver.cube()
    assert set(sizes)==set(caps)==set(a['classes'])
    assert len(B)==12 and len(pairs)==40
    with np.load('cluster.npz',allow_pickle=False) as z:
        for c,t in caps.items():
            v=z[str(c)];den=z['d'+str(c)]
            assert len(v)==len(den)==2**18 and min(den)>1
            assert prove(v,den,M,B,t)
            print('Verified class',c,'cap',t,flush=True)
    multipliers=[479811910,0,0,0,0,65159459,0,0,0,0,266869701,0,0,0,15655155,
                 119025901,0,376318382,0,0,0,0,66350545,0,0,0,0,121346389,0,
                 181229300,480618257,0,4791849,95902556,74057381,0,0,0,0,0]
    odds=ver.local(r,True)
    assert min(odds)>0 and len(multipliers)==len(pairs)
    S=Counter()
    for ((a0,b0),m),n in zip(pairs.items(),multipliers):
        assert n>=0
        S[a0]-=n*odds[m]; S[b0]+=n
    U=max(F(caps[i])+F(S[i],sizes[i]) for i in sizes)/C+F(a['err'])
    assert U<-F(178,10**8) and -U/F(a['mass'])>F(178,10**8)
    print('U',U,'rounded decimal',float(U))
    x=(r-1)/(r+1)
    k=sum(x**(2*j+1)/(2*j+1) for j in range(18))+x**37/(37*(1-x*x))
    assert k<F(2293893141,10**10)
    print("PASS Kc < 0.2293893141")
if __name__=='__main__':
    main()
