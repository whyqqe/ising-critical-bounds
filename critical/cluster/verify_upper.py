"""Exact maximization of averaged caps via elementary dual feasible solutions."""
import sys, json
from collections import Counter
from itertools import product,permutations
from fractions import Fraction as F
from math import comb
from pathlib import Path
import numpy as np
C=10**12
assert __debug__
def cube():
    pts=list(product([-1,1],repeat=3))
    perm=[[pts.index(tuple(s[i]*x[p[i]] for i in range(3))) for x in pts]
          for p in permutations(range(3)) for s in pts]
    own=[]
    for x in range(256):
        orbit=[sum((x>>i&1)<<k for i,k in enumerate(t)) for t in perm]
        own.append(min(min(orbit),255-max(orbit)))
    pairs={}
    for u in range(256):
        for j in range(8):
            v=u^(1<<j)
            k=(own[u],own[v])
            m=sum((v>>j&1)==(v>>(j^(1<<t))&1) for t in range(3))
            assert pairs.setdefault(k,m)==m
    return Counter(own),pairs

def local(r,boost):
    s=1/r
    def f(x):return (s+x)/(1+s*x)
    v=s**3
    l=f(s**5)
    p=s*s*l**4/(1+s*s*l**4) if boost else F(0)
    def avg(y):
        return sum(comb(4,j)*p**j*(1-p)**(4-j)*f(s**(4-2*j)*y) for j in range(5))
    A=f(l**5)
    O=avg(A)**3
    b=f(l*l*v); a=f(l*l/v)
    def h(x):return (x+v)/(1+v*x)
    odds=[]
    for m in range(4):
        I=avg(b)**(3-m)*avg(a)**m
        lo=f(s**4*b)**(3-m)*f(s**4*a)**m
        hi=f(s**-4*b)**(3-m)*f(s**-4*a)**m
        assert 0<lo<=I<=hi
        odds.append((O-v)/(1-v*O)*(h(lo)+(I-lo)*(h(hi)-h(lo))/(hi-lo)))
    theta=(s**2+s**4)/(1+s**6)
    a=s
    for _ in range(3):a=f(s**4*a)
    flips=[]
    xi2=(s+s**5)**2/((1+s**6)*(s**2+s**4))
    for rho,x in [(theta**2*a,s*xi2**2),(theta,s**4*xi2)]:
        coeff=(rho/theta-rho)/(1-rho*rho/theta)
        flips.append(coeff*((x+rho)/(1+x*rho) if boost else rho))
    return [F(x*C//1,C) for x in odds+flips]
def edges(sites):
    return [(i,j) for i,a in enumerate(sites) if max(map(abs,a))==2
            for j,b in enumerate(sites) if max(map(abs,b))==1 and
            sum(abs(x-y) for x,y in zip(a,b))==2 and
            sum(x*y for x,y in zip(a,b))==2]
def classbound(caps,omega,links):
    # target expressed in units C^{-1}. Propose bridge certificates by greedy descent.
    order=np.argsort(-caps,kind='stable')
    top=int(caps[order[0]])
    def certify(t):
        used=Counter()
        for z in order:
            f=int(z)
            if int(caps[f])<=t:break
            excess=int(caps[f])-t
            aa,bb=[(excess*w.denominator+w.numerator-1)//w.numerator for w in omega]
            best=0;choice=None
            for i,j in links:
                if ((f>>i)^(f>>j))&1:
                    a,b=f^(1<<i),f^(1<<j)
                    x=t-int(caps[a])-used[a]
                    y=t-int(caps[b])-used[b]
                    score=min(F(x,aa),F(y,bb))
                    if x>=aa and y>=bb and score>best:
                        best=score;choice=a,b
            if choice is None:return False
            a,b=choice
            used[a]+=aa;used[b]+=bb
        return True
    l=top-500000000;h=top
    while l+1<h:
        t=(l+h)//2
        if certify(t):h=t
        else:l=t
    assert certify(h)
    return h
def dual(sizes,pairs,caps,odds):
    # nonnegative multiples in units 10^{-12}, in cube()'s edge order
    numerators=[504300312,0,0,0,0,31584672,0,0,0,0,149496679,0,0,0,11149587,
                39320980,0,74327580,0,0,0,0,46591761,0,0,0,0,50309028,0,
                176349516,513242938,0,0,37782349,85340509,0,0,0,180011030,0]
    S=Counter()
    assert len(numerators)==len(pairs)
    for ((a,b),m),n in zip(pairs.items(),numerators):
        assert n>=0
        S[a]-=n*odds[m];S[b]+=n
    return max(F(caps[i])+F(S[i],sizes[i]) for i in sizes)/C

def solve(boost):
    a=json.loads(Path('physical.json').read_text())
    r=F(a['point'])
    assert r==F(443,280) and F(a['mass'])>0
    odds=local(r,boost)
    print('r, odds',r,list(map(float,odds)))
    links=edges(a['sites']);assert len(links)==24
    sizes,pairs=cube()
    assert sorted(sizes)==sorted(a['classes']) and len(pairs)==40
    with np.load('caps.npz') as z:
        caps={}
        for c in a['classes']:
            field=z[str(c)]
            assert len(field)==2**18
            caps[c]=classbound(field,odds[-2:],links)
            print(c,int(max(field)),caps[c],flush=True)
    U=dual(sizes,pairs,caps,odds)+F(a['err'])
    print('U:',U,'decimal:',float(U),'m^2 lower:',float(-U/F(a['mass'])),flush=True)
    assert U < -F(118,10**9) and -U/F(a['mass'])>F(118,10**9)
    return U

if __name__=='__main__':
    import hashlib
    for path,digest in [('physical.json','d6ef892e5cd9223ec16caa079c11785d852366b4d8ecefe27e34a48254286aad'),
                        ('owners.bin','f18d73822bf2857df9f760a5429c8b2937abf1394c8f80504041308709ffcce5')]:
        assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==digest
    if sys.argv[1:]!=['--cached']:
        import fields
        fields.field()
    else:
        print("Using cached caps. This run does not check their generation.")
    solve(True)
    x=F(163,723)
    assert (1+x)/(1-x)==F(443,280)
    k=sum(x**(2*i+1)/(2*i+1) for i in range(18))+x**37/(37*(1-x*x))
    assert k<F(2293900835,10**10)
    print("PASS Kc < 0.2293900835")
