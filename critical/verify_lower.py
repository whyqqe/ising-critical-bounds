"""Integer verification of the extended prism. No imports from Qiu's repository."""
from itertools import product, combinations
from fractions import Fraction as F
from functools import lru_cache
import sys

unit = 10**12
w = [1127558275,544046375,544046375,94806903,0]
states = list(product((-1,1),repeat=4))
dirs = range(4)

def transforms(a,b):
    for t,h in product(dirs,(-1,1)):
        def rot(x):
            return (x&16)+sum(((x>>((t+h*j)%4))&1)<<j for j in dirs)
        yield rot(a),rot(b)
        yield rot(b),rot(a)

pairs = list(product(range(32), repeat=2))
rep = {p:min(transforms(*p)) for p in pairs}
patterns = sorted(set(rep.values()))
groups = {}
for a,b in patterns:
    groups.setdefault((a%16,b%16),[]).append((a,b))

def values(i,U,D):
    # weight of a marked-marked edge i/D, every other edge U/D
    def arm(mask,j):
        return i if (mask>>j)&1 else U
    def cap(m,z,h):
        v = arm(m,4)
        return (prod4([D+h*z[j]*arm(m,j) for j in dirs])*
                sum((D+h*t*v)*prod4([D*D+t*z[j]*v*arm(m,j) for j in dirs])
                    for t in (-1,1)))
    @lru_cache(None)
    def ring(a,b,x,y,p,q):
        # two adjacent transverse spins x,y (p,q) in plane 0 (1).
        l,r=arm(a,0),arm(b,0)
        t = i if a&b&1 else U
        base=(D+t*x*p)*(D**3+l*i*r*x*p)
        # corner spins joined by one edge and two disjoint 3-bond bypasses.
        return base*sum((D+i*c*d)*(D**3+i**3*c*d)**2*
                        (D+l*x*c)*(D+arm(a,1)*y*c)*
                        (D+r*p*d)*(D+arm(b,1)*q*d)
                        for c,d in product((-1,1),repeat=2))
    def prod4(x):
        return x[0]*x[1]*x[2]*x[3]
    sums, diffs = [], []
    for a in range(32):
        row = [(cap(a,z,1),cap(a,z,-1)) for z in states]
        sums.append([s+t for s,t in row])
        diffs.append([s-t for s,t in row])
    # common i-independent scaling. Reconstruct the sum over one spin-flip pair.
    out={}
    for (a,b),ab in groups.items():
        masks=[(((a>>j)&1)+2*((a>>((j+1)%4))&1),
                ((b>>j)&1)+2*((b>>((j+1)%4))&1)) for j in dirs]
        mat=[[prod4([ring(*masks[j],z[j],z[j-3],v[j],v[j-3])
                 for j in dirs]) for v in states] for z in states[:8]]
        for m,n in ab:
            def bilinear(arr):
                return sum(arr[m][k]*sum(u*v for u,v in zip(row,arr[n]))
                           for k,row in enumerate(mat))
            E,N=bilinear(sums),bilinear(diffs)
            assert 0<=N<E
            out[m,n]=N,E*D+i*N
    return out

def table(u,steps):
    U,D=u.numerator*2*steps,u.denominator*2*steps
    ans=dict.fromkeys(patterns,0)
    for k in range(steps):
        mid=values((2*k+1)*u.numerator,U,D)
        hi=values((2*k+2)*u.numerator,U,D)
        for ab in patterns:
            ans[ab]+=unit*2*u.numerator*mid[ab][0]//hi[ab][1]
    return ans

def slot(a):
    return (a&15).bit_count()+5*(a>>4)
def allowed(a):
    return [j for j in range(5) if a>>j&1]
def kind(x,y):
    if x==4 or y==4:
        return 0 if x==y else 1
    return 2 if x==y else 3 if (x-y)%2 else 4

def constraints(cost):
    edge={}
    for a,b in pairs:
        X,Y=allowed(a),allowed(b)
        v=cost[rep[a,b]]
        j,k=sorted([slot(a),slot(b)])
        for x,y in product(X,Y):
            z=(j,k,0)
            edge[z]=min(edge.get(z,unit),v-w[kind(x,y)])
        if min(len(X),len(Y))>=2:
            z=(j+10,k+10,1)
            edge[z]=min(edge.get(z,unit),v)
    stars=set()
    for mask in range(64):
        S=[j for j in range(6) if mask>>j&1]
        for P in combinations(S,2):
            stars.add(tuple(sorted(len(S)-1+4*((j^1) in S)+10*(j not in P) for j in S)))
    return edge,sorted(stars)

def verify(cost,charges):
    edge,stars=constraints(cost)
    theta=charges[20]
    assert len(charges)==21 and min(charges)>=0
    slack=min(c+theta*t-charges[j]-charges[k] for (j,k,t),c in edge.items())
    gamma=min(sum(charges[j] for j in s) for s in stars)
    print('patterns, rows, stars, slack, gamma, theta:',len(cost),len(edge),len(stars),slack,gamma,theta)
    assert slack>=0 and theta*5<unit
    cap=F(1182583,250000)
    assert (5/cap)**1000 < F(5,4)**249
    g=F(gamma,unit)-F(249,1000)*F(theta,unit)
    t=1+g+g*g/2+g**3/6
    print('u, K, r bounds',float(t/cap),float(atanh(t/cap)),float((cap+t)/(cap-t)))
    return t/cap

def atanh(x):
    return sum(x**(2*j+1)/(2*j+1) for j in range(18))

if __name__=="__main__":
    assert __debug__
    u0=F(213145,10**6)
    cost=table(u0,256)
    charges=[0,4296140736,2772198644,1349758003,0,4296140736,
             3507812379,2149155754,777632341,26121098,0,0,3047883682,
             2146984481,1519533375,0,2312269947,2946382232,2758740957,
             2135009318,1439240725]
    u=verify(cost,charges)
    assert u>u0
    assert atanh(u)>F(2164684404,10**10)
    print("PASS Kc > 0.2164684404")
