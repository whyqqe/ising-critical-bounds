"""Direct sum-product verification on the 94-site cubic graph at three weights."""
from itertools import product,combinations
from math import prod
import verify_extended as v

def graph():
    A={(t,x,y) for t,x,y in product(range(-1,3),range(-1,2),range(-1,2))
       if t in (0,1) or abs(x)+abs(y)<=1}
    adj=lambda x,y:sum(abs(a-b) for a,b in zip(x,y))==1
    H=((0,0,0),(1,0,0))
    edges={tuple(sorted((x,y))) for x,y in combinations(A,2) if adj(x,y)}
    edges.remove(H)
    assert len(A)==28 and len(edges)==50
    def chain(*path):
        for x,y in zip(path,path[1:]):
            e=tuple(sorted([x,y]))
            assert adj(x,y) and e not in edges
            edges.add(e)
            A.update(e)
    for k in range(2):
        for sign,b in product((-1,1),(-1,0,1)):
            def Q(t,l):
                return (t,l*sign,b) if not k else (t,b,l*sign)
            chain(Q(0,1),Q(0,2),Q(1,2),Q(1,1))
            chain(Q(0,2),Q(0,3),Q(1,3),Q(1,2))
    D=[(1,0),(0,1),(-1,0),(0,-1)]
    label={}
    for t,k,j in [(0,-1,-2),(1,2,3)]:
        for l,(x,y) in enumerate(D):
            label[t,x,y]=(t,l)
            w,z=D[(l+1)%4]
            chain((k,x,y),(k,x+w,y+z),(k,w,z))
            chain((k,x,y),(j,x,y),(j,0,0))
        chain((k,0,0),(j,0,0))
        label[k,0,0]=(t,4)
    assert len(A)==94 and len(edges)==156 and len(label)==10
    return sorted(A),sorted(edges),H,label

def setup():
    sites,edges,hub,label=graph()
    # Encode each initial factor as an edge. Contract a minimum-degree site.
    ix={x:i for i,x in enumerate(sites)}
    active={i for x,i in ix.items() if x not in hub}
    scope=[tuple(ix[x] for x in e) for e in edges]
    live=set(range(len(scope)))
    schedule=[]
    while active:
        def adjacent(i):
            return set(j for a in live if i in scope[a] for j in scope[a])-{i}
        step=min(active,key=lambda i:(len(adjacent(i)),i))
        rest=tuple(sorted(adjacent(step)))
        ids=[a for a in live if step in scope[a]]
        mask=(step,)+rest
        def indices(t):
            p=[mask.index(j) for j in t]
            return [sum(((b>>j)&1)<<h for h,j in enumerate(p)) for b in range(1<<len(mask))]
        schedule.append((ids,list(zip(*(indices(scope[a]) for a in ids)))))
        live.difference_update(ids)
        live.add(len(scope));scope.append(rest);active.remove(step)
    assert all(set(scope[i])=={ix[x] for x in hub} for i in live)
    def compute(ab,I,U,D):
        def occupied(x):
            if x not in label:return True
            t,l=label[x]
            return (ab[t]>>l)&1
        m=[I if occupied(a) and occupied(b) else U for a,b in edges]
        f=[[D+i,D-i,D-i,D+i] for i in m]
        for ids,p in schedule:
            vals=[f[i] for i in ids]
            row=[prod(a[k] for a,k in zip(vals,ks)) for ks in p]
            f.append([x+y for x,y in zip(row[::2],row[1::2])])
        plus=prod(f[i][0] for i in live)
        minus=prod(f[i][1] for i in live)
        return plus-minus,plus+minus
    return compute

if __name__=='__main__':
    assert __debug__
    calc=setup()
    fixed=None
    for i in [0,3,5]:
        U,D=5,23
        allm=v.enriched(i,U,D)
        for ab in v.patterns:
            n,e=calc(ab,i,U,D)
            N,T=allm[ab];E,r=divmod(T-i*N,D)
            assert not r
            if fixed is None:
                fixed=e//E
            assert fixed*E==e and fixed*N==n
        print('PASS 94 sites, 156 edges,',len(allm),'orbit representatives, i=',i,'factor',fixed,flush=True)
