from verify_lower import *
def enriched(i,U,D):
    def arm(mask,j):
        return i if (mask>>j)&1 else U
    def prod4(x):
        return x[0]*x[1]*x[2]*x[3]
    # sum over 4 transverse spins c at -1, (t,s) are the -1,-2 center spins
    def outer(a,c,t):
        far=sum((D+a*t*s)*prod4([D*D+i**2*s*b for b in c]) for s in (-1,1))
        diag=prod4([D*D+i**2*c[j]*c[(j+1)%4] for j in dirs])
        return far*diag*prod4([D+t*b*a for b in c])
    def cap(a,h):
        v=arm(a,4)
        vec=[sum((D+h*t*v)*outer(v,c,t) for t in (-1,1)) for c in states]
        for j in dirs:
            k=arm(a,j)
            shift=1<<(3-j)
            vec=[(D+k)*u+(D-k)*vec[z^shift] for z,u in enumerate(vec)]
        return [p*prod4([D+h*z[j]*arm(a,j) for j in dirs]) for z,p in zip(states,vec)]
    @lru_cache(None)
    def ring(a,b,x,y,p,q):
        l,r=arm(a,0),arm(b,0)
        t = i if a&b&1 else U
        den=D**4+i**4
        num=D**3*i+D*i**3
        base=(D+t*x*p)*(D**2*den+l*num*r*x*p)
        return base*sum((D+i*c*d)*(D**2*den+i**2*num*c*d)**2*
                        (D+l*x*c)*(D+arm(a,1)*y*c)*
                        (D+r*p*d)*(D+arm(b,1)*q*d)
                        for c,d in product((-1,1),repeat=2))
    # global spin flip recovers the row for hub -1
    sums, diffs = [], []
    for a in range(32):
        row=cap(a,1)
        sums.append([s+t for s,t in zip(row,row[::-1])])
        diffs.append([s-t for s,t in zip(row,row[::-1])])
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
def newtable(u,steps):
    U,D=u.numerator*2*steps,u.denominator*2*steps
    ans=dict.fromkeys(patterns,F())
    left=enriched(0,U,D)
    for k in range(steps):
        mid=enriched((2*k+1)*u.numerator,U,D)
        hi=enriched((2*k+2)*u.numerator,U,D)
        for ab in patterns:
            # Jensen for N, using 1/R>=1/Rhi+(Rhi-R)/Rhi^2.
            # improve lower bound by taking N(left) in the correction term.
            value,den=hi[ab]
            low,dlo=left[ab]
            nom=mid[ab][0]
            ans[ab]+=unit*u.numerator*(2*nom*den+low*(den-dlo))//(den*den)
        left=hi
    return {p:int(v) for p,v in ans.items()}

if __name__=="__main__":
    assert __debug__
    u0=F(213166,10**6)
    cost=newtable(u0,112)
    charges=[0,4337407481,2806040634,1376398724,0,4337407481,3540660800,
             2175523307,797854375,40471476,0,0,3062733194,2161883674,
             1527423581,0,2328113028,2961008257,2775840564,2148467502,1427875103]
    u=verify(cost,charges)
    assert u>u0 and atanh(u)>F(2164875024,10**10)
    print("PASS Kc > 0.2164875024")
