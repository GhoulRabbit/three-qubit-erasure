"""Exhaustive diagonal tests on at most four sites, including every tie breaking.
The moment maximizations are integral. Comparisons with rate functions use
floating point and serve as numerical regressions only.
"""
from math import log, atanh, tanh, cosh, exp
from itertools import combinations
import json

def rate(delta):
    def root(goal, f, hi):
        lo=0.
        for j in range(72):
            mid=(lo+hi)*.5
            if f(mid)>goal:hi=mid
            else:lo=mid
        return (lo+hi)*.5
    if delta==0:return 0.
    if abs(delta-log(2))<1.e-14:return log(320/67)
    a=root(delta,lambda v:((1+v)*log(1+v)+(1-v)*log(1-v))/2,1.)
    def K(u):return log(.4*cosh(6*u)+.6*cosh(u)**6)
    def b(u):
        from math import sinh
        return (.4*sinh(6*u)+.6*cosh(u)**6*tanh(u))/exp(K(u))
    u=root(a,b,32.)
    p=atanh(a)/u
    J=6*a*u-K(u)
    assert 1<p<3 and 2*delta<J<=6*delta
    assert abs(6*delta/p-J-(K(u)-6/p*log(cosh(p*u))))<3e-11
    for j in range(161):
        v=j/20
        assert K(v)-6/p*log(cosh(p*v))<=6*delta/p-J+2e-11
    return J

def optimal(n):
    """For each set, store 5^n 2^(6n) times its moment."""
    N=2**n
    allpoints=range(N)
    cols=[]
    for mask in allpoints:
        k=mask.bit_count()
        wt=2**(6*k)*3**(n-k)
        fibers=[sum(1<<x for x in allpoints if x&mask==y) for y in allpoints if y&mask==y]
        cols.append((wt,fibers))
    def moment(a):
        return sum(w*sum((a&v).bit_count()**6 for v in f) for w,f in cols)
    scale=5**n*2**(6*n)
    maxima=[0]*(N+1)
    for a in range(1,1<<N):
        r=a.bit_count()
        y=moment(a)
        maxima[r]=max(maxima[r],y)
        assert y*N**2<=scale*r*r
    assert maxima[1]*320**n==scale*67**n
    ties=0
    for k in range(1,N+1):
        J=rate(log(N/k)/n)
        assert maxima[k] <= scale*exp(-n*J)*(1+1e-12)
        w=sorted((x.bit_count() for x in allpoints),reverse=True)[k-1]
        core=[x for x in allpoints if x.bit_count()>w]
        edge=[x for x in allpoints if x.bit_count()==w]
        for t in combinations(edge,k-len(core)):
            a=sum(1<<x for x in core+list(t))
            ties+=1
            assert scale*exp(-n*J-126)/(n+1)**127<=moment(a)<=maxima[k]
        if k<N:
            assert maxima[k] <= maxima[k+1]
            assert maxima[k+1]*(k**6) <= maxima[k]*((k+1)**6)
    return {'sites':n,'sets':2**N-1,'tied_choices':ties,'scale':scale,'maxima':maxima[1:]}

if __name__=='__main__':
    values=[optimal(n) for n in range(1,5)]
    t=(5/8)**.25
    a=2*t/(1+t*t)
    gamma=1-((1+a)*log(1+a)+(1-a)*log(1-a))/(2*log(2))
    assert .0330386<gamma<.0330387
    print(json.dumps(dict(gamma=round(gamma,13),profiles=values),indent=2))
