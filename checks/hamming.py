"""Independent arithmetic checks for prescribed-density and Hamming-section arguments."""
from math import comb, sqrt, exp, log, pi, fsum, lgamma
from fractions import Fraction as F
from itertools import product
import json

r=F(2,5)
def direct(n,m):
    """Erasure masks and assignments on the entire 2^n cube for weight >= m."""
    total=F(0)
    for mask in range(1<<n):
        k=mask.bit_count()
        counts={}
        for x in range(1<<n):
            if x.bit_count()>=m: counts[x&mask]=counts.get(x&mask,0)+1
        total+=r**k*(1-r)**(n-k)*sum(F(v,2**(n-k))**6 for v in counts.values())/(2**k)
    return total
def exact(n,m):
    """Exchangeable formula, independently of direct enumeration."""
    s=F(0)
    for k in range(n+1):
        tail=[sum(comb(n-k,i) for i in range(max(j,0),n-k+1)) for j in range(m+1)]
        value=sum(comb(k,b)*tail[max(m-b,0)]**6 for b in range(k+1))
        s+=comb(n,k)*r**k*(1-r)**(n-k)*F(value,2**(k+6*(n-k)))
    return s
def checksmall():
    count=0
    for n in range(1,9):
        for m in range(1,n+1):
            x=exact(n,m)
            assert x==direct(n,m)
            mass=F(sum(comb(n,i) for i in range(m,n+1)),2**n)
            assert mass**6<=x<=mass**2
            count+=1
    return count
def cgfs():
    raw={}
    for h in (1,6):
        vals=[]
        for j in (2,4,6):
            vals.append(r*h**j+(1-r)*sum(F(sum(t)**j,2**h) for t in product([1,-1],repeat=h)))
        a,b,c=vals
        raw[h]=(a,b-3*a*a,c-15*a*b+30*a**3)
    assert raw[6][:2]==(18,-396)
    # Legendre rates obtained by eliminating t, through order a^4.
    def rates(h):
        p,q,_=raw[h]
        return F(h*h,2)/p,-q*F(h**4,24)/p**4
    d2,d4=(x-2*y for x,y in zip(rates(6),rates(1)))
    assert d2==0 and d4==F(1,27)
    return str(d4)
# Direct conditional-binomial probabilities and lattice saddle estimates.
def tailrow(m):
    # Fair binomial probabilities from the mode. No factorials or large powers.
    mode=m//2
    p=[0.]*(m+1)
    p[mode]=1.
    for j in range(mode,m):p[j+1]=p[j]*(m-j)/(j+1)
    for j in range(mode,0,-1):p[j-1]=p[j]*j/(m-j+1)
    z=fsum(p)
    for j in range(m+1):p[j]/=z
    tail=[0.]*(m+2)
    for j in reversed(range(m+1)):tail[j]=tail[j+1]+p[j]
    return p,tail
def coupling(n,m):
    # k, the number of retained coordinates, is Bin(n,2/5).
    # O(n sqrt(n)) work after removing a > 13 sigma tail.
    out=0.
    for k in range(max(0,int(.4*n-7*sqrt(n))),min(n,int(.4*n+7*sqrt(n)))+1):
        w=exp(lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1)+k*log(.4)+(n-k)*log(.6))
        p=tailrow(k)[0]
        tail=tailrow(n-k)[1]
        out+=w*fsum(p[b]*tail[min(max(m-b,0),n-k+1)]**6 for b in range(k+1))
    return out
def diag(n,scale):
    _,tail=tailrow(n)
    m=next(j for j in range(n+1) if tail[j]<=exp(-scale))
    q=tail[m]
    f=coupling(n,m)
    L=-log(q)
    const=3**6/(16*pi*pi*sqrt(3*(3/5)**5))
    lead=const*q**2/L**2*exp(-4*L**2/(27*n))
    return dict(n=n,m=m,L=L,joint=f,mass=q,ratio=f/lead)
if __name__=='__main__':
    data={'small_exact':checksmall(),'fourth_term':cgfs(),'finite_samples':[diag(n,n**.5*.25) for n in [128,512,2048,8192]]}
    print(json.dumps(data,indent=2))
