"""Numerical regressions for the analytic inequalities. No inference from finite testing."""
import os
for k in ['MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','NUMEXPR_NUM_THREADS','OMP_NUM_THREADS']: os.environ[k]='1'
from fractions import Fraction as F
from itertools import product
import json, math
import numpy as np

r=F(2,5)
C0=F(8192,3125)
C=float(C0)**.25
kap=2/C**2
assert F(26,25)**24<C0 and F(2*2048**2,3125**2)**24<F(16,25)**8
assert 22**4<=2**18 and 180**12<=2**90 and 512**2==2**18
margin=1-F(16,25)-F(2,512)-3*(1+F(16,25))/22-F(50,3*180)
assert margin>F(1,32)
def tr(X):return np.trace(X).real/len(X)
def sv(X):return np.linalg.svd(X,compute_uv=False)
def adj(X):return X.conj().T
def m(X,j):return (sv(X)**j).mean()
def site(X,n,R):
    E=[i for i in range(n) if i not in R]
    v=R+E
    a=2**len(R)
    b=2**len(E)
    return np.einsum('ajbj->ab',X.reshape((2,)*(2*n)).transpose(v+[j+n for j in v]).reshape(a,b,a,b))/b
def sites(n):
    for u in product((0,1),repeat=n):
        R=[j for j in range(n) if u[j]]
        yield R, float(r**sum(u)*(1-r)**(n-sum(u)))
def powers(X,n,z=1):
    U,w,Vh=np.linalg.svd(X,full_matrices=False)
    xstar=(U*w**1.2)@adj(U)
    xright=(adj(Vh)*w**1.2)@Vh
    moments=np.zeros(9)
    for R,weight in sites(n):
        Y=site(X,n,R)
        ww=sv(Y)
        moments+=weight*np.array([tr(Y),*[(ww**j).mean() for j in [2,3,4,5,6]],m(site(xstar,n,R),5),m(site(xright,n,R),5),m(Y+z*np.eye(len(Y)),6)])
    return moments
def poly_projection(n,kbits,x,z):
    # Q = |0><0|^{⊗(n-kbits)} ⊗ identity. Count retained constrained sites.
    d=n-kbits
    mu=2.**(-d)
    g=(mu*abs(z+x)**3+(1-mu)*abs(z)**3)**2
    f=math.fsum(math.comb(d,j)*.4**j*.6**(d-j)*(2.**(-j)*abs(z+2.**(j-d)*x)**6+(1-2.**(-j))*abs(z)**6) for j in range(d+1))
    p=3*abs(z)**4*mu*abs(x)**2+mu**2*abs(x)**6
    return (g-f)/p
ratios={}
checks=0
def check(key,lhs,rhs,scale=1):
    global checks
    checks+=1
    val=(lhs-rhs)/max(abs(lhs),abs(rhs),abs(scale),1e-35)
    assert math.isfinite(val) and val<3e-10,(key,lhs,rhs,val)
    ratios[key]=max(float(val),ratios.get(key,-math.inf))
def test_one(X,n):
    a=tr(X)
    A=m(X,2); B=m(X,3)
    mu=m(X,1)**2/A
    K=mu*len(X)
    check('K_rank',K,np.linalg.matrix_rank(X))
    e=C**n*mu**.5
    check('e_quality',e,math.sqrt(K/kap**n))
    at,F2,F3,F4,F5,F6,FS,FR,V=powers(X,n)
    check('trace',abs(at-a),0,max(1,abs(a)))
    check('F2',F2,mu**(3/7)*A)
    check('F4',F4,(26/25)**n*A**2)
    check('F5',F5,e*A*B)
    check('F6polar',F6,(FS*FR)**.5)
    check('F6J',max(FS,FR),C**n*m(X,12/5)**2.5)
    check('F6',F6,e*B**2)
    P=3*A+B**2
    I=np.eye(len(X))
    phi=lambda u:(u-1)**2*(u+.5)
    u=sv(I+X); s=sv(X)
    for l,h in zip(s,u):
        check('singular',l,h+1)
        check('clip',l**3-4.5*l**2,phi(h))
    y=m(I+X,3)-1
    check('identity',abs(y-3*a-1.5*A-phi(u).mean()),0,max(P,abs(y),1))
    check('lower',1+6*a+P-6*A*B-6*abs(a)*B,(1+y)**2)
    check('upper',V,1+6*a+15*F2+20*F3+15*F4+6*F5+F6)
    check('tail',2*A*B,mu**.25*P)
    if e<=1+1e-12:
        check('F4out',3*F4,mu**(5/12)*P)
        ck=1-e-2*mu**.5-3*(1+e)*mu**.25-50/3*mu**(5/12)
        check('full',ck*P+V,(1+y)**2)
    return bool(e<=1+1e-12)
rng=np.random.default_rng(75)
def cm(d,k):
    return rng.standard_normal((d,k))+1j*rng.standard_normal((d,k))
count=eligible=0
for n in range(1,6):
    d=2**n
    eye=np.eye(d,dtype=complex)
    X=cm(d,d)
    Q=np.linalg.qr(X)[0][:,:1]
    W=cm(d,1)@cm(1,d)
    data=[eye, -eye, -2*Q@adj(Q), W, .2*W+1e-5*X, 2j*Q@adj(Q), X@adj(X)/d]
    for k in (1,2,d//2,d):
        X=cm(d,k)@cm(k,d)
        X=X/m(X,3)**(1/3)
        data.extend([X,-.02*X,5*X,7j*X])
    for X in data:
        eligible+=test_one(X,n)
        count+=1
    for k in range(0,n):
        P=np.diag([1.]*(2**k)+[0.]*(d-2**k))
        z=.26+.17j
        X=(-1.2+.3j)*P
        lhs=(m(X+z*eye,3)**2-powers(X,n,z)[-1])/(3*abs(z)**4*m(X,2)+m(X,3)**2)
        check('closed',abs(lhs-poly_projection(n,k,-1.2+.3j,z)),0,max(1,abs(lhs)))
# Test the non-vacuous large-n range with exact arithmetic including rank 2^(n/4).
pcount=0
minrat=F(1)
for n in (24,25,31,32,36,48,60,84,120):
    for k in (0,1,n//4):
        d=n-k
        mu=F(1,2**d)
        for x in [F(-2),F(-1),F(-1,7),F(1,2),F(3),F(-32),F(2**(n//4))]:
            value=(mu*abs(1+x)**3+1-mu)**2
            out=sum(math.comb(d,j)*r**j*(1-r)**(d-j)*(F(1,2**j)*abs(1+F(1,2**(d-j))*x)**6+(1-F(1,2**j))) for j in range(d+1))
            p=3*mu*x**2+mu**2*x**6
            assert value-out>p/32
            minrat=min(minrat,(value-out)/p)
            pcount+=1
print(json.dumps(dict(exact_margin=str(margin),nonscalar_and_controls=count,with_e_below_one=eligible,inequality_checks=checks,
    max_scaled_excess=max(ratios.values()),exact_large_examples=pcount,min_large_ratio=float(minrat),
    width_base=kap,exponent=math.log2(kap)),indent=2))
