"""Unpack the three-site erasure certificate and generate the local trace table.

Independent of the producer's Python programs. Only the standard library is used.
Run python -I -S -B independent.py /path/to/grams.json in this directory.
"""
from itertools import product, permutations
from hashlib import sha256
from pathlib import Path
from math import gcd
from struct import pack
import json
import sys
import functools

def require(condition, label):
    if not condition:
        raise ArithmeticError(label)

def check_positive(mat, denominator):
    # Leading minors by fraction-free elimination, one pivot per dimension.
    n = len(mat)
    require(all(mat[i][j] == mat[j][i] for i in range(n) for j in range(n)), 'asymmetry')
    a = [[60 * val - (denominator if i == j else 0) for j,val in enumerate(row)]
         for i,row in enumerate(mat)]
    # Positive rescaling of the entire matrix, to speed up Bareiss elimination.
    divisor = functools.reduce(gcd, (x for row in a for x in row))
    a = [[x // divisor for x in row] for row in a]
    prev = 1
    for k in range(n):
        p = a[k][k]
        require(p > 0, ('non-positive leading minor', k+1))
        for i in range(k+1,n):
            ai = a[i]
            for j in range(k+1,i+1):
                ai[j],rem = divmod(p*ai[j] - ai[k]*a[j][k],prev)
                require(rem == 0, 'non-exact elimination')
        prev = p
    return n

def mask_perm(p):
    return [sum(1 << p[i] for i in range(3) if m & (1<<i)) for m in range(8)]

pairs = [(a,b) for a in range(8) for b in range(8) if (8*a+b).bit_count() >= 2]
def select(a,b,s):
    return min((a,b,s),(b,a,(a|b)-s))

triples = sorted({select(a,b,s) for a,b in pairs for s in range(8) if s|(a|b) == a|b
                  and (min(a,b)==0 or (a|b)!=7 or s in {0,7})})
require((len(pairs),len(triples))==(57,90), 'features')
def orbit_matrices(k, num):
    feats = pairs if k!=0 else triples
    sectors = range(8) if k<4 else range(1)
    labels = {f:i for i,f in enumerate(feats)}
    maps = []
    for p in permutations(range(3)):
        a = mask_perm(p)
        for rev in [True,False]:
            new = []
            for feat in feats:
                u,v = (a[feat[1]],a[feat[0]]) if rev else (a[feat[0]],a[feat[1]])
                new.append(labels[select(u,v,a[feat[2]]) if k==0 else (u,v)])
            require(sorted(new)==list(range(len(feats))), 'bad symmetry')
            maps.append((a,new))
    # The first visited element in each orbit is the least (sector,i,j)
    # when i>=j. Minimal sector masks are 0,1,3,7.
    def orbit(s,i,j):
        return min((m[s],max(t[i],t[j]),min(t[i],t[j])) for m,t in maps)
    orbits = [[[orbit(s,i,j) for j in range(len(feats))] for i in range(len(feats))]
              for s in sectors]
    keys = sorted({v for g in orbits for row in g for v in row})
    require(len(keys)==len(num) and all(type(q) is int for q in num), 'data count or type')
    table = dict(zip(keys,num))
    return [[[table[v] for v in row] for row in g] for g in orbits]

# Exact signed permutation matrices. The j-th tuple is (output row, exponent of i).
P = [((0,0),(1,0)), ((1,0),(0,0)), ((1,1),(0,3)), ((0,0),(1,2))]
SW = ((0,0),(2,0),(1,0),(3,0))
def mul(*ops):
    out = ops[-1]
    for a in reversed(ops[:-1]):
        out = tuple((a[j][0],(a[j][1]+s)%4) for j,s in out)
    return out
def tensor(a,b):
    return tuple((2*i+j,(s+t)%4) for i,s in a for j,t in b)
def transpose(a,adjoint=False):
    b = [None]*len(a)
    for i,(j,e) in enumerate(a):
        b[j]=(i,(-e if adjoint else e)%4)
    return tuple(b)
def trace(a):
    u = [0,0,0,0]
    for i,(j,e) in enumerate(a):
        if i==j:
            u[e]+=1
    return (u[0]-u[2],u[1]-u[3])
def times(a,k):
    return (k*a[0], k*a[1])
def plus(a,b):
    return (a[0]+b[0],a[1]+b[1])
def gaussian(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+b[0]*a[1])
zero=(0,0)
units=[(1,0),(0,1),(-1,0),(0,-1)]
def exchange(a):
    return mul(SW,a,SW)
def projector(left,right,weight):
    # Return two times ordinary Tr(left * Pi_s * right * weight) at one site.
    bare = trace(mul(left,right,weight))
    swap = trace(mul(left,SW,right,weight))
    return (plus(bare,swap),plus(bare,times(swap,-1)))

def local(code):
    letters = [(code>>(2*i)) & 3 for i in range(6)]
    a,b,c,d,e,f = [P[x] for x in letters]
    six = trace(mul(a,b,c,d,e,f))
    separate = gaussian(trace(mul(a,b,c)),trace(mul(d,e,f)))
    # Test single-copy families in their actual adjoint/weight order.
    H = trace(mul(transpose(mul(c,b,a),True),d,e,f))
    K = trace(mul(b,transpose(mul(d,c),True),e,f,a))
    require(H==K==six, ('single-copy order',letters))
    # Tensor product of the global Y factors, with full matrix transpose.
    flip_e = mul(P[2],transpose(e),P[2])
    L,R,W = tensor(c,f),tensor(a,d),tensor(b,e)
    base = projector(L,R,W)
    require(projector(L,R,tensor(b,flip_e)) ==
            tuple(times(t,1 if letters[4]==0 else -1) for t in base), 'spin sign')
    projected = [projector(l,r,W) for r in (R,exchange(R)) for l in (L,exchange(L))]
    if six==zero:
        require(separate==zero and all(v==zero for q in projected for v in q),'missed term')
        return 65535
    # The two sector traces take only eight possible ordered pairs of values.
    # Record their actual values in an index. h=1 selects (3,1), h=0 selects (1,-1).
    values = [(times(z,2*x),times(z,2*y)) for x,y in [(1,-1),(3,1)] for z in units]
    labels = [values.index(q) for q in projected]
    require(all(v%2==sum(j>0 for j in letters)%2 for v in labels),'phase parity')
    require(six == times(units[labels[0]%4],2) and
            separate == times(six,2*(labels[0]//4)), 'target scalar trace')
    return sum(t<<(4*i) for i,t in enumerate(labels))

def write_data(path):
    raw = path.read_bytes()
    print('Input SHA256',sha256(raw).hexdigest(),flush=True)
    obj = json.loads(raw)
    n = obj['denominator']
    require(type(n) is int and 0 < n < 10**26 and n % 125==0,'bad denominator')
    require(len(obj['numerators'])==6,'bad family count')
    highest = max(abs(x) for nums in obj['numerators'] for x in nums)
    require(highest < 10**27,'input bound')
    print('Common denominator',n,'maximum absolute numerator',highest,flush=True)
    tr = [local(i) for i in range(4096)]
    active = sum(r!=65535 for r in tr)
    require(active==1024,'local support count')
    require(all((v!=65535)==(functools.reduce(int.__xor__,((i>>(2*j))&3 for j in range(6)))==0)
             for i,v in enumerate(tr)), 'XOR')
    print('Local 2x2 and 4x4 matrix traces verified on all 4096 words, 1024 active.',flush=True)
    with open('tables.bin','wb') as out:
        out.write(n.to_bytes(16,'little',signed=True))
        out.write(pack('<4096H',*tr))
        for t in pairs+triples:
            out.write(bytes(t))
        counts=[]
        for f,nums in enumerate(obj['numerators']):
            family=orbit_matrices(f,nums)
            count=0
            for mat in family:
                count+=check_positive(mat,n)
                for row in mat:
                    for v in row:
                        out.write(v.to_bytes(16,'little',signed=True))
            counts.append(count)
            print('Family', 'ABCDHK'[f],len(family),'matrices,',count,'positive leading minors.',flush=True)
        print('Sylvester criterion certifies all 34 Gram matrices above I/60,',sum(counts),'minors.',flush=True)
if __name__=='__main__':
    write_data(Path(sys.argv[1]))

