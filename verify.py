"""Exact certificate for the three-site erasure inequality.

Use Python 3.10 or later. No third-party packages or external data are read.
All checks are integer identities or inequalities, including positivity.
"""
from itertools import combinations_with_replacement, permutations, product
from math import isqrt
from pathlib import Path
import json


def check(test, info):
    if not test:
        raise ArithmeticError(info)


def bits(x, perm):
    return sum(((x >> j) & 1) << k for k, j in enumerate(perm))


def canon(u, v, w):
    return min((u, v, w), (v, u, (u | v) ^ w))


pairs = [(u, v) for u, v in product(range(8), repeat=2)
         if u.bit_count() + v.bit_count() >= 2]
crosses = [(u, v, w) for u, v in pairs for w in range(8)
           if not w & ~(u | v) and (not u or (u | v) < 7 or w in (0, 7))
           and canon(u, v, w) == (u, v, w)]
check((len(pairs), len(crosses)) == (57, 90), 'feature counts')


def unpack(values, family):
    """Read one integer for each orbit, in the order specified in the paper."""
    feats = crosses if family == 0 else pairs
    ix = {f: i for i, f in enumerate(feats)}
    n = len(feats)
    order = (0, 1, 3, 7) if family < 4 else (0,)
    signs = range(8) if family < 4 else range(1)
    gram = [[[None] * n for _ in range(n)] for _ in signs]
    actions = []
    for perm in permutations(range(3)):
        change = [bits(x, perm) for x in range(8)]
        if family == 0:
            turn = [ix[canon(change[u], change[v], change[w])] for u, v, w in feats]
            mirror = [ix[canon(change[v], change[u], change[w])] for u, v, w in feats]
        else:
            turn = [ix[change[u], change[v]] for u, v in feats]
            mirror = [ix[change[v], change[u]] for u, v in feats]
        actions.extend(((change, turn), (change, mirror)))
    t = 0
    for s in order:
        for i in range(n):
            for j in range(i+1):
                if gram[s][i][j] is not None:
                    continue
                entry = values[t]
                check(type(entry) is int, 'integer numerator')
                t += 1
                for change, move in actions:
                    g = gram[change[s]]
                    a, b = move[i], move[j]
                    check(g[a][b] in (None, entry), 'inconsistent orbit')
                    g[a][b] = g[b][a] = entry
    check(t == len(values), 'unused entries')
    check(all(type(x) is int for g in gram for row in g for x in row), 'incomplete orbit')
    return gram


def positive(g, den):
    """Exhibit G/den > I/60. The candidate L can be found by any means."""
    n = len(g)
    l = []
    shift = (den * 1677) // 100000
    for i in range(n):
        row = []
        for j in range(i):
            v = g[i][j] - sum(a*b for a, b in zip(row, l[j]))
            row.append(v // l[j][j])
        d = g[i][i] - shift - sum(a*a for a in row)
        check(d > 0, 'integer square root')
        row.append(isqrt(d))
        l.append(row)
    for i in range(n):
        off = 0
        for j in range(n):
            check(g[i][j] == g[j][i], 'symmetry')
            if i != j:
                off += abs(g[i][j] - sum(a*b for a, b in zip(l[i], l[j])))
        diag = g[i][i] - sum(a*a for a in l[i])
        check(60 * (diag - off) > den, 'diagonal dominance')


def read():
    obj = json.loads(Path(__file__).with_name('grams.json').read_text(encoding='utf8'))
    den = obj['denominator']
    check(type(den) is int and den > 0, 'denominator')
    vals = obj['numerators']
    check(list(map(len, vals)) == [3098, 1306, 1306, 1306, 185, 185], 'data sizes')
    grams = [unpack(t, j) for j, t in enumerate(vals)]
    for family in grams:
        for g in family:
            positive(g, den)
    print('Each of the 34 real Gram matrices strictly exceeds I/60.', flush=True)
    return den, grams


def standard(row):
    """Name the distinct nonzero letters in order of first occurrence."""
    names = {0: 0}
    return tuple(names.setdefault(c, len(names)) for c in row)


def phase_on_zero(row):
    """Exponent of i in the action on |0>, for an identity Pauli label."""
    state = k = 0
    for letter in reversed(row):
        if letter == 2:           # Y|0> = i|1>, Y|1> = -i|0>
            k += 1 + 2 * state
        elif letter == 3:         # Z|1> = -|1>
            k += 2 * state
        if letter in (1, 2):
            state ^= 1
    check(state == 0, 'Pauli label')
    return k % 4


def local(row):
    a, b, c, d, e, f = row
    phase = []
    half = []
    for r in ((a,b,c,d,e,f), (a,b,f,d,e,c), (d,b,c,a,e,f), (d,b,f,a,e,c)):
        phase.append(phase_on_zero(r))
        half.append(int((r[0] ^ r[1] ^ r[2]) == 0))
    return phase, half


def classes():
    """Six scalar factors commute. Only simultaneous permutations are used."""
    rows = [(a,b,c,d,e,a^b^c^d^e) for a,b,c,d,e in product(range(4), repeat=5)]
    code = {r: i for i, r in enumerate(rows)}
    std = {r: code[standard(r)] for r in rows}
    basic = [i for i, r in enumerate(rows) if std[r] == i]
    check(len(basic) == 187, 'local patterns')
    steps = list(permutations(range(6)))
    words = {i: [tuple(rows[i][k] for k in p) for p in steps] for i in basic}
    rep = {i: [std[r] for r in seq] for i, seq in words.items()}
    actual = {i: [code[r] for r in seq] for i, seq in words.items()}
    odd = [r.count(0) % 2 for r in rows]
    seen = set()
    for i, j, k in combinations_with_replacement(basic, 3):
        if odd[i] ^ odd[j] ^ odd[k] or (i, j, k) in seen:
            continue
        seen.update(tuple(sorted(u)) for u in zip(rep[i], rep[j], rep[k]))
        # The original labels, with no renaming, are necessary for the signs.
        yield (rows[i], rows[j], rows[k]), set(zip(actual[i], actual[j], actual[k]))


def sector_tables(grams):
    """Combine projectors using the mask of identity half-products."""
    tables = []
    for family in grams[:4]:
        n = len(family[0])
        pieces = []
        for mask in range(8):
            w = []
            for s in range(8):
                value = 1
                for j in range(3):
                    value *= 2*((mask >> j) & 1) + 1 - 2*((s >> j) & 1)
                w.append(value)
            pieces.append([[sum(w[s]*family[s][i][j] for s in range(8))
                            for j in range(n)] for i in range(n)])
        tables.append(pieces)
    return tables


def identity(den, grams):
    rows = [(a,b,c,d,e,a^b^c^d^e) for a,b,c,d,e in product(range(4), repeat=5)]
    supp = [[int(c != 0) for c in row] for row in rows]
    data = [local(row) for row in rows]
    base = {pair: i for i, pair in enumerate(pairs)}
    extras = {pair: [] for pair in pairs}
    for i, (u, v, w) in enumerate(crosses):
        extras[u,v].append((i,w))
    A, B, C, D = sector_tables(grams)
    H, K = grams[4][0], grams[5][0]
    real = (1, 0, -1, 0)
    count = terms = 0
    for representative, assignments in classes():
        count += 1
        terms += len(assignments)
        power = sum(any(row) for row in representative)
        factor = 2**power * 5**(3-power)
        left = right = 0
        for x, y, z in assignments:
            a,b,c,d,e,f = (u+2*v+4*w for u,v,w in zip(supp[x], supp[y], supp[z]))
            px,mx = data[x]
            py,my = data[y]
            pz,mz = data[z]
            h = mx[0] + 2*my[0] + 4*mz[0]
            sign = real[(px[0]+py[0]+pz[0]) % 4]
            left += 64*sign*(125*(h == 7) - factor)
            if (c,a) in base and (d,f) in base:
                right += 64*sign*H[base[c,a]][base[d,f]]
            if (d,c) in base and (f,a) in base:
                right += 64*sign*K[base[d,c]][base[f,a]]
            if (c,f) not in base or (a,d) not in base:
                continue
            i, j = base[c,f], base[a,d]
            if b == 0:
                right += sign*C[h][i][j]
                if e == 0:
                    right += sign*B[h][i][j]
            right += sign*(-1)**e.bit_count()*D[h][i][j]
            for i, u in extras[c,f]:
                for j, v in extras[a,d]:
                    l = (u & 1) + 2*(v & 1)
                    m = ((u >> 1) & 1) + (v & 2)
                    n = (u >> 2) + ((v >> 1) & 2)
                    h2 = mx[l] + 2*my[m] + 4*mz[n]
                    sign2 = real[(px[l]+py[m]+pz[n]) % 4]
                    right += sign2*A[h2][i][j]
        check(den * left == 125 * right, ('coefficient', representative, left, right))
    check(count == 1633, 'orbit count')
    print(f'All {count} real coefficient orbits match exactly ({terms} assignments).')


if __name__ == '__main__':
    identity(*read())
