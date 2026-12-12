#!/usr/bin/env python3
"""Independent exact checks for the concrete capped-matrix diagram.
Encoded support of entries >=1 and >=2, no floats or dependencies.
Finite cyclic examples check algebra/notation, not the infinite proof.
"""
if not __debug__:
    raise SystemExit("This verification requires Python assertions; disable optimization.")

from itertools import product
import random

C = range(13)
R = (frozenset((1, 2, 4, 5, 6, 7)), frozenset((3, 8, 9, 10, 11, 12)))
assert not R[0] & R[1] and all(0 not in r for r in R)
for a, b in product(R, repeat=2):
    assert {(x+y) % 13 for x, y in product(a, b)} == set(C)

def add(a, b):
    return tuple((u|x, v|y|(u&x)) for (u, v), (x, y) in zip(a,b))

def mul(a, b):
    result = []
    for support, twice in a:
        oneout = twoout = 0
        while support:
            bit = support & -support
            x, y = b[bit.bit_length()-1]
            twoout |= (oneout & x) | (x if twice & bit else y)
            oneout |= x
            support -= bit
        result.append((oneout, twoout))
    return tuple(result)

def run(n):
    W = list(product(range(n), range(4), C))
    ix = {x:i for i,x in enumerate(W)}
    full = (1 << len(W)) - 1
    col = {c:sum(1 << ix[(g,t,c)] for g in range(n) for t in range(4)) for c in C}
    Z0 = tuple((0,0) for x in W)
    J = tuple((full,0) for x in W)
    I = tuple((1<<i,0) for i in range(len(W)))
    masks = tuple(tuple((sum(col[(x[2]+d)%13] for d in ds),0) for x in W) for ds in R)
    colors = [tuple((col[c],0) if x[2] == c else (0,0) for x in W) for c in C]
    K = tuple((col[x[2]]^(1<<i),0) for i,x in enumerate(W))
    assert add(I,K) == tuple((col[x[2]],0) for x in W)
    fwd = [tuple((1<<ix[((x[0]+a)%n,x[1],x[2])],0) for x in W) for a in range(n)]
    holes = [tuple((full^one,0) for one,_ in a) for a in fwd]
    mixed = [[add(f,m) for m in masks] for f in fwd]
    for a,b in product(range(n),repeat=2):
        assert mul(fwd[a],fwd[b]) == fwd[(a+b)%n]
    assert len({add(J,f) for f in fwd}) == n
    for a in range(n):
        inv = (-a)%n
        z = holes[inv]
        assert mul(fwd[a],z) == holes[0] == mul(z,fwd[a])
        assert add(holes[0],I) == J
        for r in range(2):
            m = mixed[inv][r]
            assert add(z,m) == add(J,masks[r])
            assert mul(m,fwd[a]) == add(I,masks[r]) == mul(fwd[a],m)
    for c,d in product(C,C):
        assert any(mul(mul(colors[c],m),colors[d]) == Z0 for m in masks)
    two = tuple((full,full) for x in W)
    for r,s in product(masks, repeat=2):
        assert mul(r,s) == two
    def coarse(a):
        representatives = {}
        for (g,t,c),row in zip(W,a):
            if c in representatives:
                if representatives[c] != row: return False
            else:
                representatives[c] = row
                for b in col.values():
                    if any(v&b not in (0,b) for v in row): return False
        return True
    for x,y in product([K,*holes], repeat=2):
        for a in fwd:
            assert coarse(mul(mul(x,a),y))
    rng = random.Random(532)
    for _ in range(120):
        a,b = (rng.choice(list(product(range(n),range(2)))) for i in range(2))
        w = I
        for j in range(rng.randrange(6)):
            w = mul(w,rng.choice([I,K,*holes,*fwd]))
        assert mul(mul(mixed[a[0]][a[1]],w),mixed[b[0]][b[1]]) == two
    print(f'C_{n}: all diagram identities, color sandwich zeros, hole coarsening, and 120 seeded intermediate-word samples')

for n in (1, 3, 5): run(n)
