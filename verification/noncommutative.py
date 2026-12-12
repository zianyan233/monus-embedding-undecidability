"""Independent finite S3 hostile check of the capped block model.
All products use the literal noncommutative group, even in backwards
arrows. This arithmetic audit is supplementary, not an undecidability proof.
"""
if not __debug__:
    raise SystemExit("This verification requires Python assertions; disable optimization.")

from itertools import permutations, product
from functools import cache

G = tuple(permutations(range(3)))
e = (0, 1, 2)
B = (e, (1, 0, 2), (0, 2, 1))
def compose(g,h):
    return tuple(g[i] for i in h)
def inv(g):
    return tuple(g.index(i) for i in e)
A = set(compose(g,h) for g,h in product(B, repeat=2))
assert len(A) == 5 and compose(B[1],B[2]) != compose(B[2],B[1])

def test(G,B,copies):
    nodes = list(product(G,range(copies),range(13)))
    n = len(nodes)
    dig = {x:i for i,x in enumerate(nodes)}
    bits = tuple(1 << i for i in range(n))
    all_bits = (1 << n) - 1
    zero = tuple((0,0) for x in nodes)
    unit = tuple((b,0) for b in bits)
    U = tuple((all_bits,0) for x in nodes)
    saturated = tuple((all_bits,all_bits) for x in nodes)
    col = tuple(sum(b for b,x in zip(bits,nodes) if x[2] == c) for c in range(13))
    H = tuple(tuple((col[c] if x[2]==c else 0,0) for x in nodes) for c in range(13))
    K = tuple((col[x[2]] ^ b,0) for x,b in zip(nodes,bits))
    Off = tuple((all_bits ^ col[x[2]],0) for x in nodes)
    R = ({1,2,4,5,6,7},{3,8,9,10,11,12})
    N = tuple(tuple((sum(col[(x[2]+d)%13] for d in colors),0) for x in nodes) for colors in R)
    P = {g:tuple((bits[dig[(compose(x[0],g),x[1],x[2])]],0) for x in nodes) for g in G}
    @cache
    def transpose(M):
        out = []
        for mask in bits:
            sup = hi = 0
            for b,(a,d) in zip(bits,M):
                if a & mask: sup |= b
                if d & mask: hi |= b
            out.append((sup,hi))
        return tuple(out)
    @cache
    def mul(M,T):
        columns = transpose(T)
        out = []
        for a,d in M:
            sup = hi = 0
            if a:
                for b,(c,f) in zip(bits, columns):
                    w = a & c
                    if w:
                        sup |= b
                        if w & (w-1) or w & (d|f):
                            hi |= b
            out.append((sup,hi))
        return tuple(out)
    def add(M,T):
        return tuple((a|b,d|f|(a&b)) for (a,d),(b,f) in zip(M,T))
    def total(matrices):
        out = zero
        for x in matrices: out=add(out,x)
        return out
    def uniform(m):
        for c in range(13):
            rows = {row for row,x in zip(m,nodes) if x[2]==c}
            if len(rows)!=1: return False
            for v in next(iter(rows)):
                if any((v&b) not in (0,b) for b in col): return False
        return True
    assert P[e] == unit and total(H) == add(unit,K) and add(add(K,unit),Off)==U
    assert total(N)==Off
    assert all(any(mul(mul(H[c],m),H[d]) == zero for m in N) for c,d in product(range(13),repeat=2))
    assert all(mul(a,b)==saturated for a,b in product(N,repeat=2))
    D=(K,*(add(unit,m) for m in N))
    assert all(uniform(mul(mul(a,b),c)) for a,b,c in product(D,repeat=3))
    assert len({add(U,P[g]) for g in G})==len(G)
    for g in G:
        assert mul(U,P[g])==mul(P[g],U)==U
        b=P[inv(g)]
        J=U
        Z=add(mul(b,K),Off)
        assert add(Z,b)==J
        assert add(mul(P[g],Z),unit)==mul(P[g],J)==U
        assert add(mul(Z,P[g]),unit)==mul(J,P[g])==U
        for t,m in enumerate(N):
            M=mul(b,D[1+t])
            assert M==add(b,m)
            assert add(Z,M)==add(J,m)
            assert mul(P[g],M)==mul(M,P[g])==add(unit,m)
        for op in D:
            assert mul(P[g],op)==mul(op,P[g])
        for h in G:
            assert mul(P[g],P[h])==P[compose(g,h)]
    # Recover the permutation action on a family of representatives
    # from all six group elements, not just the basepoint.
    Y={add(U,P[g]):i for i,g in enumerate(G)}
    code={g:tuple(Y[add(U,mul(P[g],P[h]))] for h in G) for g in G}
    assert len(set(code.values()))==len(G)
    assert all(sorted(p)==list(range(len(G))) for p in code.values())
    assert all(compose(code[s],code[t])==code[compose(s,t)] for s,t in product(B,repeat=2))
    print("order",len(G),"copies",copies,"worlds",n,"capped products",mul.cache_info().currsize,
        "triple-defect words",27,"squares",len(B)**2,"all passed")
    mul.cache_clear()
    transpose.cache_clear()

test((e,),(e,),4)
test(G,B,4)

