"""Compute the full partial group in Separation.lean using a finite signature.

Words here are written in *application order*, so the word for a product
xy is the word for y followed by that for x.  One t raises the height by
one, one u=t^-1 lowers it by one. At each prefix of a word of height h,
an x-period L induces displacement L*(3/2)^h in x, and a y-period M
induces displacement M*(2/3)^h in y. These displacements must be integers
at EVERY prefix: for a t step this ensures an even x displacement and a
multiple of three in y before the step; the u step reverses the roles.
Therefore equality of final displacements and of values on a single
L-by-M rectangle is necessary and sufficient for equality on all of Z^2.
This computes the source square, not the much larger semiring table.
"""
if not __debug__:
    raise SystemExit("This verification requires Python assertions; disable optimization.")

import json
from fractions import Fraction
from math import lcm

names = ("e", "a", "aa", "aaa", "t", "g")
words = ("", "a", "aa", "aaa", "t", "uat")
pairs = [y+x for x in words for y in words]
tests = ["ut", "tu", "aat", "taaa", "tuat", "at"]
def shifts(w):
    x = y = Fraction(1)
    yield x, y
    for c in w:
        assert c in "atu"
        if c != "a":
            x *= Fraction(3, 2) if c == "t" else Fraction(2, 3)
            y *= Fraction(2, 3) if c == "t" else Fraction(3, 2)
        yield x, y

def run(w,x,y):
    for c in w:
        if c == "a":
            x += 1
        elif c == "t":
            q,b = divmod(x,2)
            y,i = divmod(2*y+b,3)
            x = 3*q+i
        else:
            assert c == "u"
            q,i = divmod(x,3)
            y,b = divmod(3*y+i,2)
            x = 2*q+b
    return (x,y)

width = lcm(*(x.denominator for w in pairs+tests for x,y in shifts(w)))
height = lcm(*(y.denominator for w in pairs+tests for x,y in shifts(w)))
def signature(w):
    fx,fy = list(shifts(w))[-1]
    dx,dy = width*fx, height*fy
    values = []
    for x in range(width):
        for y in range(height):
            u,v = run(w,x,y)
            assert run(w,x+width,y) == (u+dx,v)
            assert run(w,x,y+height) == (u,v+dy)
            values.append((u,v))
    return (dx,dy,tuple(values))

assert signature("ut") == signature("tu") == signature("")
assert signature("aat") == signature("taaa")
assert signature("tuat") == signature("at")
labels = {}
def idx(w):
    return labels.setdefault(signature(w),len(labels))

base = [idx(w) for w in words]
assert base == list(range(6))
table = [[idx(y+x) for y in words] for x in words]
assert table[0] == [row[0] for row in table] == base
assert all(len(set(row)) == 6 for row in table + list(zip(*table)))
assert table[1][1] == 2 and table[2][1] == 3
assert table[4][2] == table[3][4]
assert table[5][4] == table[4][1]
assert table[5][1] != table[1][5]
assert run("auat",0,0) == (3,0) and run("uata",0,0) == (2,0)
assert len(labels)==21 and (width,height)==(12,18)
print(json.dumps(dict(B=names, card_A=len(labels), periods=[width,height],
                      product=table),sort_keys=True,indent=2))
