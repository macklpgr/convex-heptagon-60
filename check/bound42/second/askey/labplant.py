#!/usr/bin/env python3
# labplant.py BITSLOG MAP CNF OUTCNF : plant a sign pattern found by the POSITION encoder into the label formula (units for occ, order, signs).
import sys, itertools as it
bits = None
for line in open(sys.argv[1]):
    if line.startswith('BITS'): _, n, bits = line.split(); n = int(n)
sgn = {}; t = 0
for a in range(n):
    for b in range(a + 1, n):
        for c in range(b + 1, n): sgn[(a, b, c)] = bits[t] == '1'; t += 1
# ranks of edges: r_in[c][(i,j)] edges of longest c-chain ending with ij; r_out starting with ij.  colour: True sign = colour 0
rin = [dict(), dict()]; rout = [dict(), dict()]
for c in range(2):
    for j in range(n):
        for i in range(j):
            rin[c][(i, j)] = 1 + max([rin[c][(h, i)] for h in range(i) if sgn[(h, i, j)] == (c == 0)] or [0])
    for i in reversed(range(n)):
        for j in reversed(range(i + 1, n)):
            rout[c][(i, j)] = 1 + max([rout[c][(j, k)] for k in range(j + 1, n) if sgn[(i, j, k)] == (c == 0)] or [0])
assert max(max(d.values()) for d in rin) <= 4
def label(v, side):
    h = [0, 0, 0]
    for o in range(n):
        if o == v or (side == 0 and o > v) or (side == 1 and o < v): continue
        e = (o, v) if side == 0 else (v, o); R = rin if side == 0 else rout
        a, b = R[1][e], R[0][e]
        if a > 3 or b > 3: return None
        for x in range(a): h[x] = max(h[x], b)
    return tuple(h)
LAB = sorted([(a, b, c) for a in range(4) for b in range(a + 1) for c in range(b + 1)], key=lambda l: (sum(l), l))
lu = [label(v, 0) for v in range(n)]; lz = [label(v, 1) for v in range(n)]
canU = [v for v in range(n) if lu[v] is not None]; canZ = [v for v in range(n) if lz[v] is not None]
assert all(lu[v] is not None or lz[v] is not None for v in range(n))
k = n // 2; side = {}
for v in range(n):
    if lu[v] is None: side[v] = 1
    elif lz[v] is None: side[v] = 0
free = [v for v in range(n) if v not in side]; needU = k - sum(1 for v in side.values() if v == 0)
for i, v in enumerate(free): side[v] = 0 if i < needU else 1
assert sum(1 for v in side.values() if v == 0) == k
slot = {v: (LAB.index(lu[v]) if side[v] == 0 else 20 + LAB.index(lz[v])) for v in range(n)}
assert len(set(slot.values())) == n, 'label clash'
pos = {s: v for v, s in slot.items()}
units = []
for line in open(sys.argv[2]):
    p = line.split()
    if p[0] == 'occ': units.append(int(p[1]) if int(p[2]) in pos else -int(p[1]))
    elif p[0] == 'bf':
        s, t2 = int(p[2]), int(p[3]); units.append(int(p[1]) if s in pos and t2 in pos and pos[s] < pos[t2] else -int(p[1]))
    elif p[0] == 'sg':
        x, y, z = int(p[2]), int(p[3]), int(p[4])
        if x in pos and y in pos and z in pos:
            a, b, c = sorted((pos[x], pos[y], pos[z])); units.append(int(p[1]) if sgn[(a, b, c)] else -int(p[1]))
src = open(sys.argv[3]); head = src.readline().split(); nv, nc = int(head[2]), int(head[3])
with open(sys.argv[4], 'w') as o:
    o.write('p cnf %d %d\n' % (nv, nc + len(units)))
    for line in src: o.write(line)
    for u in units: o.write('%d 0\n' % u)
print('planted', n, 'points, units', len(units), 'U slots', sorted(s for s in pos if s < 20))

