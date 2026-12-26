#!/usr/bin/env python3
# labplant2.py BITSLOG : find X + tail inside a sign pattern of the class (from the position encoder), build lab2.py's formula
# with W, RC, RA equal to the pattern's own values, plant order, signs and labels as units; the result must be satisfiable.
import os, sys, tempfile, itertools as it, subprocess
bits = None
for line in open(sys.argv[1]):
    if line.startswith('BITS'): _, n, bits = line.split(); n = int(n)
sgn = {}; t = 0
for a in range(n):
    for b in range(a + 1, n):
        for c in range(b + 1, n): sgn[(a, b, c)] = bits[t] == '1'; t += 1
def ranks(P):
    r = [dict(), dict()]
    for c in range(2):
        for jj, j in enumerate(P):
            for i in P[:jj]:
                r[c][(i, j)] = 1 + max([r[c][(h, i)] for h in P if h < i and sgn[(h, i, j)] == (c == 0)] or [0])
    return r
def labels(P):
    r = ranks(P); lab = {}
    for v in P:
        h = [0, 0, 0, 0]
        for o in P:
            if o >= v: continue
            a, b = r[1][(o, v)], r[0][(o, v)]
            for x in range(a): h[x] = max(h[x], b)
        lab[v] = tuple(h)
    return lab
best = None
for y in range(n - 5, 4, -1):
    tail = None
    for q in it.combinations(range(y + 1, n), 4):
        ch = (y,) + q
        if all(sgn[(ch[i], ch[i + 1], ch[i + 2])] for i in range(3)): tail = q; break
    if not tail: continue
    X = list(range(y + 1))
    while True:
        lab = labels(X); both = [v for v in X if lab[v][3] >= 1 and lab[v][0] == 4]
        if not both: break
        if y in both: X = None; break
        X.remove(both[0])
    if X is None: continue
    lab = labels(X); C = sum(1 for v in X if lab[v][3] == 0); A = sum(1 for v in X if lab[v][0] <= 3)
    if best is None or C + A > best[0]: best = (C + A, C, A, y, tail, X, lab)
Wv, C, A, y, tail, X, lab = best
print('X', len(X), 'y', y, 'tail', tail, 'C', C, 'A', A, 'W', Wv, 'u', sum(1 for v in X if lab[v][3] == 0 and lab[v][0] <= 3))
B = tempfile.mkdtemp(prefix='plant2-', dir='.') + '/plant2'
subprocess.run([sys.executable, '-I', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lab2.py'), str(Wv), str(C), str(A), B + '.cnf'], check=True)
slots = {}; pos = {}
for line in open(B + '.cnf.map'):
    p = line.split()
    if p[0] == 'occ' and p[3] != 'q': slots[tuple(int(ch) for ch in p[3])] = int(p[2])
for v in X: pos[slots[lab[v]]] = v
assert len(pos) == len(X), 'label clash'
for i, q in enumerate(tail): pos[50 + i] = q
units = []
for line in open(B + '.cnf.map'):
    p = line.split()
    if p[0] == 'occ': units.append(int(p[1]) if int(p[2]) in pos else -int(p[1]))
    elif p[0] == 'bf':
        s, t2 = int(p[2]), int(p[3]); units.append(int(p[1]) if s in pos and t2 in pos and pos[s] < pos[t2] else -int(p[1]))
    elif p[0] == 'sg':
        x, y2, z = int(p[2]), int(p[3]), int(p[4])
        if x in pos and y2 in pos and z in pos:
            a, b, c = sorted((pos[x], pos[y2], pos[z])); units.append(int(p[1]) if sgn[(a, b, c)] else -int(p[1]))
src = open(B + '.cnf'); head = src.readline().split()
with open(B + '.planted.cnf', 'w') as o:
    o.write('p cnf %d %d\n' % (int(head[2]), int(head[3]) + len(units)))
    for line in src: o.write(line)
    for u in units: o.write('%d 0\n' % u)
print('units', len(units))

