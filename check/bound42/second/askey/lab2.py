#!/usr/bin/env python3
# lab2.py W RC RA OUT -- own label formula for the second family for the bound 42 (written from the mathematics of its sections 1 and 3).
# X: ordered points with signs (true = cup), followed by four tail points q1..q4.  All 4-point rule, no 6-cup, no 6-cap, no convex 7-gon.
# The last point y of X starts the 5-cup y,q1,q2,q3,q4.  A point of X is named by its END label inside X: the down-set of the pairs
# (a,b), a = edges of the longest cap ending with edge uv, b = the same for cups, over u < v; heights h[a], a = 1..4, at most 4.
# No point of X ends both a 5-cap and a 5-cup: labels with h[4] >= 1 and h[1] = 4 are left out, 50 labels remain.
# C = points that end no 5-cap (h[4] = 0), A = points that end no 5-cup (h[1] <= 3).  |C| + |A| >= W, |C| <= RC, |A| <= RA.
# Slots 0..49 = labels of X, 50..53 = q1..q4.  Pieces fix which of the 20 labels with h[4] = 0 and h[1] <= 3 are used (units on occ).
import sys, itertools as it
W, RC, RA, OUT = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
LAB = [(a, b, c, d) for a in range(5) for b in range(a + 1) for c in range(b + 1) for d in range(c + 1) if not (a == 4 and d >= 1)]
LAB.sort(key=lambda l: (sum(l), l)); NX = len(LAB); assert NX == 50
M = NX + 4; Q = list(range(NX, M))
def sub(s, t): return all(x <= y for x, y in zip(s, t))
nv = 0
def new():
    global nv; nv += 1; return nv
occ = [new() for _ in range(M)]
def possible(s, t):
    if s == t: return False
    if s >= NX: return t >= NX and s < t                              # tail: only q_i before q_j, i < j
    if t >= NX: return True                                           # every point of X is before the tail
    if sub(LAB[t], LAB[s]): return False                              # u < v in X: label(v) is not inside label(u)
    if sum(LAB[t]) == 0: return False                                 # empty end label: first point
    return True
bf = [[new() if possible(s, t) else None for t in range(M)] for s in range(M)]
f = open(OUT, 'w'); f.write('p cnf %12d %12d\n' % (0, 0)); ncl = 0
buf = []
def add(*c):
    global ncl
    buf.append(' '.join(map(str, c)) + ' 0\n'); ncl += 1
    if len(buf) >= 200000: f.write(''.join(buf)); buf.clear()
for q in Q: add(occ[q])
for s in range(M):
    for t in range(M):
        if s == t: continue
        b = bf[s][t]
        if b: add(-b, occ[s]); add(-b, occ[t])
        if s < t:
            c = bf[t][s]
            if b and c: add(-b, -c)
            add(*([-occ[s], -occ[t]] + [x for x in (b, c) if x]))
for s in range(M):
    for t in range(M):
        if not bf[s][t]: continue
        for w in range(M):
            if w == s or w == t or not bf[t][w]: continue
            if bf[s][w]: add(-bf[s][t], -bf[t][w], bf[s][w])
            else: add(-bf[s][t], -bf[t][w])
sg = {}
for x, y, z in it.combinations(range(M), 3): sg[(x, y, z)] = new()
TP, TN = {}, {}
for x, y, z in it.permutations(range(M), 3):
    if not (bf[x][y] and bf[y][z] and bf[x][z]): continue
    g = sg[tuple(sorted((x, y, z)))]
    p, n = new(), new(); TP[(x, y, z)] = p; TN[(x, y, z)] = n
    add(-p, bf[x][y]); add(-p, bf[y][z]); add(-p, g); add(-bf[x][y], -bf[y][z], -g, p)
    add(-n, bf[x][y]); add(-n, bf[y][z]); add(-n, -g); add(-bf[x][y], -bf[y][z], g, n)
TT = (TP, TN)   # colour 0 = cup, 1 = cap
ri = [dict(), dict()]; ro = [dict(), dict()]
for s in range(M):
    for t in range(M):
        if not bf[s][t]: continue
        for c in range(2):
            ri[c][(s, t)] = [None, bf[s][t]] + [new() for _ in range(3)]
            ro[c][(s, t)] = [None, bf[s][t]] + [new() for _ in range(3)]
            for k in range(2, 5):
                add(-ri[c][(s, t)][k], ri[c][(s, t)][k - 1]); add(-ro[c][(s, t)][k], ro[c][(s, t)][k - 1])
for c in range(2):
    T = TT[c]
    wit_i = dict(); wit_o = dict()
    for (x, y, z), t in T.items():
        a, b = ri[c][(x, y)], ri[c][(y, z)]; p, q = ro[c][(y, z)], ro[c][(x, y)]
        for k in range(1, 4):
            add(-t, -a[k], b[k + 1]); add(-t, -p[k], q[k + 1])
        add(-t, -a[4]); add(-t, -p[4])
        for k in range(1, 5): add(-t, -a[k], -p[5 - k])
        for k in range(1, 4):
            w = new(); add(-w, t); add(-w, a[k]); wit_i.setdefault((y, z, k + 1), []).append(w)
            w = new(); add(-w, t); add(-w, p[k]); wit_o.setdefault((x, y, k + 1), []).append(w)
    for (s, t) in ri[c]:
        for k in range(2, 5):
            add(*([-ri[c][(s, t)][k]] + wit_i.get((s, t, k), [])))
            add(*([-ro[c][(s, t)][k]] + wit_o.get((s, t, k), [])))
# end labels of the points of X (incoming edges come from X only, since the tail is after X)
for l in range(NX):
    h = LAB[l] + (0,)
    edges = [(o, l) for o in range(NX) if o != l and bf[o][l]]
    for e in edges:
        for a in range(1, 5):
            if h[a - 1] + 1 <= 4: add(-ri[1][e][a], -ri[0][e][h[a - 1] + 1])
    for a in range(1, 5):
        b = h[a - 1]
        if b == 0 or h[a] == b: continue
        cl = [-occ[l]]
        for e in edges:
            w = new(); add(-w, ri[1][e][a]); add(-w, ri[0][e][b]); cl.append(w)
        add(*cl)
# the last point of X starts the 5-cup y, q1, q2, q3, q4
for s in range(NX): add(*([-occ[s]] + [bf[s][t] for t in range(NX) if t != s and bf[s][t]] + [TP[(s, Q[0], Q[1])]]))
add(TP[(Q[0], Q[1], Q[2])]); add(TP[(Q[1], Q[2], Q[3])])
for x, y, z, w in it.permutations(range(M), 4):
    tr = [(x, y, z), (x, y, w), (x, z, w), (y, z, w)]
    if any(t not in TP for t in tr): continue
    for i, j, k in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)):
        add(-TP[tr[i]], -TN[tr[j]], -TP[tr[k]]); add(-TN[tr[i]], -TP[tr[j]], -TN[tr[k]])
E4 = [dict(), dict()]; E5 = [dict(), dict()]; P4 = [dict(), dict()]; P5 = [dict(), dict()]
def get(d, key):
    if key not in d: d[key] = new()
    return d[key]
for c in range(2):
    T = TT[c]
    for (x, y, z), t in T.items():
        for w in range(M):
            if w in (x, y, z) or (y, z, w) not in T or not bf[x][w]: continue
            add(-t, -T[(y, z, w)], get(E4[c], (x, z, w)))
    for (x, y, z), e in list(E4[c].items()):
        add(-e, get(P4[c], (x, z)))
        for w in range(M):
            if w in (x, y, z) or (y, z, w) not in T or not bf[x][w]: continue
            add(-e, -T[(y, z, w)], get(E5[c], (x, z, w)))
    for (x, y, z), e in E5[c].items(): add(-e, get(P5[c], (x, z)))
for c in range(2):
    for key, p in P5[c].items():
        if key in P4[1 - c]: add(-p, -P4[1 - c][key])
def counter(lits, kmax):
    # returns ge[j], j = 1..kmax: at least j of lits are true (both directions)
    prev = None
    for i in range(len(lits)):
        cur = [new() for _ in range(kmax)]
        for j in range(kmax):
            if j == 0: add(-lits[i], cur[0])
            if prev:
                add(-prev[j], cur[j])
                if j > 0: add(-lits[i], -prev[j - 1], cur[j])
            cl = [-cur[j]]
            if prev: cl.append(prev[j])
            if j == 0: cl.append(lits[i])
            elif prev:
                w = new(); add(-w, lits[i]); add(-w, prev[j - 1]); cl.append(w)
            add(*cl)
        prev = cur
    return [None] + prev
Cs = [occ[l] for l in range(NX) if LAB[l][3] == 0]; As = [occ[l] for l in range(NX) if LAB[l][0] <= 3]
add(counter(Cs + As, W)[W])
if RC < len(Cs): add(-counter(Cs, RC + 1)[RC + 1])
if RA < len(As): add(-counter(As, RA + 1)[RA + 1])
f.write(''.join(buf)); f.seek(0); f.write('p cnf %12d %12d\n' % (nv, ncl)); f.close()
with open(OUT + '.map', 'w') as m:
    for i in range(NX): m.write('occ %d %d %s\n' % (occ[i], i, ''.join(map(str, LAB[i]))))
    for i in Q: m.write('occ %d %d q\n' % (occ[i], i))
    for s in range(M):
        for t in range(M):
            if bf[s][t]: m.write('bf %d %d %d\n' % (bf[s][t], s, t))
    for (x, y, z), g in sg.items(): m.write('sg %d %d %d %d\n' % (g, x, y, z))
print('vars', nv, 'clauses', ncl, 'C slots', len(Cs), 'A slots', len(As))

