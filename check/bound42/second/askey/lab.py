#!/usr/bin/env python3
# lab.py U Z OUT [PLANT bitsfile]  -- own label formula for the first family for the bound 42 (written from the mathematics, not from uz.cpp).
# Class: ordered points with signs (true = cup), four-point rule, no 6-cup, no 6-cap, no convex 7-gon.
# The set is U + Z: a U point ends no 5-chain and is named by its END label, a Z point starts none and is named by its START label.
# Label of a U point v: the down-set of the pairs (a,b), a = edges of the longest cap ending with edge uv, b = same for cups, over u < v.
# Stored as heights h[a], a = 1..3: the largest b with (a,b) in the label.  20 labels each side, slots 0..19 = U, 20..39 = Z.
# Exactly U of the U slots and Z of the Z slots are used.  Output: DIMACS, plus OUT.map with the occ variables.
import sys, itertools as it
NU, NZ, OUT = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
LAB = sorted([(a, b, c) for a in range(4) for b in range(a + 1) for c in range(b + 1)], key=lambda l: (sum(l), l))
M = 40
def sub(s, t): return all(x <= y for x, y in zip(s, t))
nv = 0
def new():
    global nv; nv += 1; return nv
occ = [new() for _ in range(M)]
# order: bf[s][t] = both used and s before t.  Impossible orders are left out (None).
def possible(s, t):
    if s == t: return False
    if s < 20 and t < 20 and sub(LAB[t], LAB[s]): return False        # u < v both U: label(v) is not inside label(u)
    if s >= 20 and t >= 20 and sub(LAB[s - 20], LAB[t - 20]): return False  # u < v both Z: label(u) is not inside label(v)
    if t < 20 and sum(LAB[t]) == 0: return False                      # empty end label: nothing before it
    if s >= 20 and sum(LAB[s - 20]) == 0: return False                # empty start label: nothing after it
    return True
bf = [[new() if possible(s, t) else None for t in range(M)] for s in range(M)]
f = open(OUT, 'w'); f.write('p cnf %12d %12d\n' % (0, 0)); ncl = 0
buf = []
def add(*c):
    global ncl
    buf.append(' '.join(map(str, c)) + ' 0\n'); ncl += 1
    if len(buf) >= 200000: f.write(''.join(buf)); buf.clear()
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
# signs: one variable per unordered triple; TP[(x,y,z)] = x<y<z and cup, TN = x<y<z and cap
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
# ranks: ri[c][(s,t)][k], k = 2..4: the longest c-chain ENDING with edge st has at least k edges; ro: STARTING with edge st.  k = 1 is bf.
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
        add(-t, -a[4]); add(-t, -p[4])                                  # no chain of 5 edges (6 points)
        for k in range(1, 5):
            if 5 - k <= 4: add(-t, -a[k], -p[5 - k])                    # k edges into xy, turn, 5-k edges out of yz: 5 edges
        for k in range(1, 4):                                           # exactness: rank k+1 needs a witness
            w = new(); add(-w, t); add(-w, a[k]); wit_i.setdefault((y, z, k + 1), []).append(w)
            w = new(); add(-w, t); add(-w, p[k]); wit_o.setdefault((x, y, k + 1), []).append(w)
    for (s, t) in ri[c]:
        for k in range(2, 5):
            add(*([-ri[c][(s, t)][k]] + wit_i.get((s, t, k), [])))
            add(*([-ro[c][(s, t)][k]] + wit_o.get((s, t, k), [])))
# labels.  rank pair of an edge: (cap edges, cup edges) = (colour 1, colour 0)
for l in range(M):
    side = 0 if l < 20 else 1; h = LAB[l % 20] + (0,)
    R = ri if side == 0 else ro
    edges = [((o, l) if side == 0 else (l, o)) for o in range(M) if o != l and bf[(o if side == 0 else l)][(l if side == 0 else o)]]
    for e in edges:
        for a in range(1, 5):                                           # pair (a, h[a]+1) is outside the label
            if h[a - 1] + 1 <= 4: add(-R[1][e][a], -R[0][e][h[a - 1] + 1])
    for a in range(1, 4):                                               # corners are reached
        b = h[a - 1]
        if b == 0 or (a < 3 and h[a] == b): continue
        cl = [-occ[l]]
        for e in edges:
            w = new(); add(-w, R[1][e][a]); add(-w, R[0][e][b]); cl.append(w)
        add(*cl)
# four-point rule on ordered quadruples
for x, y, z, w in it.permutations(range(M), 4):
    tr = [(x, y, z), (x, y, w), (x, z, w), (y, z, w)]
    if any(t not in TP for t in tr): continue
    for i, j, k in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)):
        add(-TP[tr[i]], -TN[tr[j]], -TP[tr[k]]); add(-TN[tr[i]], -TP[tr[j]], -TN[tr[k]])
# no convex heptagon: no 5-cup with a 4-cap on common ends, no 4-cup with a 5-cap.  E4[c][(x,z,w)]: a c-chain of 4 points from x ending with edge zw.
E4 = [dict(), dict()]; E5 = [dict(), dict()]; P4 = [dict(), dict()]; P5 = [dict(), dict()]
def get(d, key):
    if key not in d: d[key] = new()
    return d[key]
for c in range(2):
    T = TT[c]
    for (x, y, z), t in T.items():
        for w in range(M):
            if w in (x, y, z) or (y, z, w) not in T or not bf[x][w] or (x, z, w) not in T: continue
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
# counts: exactly NU of the U slots, exactly NZ of the Z slots (sequential counters)
def exactly(lits, k):
    n = len(lits); prev = None
    for i in range(n):
        cur = [new() for _ in range(k + 1)]                             # cur[j] = at least j+1 of lits[0..i]
        for j in range(k + 1):
            add(-lits[i], cur[0]) if j == 0 else None
            if prev:
                add(-prev[j], cur[j])
                if j > 0: add(-lits[i], -prev[j - 1], cur[j])
            # converse
            cl = [-cur[j]]
            if prev: cl.append(prev[j])
            if j == 0: cl.append(lits[i])
            elif prev:
                w = new(); add(-w, lits[i]); add(-w, prev[j - 1]); cl.append(w)
            add(*cl)
        prev = cur
    add(prev[k - 1]) if k > 0 else None
    add(-prev[k])
exactly(occ[:20], NU); exactly(occ[20:], NZ)
f.write(''.join(buf)); f.seek(0); f.write('p cnf %12d %12d\n' % (nv, ncl)); f.close()
with open(OUT + '.map', 'w') as m:
    for i in range(M): m.write('occ %d %d %s\n' % (occ[i], i, ''.join(map(str, LAB[i % 20]))))
    for s in range(M):
        for t in range(M):
            if bf[s][t]: m.write('bf %d %d %d\n' % (bf[s][t], s, t))
    for (x, y, z), g in sg.items(): m.write('sg %d %d %d %d\n' % (g, x, y, z))
print('vars', nv, 'clauses', ncl)

