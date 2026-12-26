#!/usr/bin/env python3
# k42full.py POS... (whole uncut formula instead of the clause list)
# k42.py POS... : replay of pieces for the bound 42 by the positions of sample.py, with a list of clauses.
# Inputs: small43 / small44 = the clauses of the uncut formulas selected by the list, as extracted by a second system of the same author from the
# formulas its own generator writes (byte-identical to the uncut formulas of term44.cpp).  A subset of the clauses plus the piece's units being
# unsatisfiable proves the piece.  Solver: CaDiCaL with a text LRAT proof; replay: es7.py.  No program of another author's system is run.
import random, sys, subprocess as sp, itertools as it, hashlib, time, os, json
D = '/PATH/'; R = '/PATH/r6/k42full/'
slots = [p for p in it.product(range(5), repeat=4) if list(p) == sorted(p, reverse=True) and (p[0] < 4 or not p[-1])]
slots.sort(key=lambda p: (sum(p), p))
U = [j for j, p in enumerate(slots, 2) if max(p) < 4 and not p[-1]]
name = dict((j, ''.join(map(str, p))) for j, p in enumerate(slots, 2))
jobs = [(47 - n, c) for n in (4, 3, 2) for c in it.combinations(U[2:], n)]
random.Random(20261225).shuffle(jobs)
assert len(jobs) == 4029
NV = dict([(43, 148496), (44, 148513)])
for i in map(int, sys.argv[1:]):
    res = R + '%d.res' % i
    if os.path.exists(res): continue
    w, c = jobs[i]
    if w == 45: continue
    units = [2, 3] + [(-x if x in c else x) for x in U[:1:-1] if w == 44 or x >= min(c)]
    body = open(D + 'base%d' % w, 'rb').read(); hd, body = body.split(b'\n', 1); NCL = int(hd.split()[3])
    cnf = R + '%d.cnf' % i; prf = R + '%d.lrat' % i
    with open(cnf, 'wb') as o:
        o.write(('p cnf %d %d\n' % (NV[w], NCL + len(units))).encode()); o.write(body); o.write(''.join('%d 0\n' % x for x in units).encode())
    t = time.time()
    rc = sp.run(['/PATH/tools/cadical/build/cadical', '-q', '-n', '--seed=0', '-t', '20000', '--lrat', '--no-binary', cnf, prf], stdout=sp.DEVNULL).returncode
    ts = round(time.time() - t)
    miss = '-'.join(name[x] for x in c)
    if rc == 20:
        j = sp.run(['python3', '-I', '/PATH/es7.py', 'replay', cnf, prf], capture_output=True, text=True).stdout.strip()
        line = '%d %d %s | UNSAT %d s | %s' % (i, w, miss, ts, j)
    else:
        line = '%d %d %s | rc=%d %d s | cnf_sha256 %s' % (i, w, miss, rc, ts, hashlib.sha256(open(cnf, 'rb').read()).hexdigest())
    open(res, 'w').write(line + '\n')
    for f in (cnf, prf):
        if os.path.exists(f): os.remove(f)

