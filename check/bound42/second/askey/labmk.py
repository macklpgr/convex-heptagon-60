#!/usr/bin/env python3
# labmk.py K OUT : write piece K of the 17+17 label formula (base r6/uzp/lab_17_17.cnf + 20 units on the U slots)
import sys
k = int(sys.argv[1]); B = '/PATH/r6/uzp/'
L = sorted([(a, b, c) for a in range(4) for b in range(a + 1) for c in range(b + 1)], key=lambda l: (sum(l), l))
line = [l.split() for l in open(B + 'pieces.txt') if l.split()[0] == str(k)][0]
miss = set(tuple(int(x) for x in m.split('.')[:3]) for m in line[1].split(';'))
occ = dict()
for l in open(B + 'lab_17_17.cnf.map'):
    p = l.split()
    if p[0] == 'occ': occ[int(p[2])] = int(p[1])
units = [(-occ[i] if L[i] in miss else occ[i]) for i in range(20)]
src = open(B + 'lab_17_17.cnf'); h = src.readline().split()
with open(sys.argv[2], 'w') as o:
    o.write('p cnf %s %d\n' % (h[2], int(h[3]) + 20))
    for l in src: o.write(l)
    for u in units: o.write('%d 0\n' % u)

