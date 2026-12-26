# units.py map missing(comma) lo_eq_hi(0/1): units of a piece, from the rule of the cut
import sys
occ={}
for l in open(sys.argv[1]):
    t=l.split()
    if t[0]=='occ': occ[t[2]]=int(t[1])
L=sorted([a for a in occ if a[0]<'4' and a[3]=='0'],key=lambda s:(sum(map(int,s)),s));assert len(L)==20 and L[:2]==['0000','1000']
L=L[2:];m=sys.argv[2].split(',');assert all(x in L for x in m);last=max(L.index(x) for x in m);allf=sys.argv[3]=='1'
print(*[(-occ[l] if l in m else occ[l]) for i,l in enumerate(L) if i<=last or allf])
