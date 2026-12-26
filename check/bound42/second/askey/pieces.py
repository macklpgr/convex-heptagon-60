# pieces.py -- the 622 pieces of the first family: three unused U labels, one triple per orbit of the colour exchange
import itertools as it
L=[(a,b,c) for a in range(4) for b in range(a+1) for c in range(b+1)]
L.sort(key=lambda l:(sum(l),l))
tr=lambda l: tuple(sum(h>=b for h in l) for b in (1,2,3))
f=lambda l: '.'.join(map(str,l))+'.0'
out=open('pieces.txt','w'); n=0
for M in it.combinations(range(20),3):
    T=tuple(sorted(L.index(tr(L[i])) for i in M))
    if T<M: continue
    miss=';'.join(f(L[i]) for i in M); used=';'.join(f(L[i]) for i in range(20) if i not in M)
    out.write('%d %s %s\n'%(n,miss,used)); n+=1
