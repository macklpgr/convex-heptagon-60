"""Reads the signs of a solution and computes chains, ranks and diagrams from them.  usage: python3 control.py
       python3 control.py SOLVER-OUTPUT VARIABLES NEW.json   (VARIABLES: what weight prints with the flag 32)"""
from pathlib import Path
from itertools import combinations
import json,sys
base=Path(__file__).resolve().parent
def decode(raw,mp):
    yes=set()
    for line in raw.read_text().splitlines():
        if line.startswith('v '):yes.update(map(int,line.split()[1:]))
    assert 1 in yes and not {x for x in yes if x and -x in yes}
    E=set();S={}
    for line in mp.read_text().splitlines():
        row=line.split()
        if row[0]=='o':
            x,y,l=map(int,row[1:])
            assert l in yes or -l in yes
            if l in yes:E.add((x,y))
        elif row[0]=='t':
            x,y,z,l=map(int,row[1:])
            assert l in yes or -l in yes
            S[x,y,z]='+' if l in yes else '-'
        else:
            assert row[0].startswith('x=')
            m=int(row[0][2:])
    n=m+4
    order=sorted(range(n),key=lambda i:sum((u,i) in E for u in range(n)))
    assert E==set(combinations(order,2))
    assert order[m:]==list(range(m,n))
    return dict(prefix=m,order=order,signs=''.join(S[tuple(sorted(t))] for t in combinations(order,3)))
def check(d,report=True):
    m=d['prefix'];n=m+4
    t=range(n)
    S=dict(zip(combinations(t,3),d['signs'],strict=True))
    assert all(s in '+-'for s in S.values())
    for z in combinations(t,4):
        patt=[S[r]for r in combinations(z,3)]
        assert sum(a!=b for a,b in zip(patt,patt[1:]))<=1
    assert all(S[q]=='+' for q in combinations(range(m-1,n),3))
    seen={}
    for k in (4,5,6):
        for q in combinations(t,k):
            s=S[q[:3]]
            if all(S[q[i:i+3]]==s for i in range(1,k-2)):
                assert k!=6
                a,b=q[0],q[-1]
                h='-' if s=='+' else '+'
                assert seen.get((a,b,h),0)+k<9
                seen[a,b,s]=k
    D={};labels=[]
    for j in range(m):
        c=[0]*4
        for i in range(j):
            D[i,j]=tuple(1+max((D[a,i][k]for a in range(i) if S[a,i,j]==s),default=0)for k,s in enumerate('+-'))
            v,w=D[i,j]
            for r in range(v):c[r]=max(c[r],w)
        labels.append(''.join(map(str,c)))
    assert len(set(labels))==m
    assert all(x[0]!='4' or x[-1]=='0' for x in labels)
    A=sum(x[-1]=='0'for x in labels)
    C=sum(x[0]!='4'for x in labels)
    u=sum(x[0]!='4'and x[-1]=='0'for x in labels)
    assert C<=23 and A<=25
    if report:print('n',n,'prefix',m,'A',A,'C',C,'weight',A+C,'short',u,labels)
    return labels
if __name__=='__main__':
    if len(sys.argv)==4:
        raw,mp,dst=map(Path,sys.argv[1:])
        d=decode(raw,mp)
        labels=check(d)
        d['labels']=labels
        dst.write_text(json.dumps(d)+'\n')
    else:
        d=json.loads((base/'control.json').read_text())
        assert check(d)==d['labels']
