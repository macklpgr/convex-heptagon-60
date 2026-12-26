# random sample of the 4,047 pieces of weight 43 to 46, from the rule of the cut (not from the ledger). seed 20261225
import random,itertools
L=sorted([f"{a}{b}{c}0" for a in range(4) for b in range(a+1) for c in range(b+1)],key=lambda s:(sum(map(int,s)),s));assert len(L)==20
L=[l for l in L if l not in('0000','1000')]
P=[(43,0,16,m) for m in itertools.combinations(L,4)]+[(44,17,17,m) for m in itertools.combinations(L,3)]+[(45,18,18,m) for m in itertools.combinations(L,2)]
assert len(P)==3060+816+153
random.Random(20261225).shuffle(P)
for i,(W,a,b,m) in enumerate(P[:600]): print(f"s{i}_{W}_{'-'.join(m)} ./w43 OUT {','.join(m)} {W} 23 25 0 {a} {b}")
