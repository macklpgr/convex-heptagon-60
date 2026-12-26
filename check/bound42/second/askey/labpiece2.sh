#!/bin/bash
# labpiece2.sh K LIMIT : piece K of my 17+17 label formula with a text LRAT proof replayed by es7.py; result in r6/uzp/C/K.res
cd /PATH
k=$1; lim=$2; d=r6/uzp/C
python3 -I labmk.py $k $d/$k.cnf
s=$(date +%s)
r=$(timeout $lim tools/cadical/build/cadical -q --lrat --no-binary $d/$k.cnf $d/$k.lrat | head -n 1)
t=$(( $(date +%s) - s ))
if [ "$r" = "s UNSATISFIABLE" ]; then j=$(python3 -I es7.py replay $d/$k.cnf $d/$k.lrat); else j="cnf_sha256 $(sha256sum $d/$k.cnf | cut -c1-64)"; fi
if [ "$r" = "s SATISFIABLE" ]; then cp $d/$k.cnf $d/$k.SAT.cnf; fi
echo "$k $(awk -v k=$k '$1==k {print $2}' r6/uzp/pieces.txt) | $r | $t s | $j" > $d/$k.res
rm -f $d/$k.cnf $d/$k.lrat

