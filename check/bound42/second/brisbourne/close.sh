#!/bin/bash
# close.sh base name "units" idsfile : small formula from clause numbers, solve with proof, replay with es7.py, keep the numbers really used
CAD=${CADICAL:-cadical}; b=$1; n=$2; U=$3; I=$4; V=$(head -1 $b.cnf | awk '{print $3}'); M=$(head -1 $b.cnf | awk '{print $4}')
sort -n -u $I > z$n.i; python3 sub2.py $b $n $V $U; s=$SECONDS
r=$(timeout ${TL:-1800} $CAD -q -n --seed=17 --unsat --lrat --no-binary z$n.cnf z$n.lrat | grep '^s'); t=$((SECONDS-s))
if [ "$r" = "s UNSATISFIABLE" ]; then J=$(python3 ${ES7:-es7.py} replay z$n.cnf z$n.lrat | tail -1); K=$(wc -l < z$n.i); tac z$n.lrat | ./used $(head -1 z$n.cnf | awk '{print $4}') 2>/dev/null | awk 'NR==FNR{a[NR]=$1;next} $1 in a{print a[$1]}' z$n.i - > core.$n; echo "$n $r ${t}s clauses $K core $(wc -l < core.$n) $J" >> closed.txt; else echo "$n ${r:-none} ${t}s" >> closed.txt; fi
rm -f z$n.*
