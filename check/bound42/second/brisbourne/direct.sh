#!/bin/bash
# direct.sh LIST BASE POOL K : pool clauses + units straight to a proof run (no trial solve). If the pool is satisfiable for the piece, lazy grows it.
while read -r n U; do ( set -C; : > claim/$n ) 2>/dev/null || continue
 id=D$4.$n.ids; { echo 1; cat $3; } | sort -n -u > $id
 ./fin.sh $2 $3 $n "$U " $id
 if tail -200 closed.txt | grep -q "^$n s SATIS"; then rm -f claim/$n; echo "$n $U" | CAP=2000 ./lazy $2.cnf $3 L$4 900 >> lazy.log 2>&1; fi
done < $1
