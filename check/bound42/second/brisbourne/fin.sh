#!/bin/bash
# fin.sh base pool name units ids : close with proof and replay, then add the clauses really used to the pool
TL=1800 ./close.sh $1 $3 "$4" $5; if [ -s core.$3 ] && grep -q "^$3 .*verified\": true" closed.txt; then flock pool.lock bash -c "cat $2 core.$3 | sort -n -u > $2.new && mv $2.new $2"; fi; rm -f $5
