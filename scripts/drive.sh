#!/bin/bash
# usage: drive.sh n d [seconds] [chunks_per_invocation]
n=$1; d=$2; T=${3:-250}; K=${4:-48}
cd "$(dirname "$0")"
st=state_${n}_${d}.txt; out=res_${n}_${d}.txt
[ -f $st ] || echo 0 > $st
[ -f $out ] || : > $out
total=$((1<<d)); start=$(date +%s)
while true; do
  i=$(cat $st)
  if [ $i -ge $total ]; then echo "DONE n=$n d=$d ($total chunks)"; break; fi
  now=$(date +%s)
  if [ $((now-start)) -gt $T ]; then echo "paused at chunk $i / $total"; break; fi
  j=$((i+K)); [ $j -gt $total ] && j=$total
  ./curling_chunk chunk $n $d $i $j > tmp_$n.txt && cat tmp_$n.txt >> $out && echo $j > $st
done
