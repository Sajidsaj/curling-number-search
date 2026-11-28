#!/bin/bash
# usage: drive_rot.sh M d [seconds] [chunks_per_invocation]
M=$1; d=$2; T=${3:-200}; K=${4:-32}
cd "$(dirname "$0")"
st=rstate_${M}_${d}.txt; out=rres_${M}_${d}.txt
[ -f $st ] || echo 0 > $st
[ -f $out ] || : > $out
total=$((1<<d)); start=$(date +%s)
while true; do
  i=$(cat $st)
  if [ $i -ge $total ]; then echo "DONE M=$M d=$d ($total chunks)"; break; fi
  now=$(date +%s)
  if [ $((now-start)) -gt $T ]; then echo "paused at chunk $i / $total"; break; fi
  j=$((i+K)); [ $j -gt $total ] && j=$total
  ./curling_rot rotchunk $M $d $i $j > rtmp_$M.txt && cat rtmp_$M.txt >> $out && echo $j > $st
done
