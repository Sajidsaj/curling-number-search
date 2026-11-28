#!/bin/bash
# Full Lean-verified check of a(M) (number of rotten strings of length M), in parallel.
# Needs in the current directory:
#   curling_rot : Lean-compiled binary  (cat Curling.lean CurlingMainRot.lean > ExeRot.lean;
#                                         lean --c=exerot.c ExeRot.lean; leanc -O2 -o curling_rot exerot.c)
#   rot_each    : C++ per-chunk reference (g++ -O2 -o rot_each rot_each.cpp) 
#                 (rot_each.cpp is self-contained)
# Usage: ./verify_parallel.sh M [d=12] [jobs=nproc] [group=16]
M=$1; d=${2:-12}; J=${3:-$(nproc)}; G=${4:-16}
N=$((1<<d))
echo "M=$M d=$d chunks=$N jobs=$J"
seq 0 $G $((N-1)) | xargs -P "$J" -I{} sh -c 'a={}; b=$((a+'$G')); [ $b -gt '$N' ] && b='$N'; ./curling_rot rotchunk '$M' '$d' $a $b' | sort -n > lean_$M.txt
./rot_each $M $d 0 $N | sort -n > cpp_$M.txt
if cmp -s lean_$M.txt cpp_$M.txt; then echo "per-chunk results IDENTICAL (Lean-verified == C++)"; else echo "MISMATCH"; diff lean_$M.txt cpp_$M.txt | head; fi
awk '{r+=$2; d+=$3; c++} END {print "Lean total: chunks",c," rotten",r," doubly rotten",d}' lean_$M.txt
