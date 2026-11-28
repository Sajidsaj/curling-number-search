# Rotten sequences (curling number, alphabet {2,3}) - new terms

Definition (Chaffin-Linderman-Sloane-Wilks): a string S is *rotten* if prefixing 2 or 3 gives a
strictly smaller tail length; *doubly rotten* if both prefixes do. OEIS A216950 counts rotten strings.

Key lemma (paper proof, same idea as Lemma B in Curling.lean): if a suffix T of S has a neutral
next character for budget (|S|+1-|T|), then S and 2S, 3S all have tail length tau(T), so S is not
rotten. Hence rotten strings of length M can only occur at the budget-1 nodes of the prefix-collapse
search tree for length M+1, which costs the same as computing Omega(M+1).

| n | rotten (A216950) | doubly rotten |
|---|---|---|
| 1..38 | match OEIS exactly | 0 |
| 39 | 2438 | 0 |
| 40 | 3544 | 0 |
| 41 | 7387 | 0 |
| 42 | 4212 | 0 |
| 43 | 8459 | 0 |
| 44 | 14367 | 0 |
| 45 | 7451 | 0 |
| 46 | 15386 | 0 |
| 47 | 31290 | 0 |
| 48 | 13986 | 0 |
| 49 | 28970 | 0 |

Checks: all 38 known OEIS terms reproduced; chunk splits with different d give identical totals.
Not verified in Lean: the rotten-specific argument and the C++ code (rotten.cpp, rotten_chunk.cpp).

## Verification status (added)

1. **Lean-verified algorithm.** `Curling.lean` proves (no `sorry`, standard axioms only):
   `rotSearch_spec`, `rotTop_spec`, `rotChunks_spec` - the counting algorithm returns exactly the
   number of rotten / doubly rotten strings (uses `tail_neutral_B`).
2. **Lean-compiled binary** (`CurlingMainRot.lean`, driver `drive_rot.sh`) reproduced:
   all known OEIS terms n = 1..38, and the NEW terms a(39)=2438, a(40)=3544, a(41)=7387,
   a(42)=4212, a(43)=8459 - every one of the 4096 chunks identical to the C++ program.
   (Trust: Lean compiler/runtime; runs were chunked, totals added by awk.)
3. **Independent naive brute force** (`bf_independent_bruteforce.cpp`, no pruning, no lemma):
   47 sampled suffix classes (2^18 prefixes each) at n = 44 and n = 49, including classes containing
   rotten strings: all identical to the tree algorithm (28 rotten strings re-found).
4. **Not Lean-verified:** a(44)..a(49) (C++ only, plus the brute-force samples above).

## Update: a(44)..a(49), PARI, and Conjecture 22

* **Lean-compiled verified binary, sampled chunks (a(44)..a(49)):** for each M in 44..49, 60 random chunks
  (40 containing rotten strings, 20 without) were recomputed with the verified algorithm and compared
  with the C++ per-chunk results: 360/360 identical, 1382 rotten strings seen by Lean.
  Full Lean runs (all 4096 chunks) exist only for M <= 43 (see above). a(44)..a(49) are therefore
  NOT completely Lean-verified (that would take roughly 6 more hours of Lean time).
* **PARI/GP (independent implementation, `rot_pari.gp`):** brute force for M = 1..16 matches OEIS
  A216950 exactly; 16 sampled classes (2^13-2^14 prefixes each) at M = 44 and M = 49, all identical
  to the tree algorithm.
* **Conjecture 22 (no doubly rotten strings): NOT proved.** Evidence: none for length <= 49.
  New structural observation: for every string of length <= 43 no two prefixes (2 and 3) can both change
  the curling trajectory ("both_dangerous = 0"), and in 8.5 million long structured random strings
  (`structure_random_test.cpp`) several steps can be one-short (~0.1%), but never with two different
  missing characters. `Curling.lean` proves the reduction
  `UniqueDangerousChar -> no doubly rotten strings` (`no_doubly_rotten_of_unique`); the hypothesis itself
  is an open conjecture.

## Final status of the three open items

1. **Lean verification of a(44)..a(49).** a(44) = 14367 is now FULLY Lean-verified (all 4096 chunks,
   identical to C++). a(45)..a(49) are Lean-verified on 60 random chunks each (see above) but not completely:
   single-core Lean time is roughly 28 / 35 / 60 / 75 / 120 minutes for M = 45 / 46 / 47 / 48 / 49
   (~5.3 core-hours in total). `verify_parallel.sh M` runs a complete Lean-verified check in parallel
   (about 20 minutes on 16 cores) and compares every chunk with the C++ results. Tested here on M = 34.
2. **PARI/GP.** Independent GP implementation (`rot_pari.gp`): full brute force for M = 1..20 matches OEIS A216950
   (a(17..20) = 40, 35, 58, 69), plus 16 sampled classes at M = 44 and 49.
3. **Conjecture 22.** Not proved. What exists: (a) exhaustive evidence up to length 49 (no doubly rotten),
   (b) Lean proof of the reduction `UniqueDangerousChar -> no doubly rotten` (`no_doubly_rotten_of_unique`),
   (c) observation: strings with several "one-short" trajectory steps exist (e.g. 32323, 33233233) but all of them
   repeat the same period and the same missing character; no counterexample to UniqueDangerousChar was found
   in all strings of length <= 43 and 8.5 million long structured strings. A proof needs a Fine-Wilf-type case
   analysis (periods p, q of a prefix and of the whole later string) plus control of the appended curling numbers;
   the case where the later period exceeds the earlier string length is not resolved.
