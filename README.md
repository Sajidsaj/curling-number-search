# Curling number search over {2,3}: rotten strings, Ω(n) for n ≥ 49, and a Lean-verified search

[![DOI](https://zenodo.org/badge/github/1475495635.svg)](https://doi.org/10.5281/zenodo.24626343)

Code, data and a Lean 4 formalization accompanying new computations on the *Curling Number Conjecture*
(Gijswijt; Chaffin, Linderman, Sloane, Wilks, "On Curling Numbers of Integer Sequences", J. Integer Seq. 16 (2013)).

> **Status:** unrefereed computational results. Nothing here proves the Curling Number Conjecture or
> "Conjecture 22" (no doubly rotten sequences); both remain open.

## Results

| Item | Result | Verification |
|---|---|---|
| Ω(n) = A217208(n) | Ω(48..52) = 131, found by an exhaustive search that does not use the (unproved) pruning assumptions used for the published n ≥ 49 values | n = 49: every one of the 16384 chunks recomputed by a binary compiled from the Lean-verified algorithm, identical to C++. n = 48, 50, 51, 52: C++ only |
| Rotten strings, A216950 | a(39..49) = 2438, 3544, 7387, 4212, 8459, 14367, 7451, 15386, 31290, 13986, 28970 | all 38 known terms reproduced; a(39..44) fully Lean-verified (all 4096 chunks); a(45..49): C++ plus 60 random Lean-verified chunks each, brute-force/PARI sampling |
| Doubly rotten strings | none of length ≤ 49 | same as above |
| A217209 (tail-length distribution) | new rows n = 49, 50 (`data/A217209_new_rows_49_50.txt`; entry i = number of strings with tail length i, i.e. OEIS column k = i + 1) | rows 1–9, n = 22 (paper Table 11) and A217210 for n ≤ 32 reproduced exactly; row sums = 2^n |
| Number of strings with maximal tail (tail-length indexing; OEIS column k = tail + 1) | tail 131: 1 string for n = 48, 1 for n = 49, 2 for n = 50 (OEIS: T(49,132) = 1, T(50,132) = 2) | C++ |

## Layout
* `lean/Curling.lean` – Lean 4 (v4.24.0, no Mathlib): lemmas on curling numbers, the prefix-collapse search and its
  completeness theorem, fast array implementation proved equivalent, rotten-string counting theorems
  (`rotTop_spec`, `rotChunks_spec`), reduction `UniqueDangerousChar → no doubly rotten strings`.
  `CurlingMain.lean`, `CurlingMainRot.lean`: `main` programs to compile native binaries.
* `cpp/` – optimized C++ programs (search, counters, brute force, experiments). `collapse3.cpp` computes Ω(n);
  `rotten*.cpp` rotten counts; `tdist.cpp` full tail distributions; `bf_independent_bruteforce.cpp` naive check.
* `pari/rot_pari.gp` – independent PARI/GP brute force (matches A216950 for n ≤ 20).
* `scripts/` – chunk drivers (`drive*.sh`), parallel verifier (`verify_parallel.sh`), helpers.
* `docs/` – detailed notes (`rotten_results.md`, `more_results.md`).

## Reproduce
```
g++ -O2 -o collapse3 cpp/collapse3.cpp && ./collapse3 40 48        # Omega(n): n = 48 takes ~2.5 min
g++ -O2 -o rotten cpp/rotten.cpp && ./rotten 30 44                  # rotten / doubly rotten counts
lean lean/Curling.lean                                              # ~90 s, checks all proofs (Lean 4.24.0)
cat lean/Curling.lean lean/CurlingMainRot.lean > ExeRot.lean
lean --c=exerot.c ExeRot.lean && leanc -O2 -o curling_rot exerot.c   # verified native binary
./curling_rot rot 1 30
```
Full Lean-verified check of a(M) in parallel (needs `curling_rot` and `rot_each` in the current directory):
`scripts/verify_parallel.sh 45` (about 28 core-minutes for M = 45, ~2 core-hours for M = 49).

## Trust and limitations
* The Lean proofs establish that the search algorithm is correct (soundness of the pruning, completeness of the tree,
  equivalence of the fast implementation, correctness of the rotten-string counter). Large runs additionally trust the
  Lean compiler/runtime, and `native_decide` instances (`omega_14`, `omega_22`, `terminates_upto_22`) use the
  `Lean.ofReduceBool` axiom.
* The C++ programs are **not** formally verified; they were checked against the verified binary (identical results on
  millions of nodes/chunks) and against independent brute force.
* The step "every later one-short step of a trajectory has the same period" (needed for Conjecture 22) is **not** proved.
