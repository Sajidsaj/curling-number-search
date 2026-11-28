# Further results (curling numbers over {2,3})

## 1. Conjecture 22 - how far the "obstruction" was pushed (NOT a proof)
Reduction chain (all but the last step proved, see Curling.lean):
  doubly rotten S  =>  S has steps r, r' that are "one-short" with missing characters 2 and 3
  (`rot_imp_dang`, Lean)  =>  contradicts  *Unique missing character*  (`no_doubly_rotten_of_unique`, Lean).
Structure of a one-short step S_r (period p minimal, k = cn(S_r) >= 2): S_r = X^{k+1} minus its last char,
and prefixing the missing char c = X[p-1] gives a (k+1)-fold power.
Paper-and-pencil (not machine-checked) analysis of a later one-short step V = S_{r'} with minimal period q:
  * q < p is impossible; if q <= |S_r| and p+q-gcd(p,q) <= |S_r| then Fine-Wilf + primitivity give q = p,
    hence the same missing character.
  * Unresolved cases: (1b) pk+gcd <= q <= pk+p-1 with p not dividing q, and (2) q > |S_r|.
    These need the actual dynamics of the appended curling numbers.
Computer evidence for the missing step "q = p" (period persistence): starting from EVERY one-short state
X^{k+1}-minus-last (X primitive; binary p<=14,k<=8; 3 letters p<=9,k<=6; 4 letters p<=7,k<=5; ~4.3e5 states) a later
one-short step occurs only in a tiny "self-completing" family (e.g. X=32,k=2 ; X=332,k=2 ; X=5554,k=4) and ALWAYS
has the same period and the same missing character. No counterexample (fwd.cpp).

## 2. Number of strings attaining the maximal tail, t(n, Omega(n))  (counter validated vs brute force n<=22)
| n | Omega(n) | #strings with tail Omega(n) |
|---|---|---|
| 31..35 | 120 | 568, 1144, 2288, 4592, 9184 |
| 36..40 | 120 | 18399, 36798, 73661, 147321, 294770 |
| 41..43 | 120 | 589541, 1179336, 2358670 |
| 44..47 | 120 | 4717853, 9435704, 18872432, 37744865 |
| 48 | 131 | 1 |
| 49 | 131 | 1  (the string 3 + record string of length 48) |
| 50 | 131 | 2 |
Plateau counts roughly double with each added character (both prefixes stay neutral); at the new record n = 48 the
maximal string is unique, and still unique at n = 49. Not checked against OEIS A217209 (values for n <= 48 should
be compared; n = 49, 50 may be new).

Files: fwd.cpp, collapse_count.cpp, count_chunk.cpp, cc.py (chunked driver), structure_random_test.cpp.

## 3. Comparison with existing OEIS / paper values (full tail distribution t(n,i), tdist.cpp)
* Rows n = 1..9 of A217209: identical to the OEIS data (including the last entries 2,1 and 2,3,1,1).
* Row n = 22: first 18 entries identical to Table 11 of Chaffin-Linderman-Sloane-Wilks; last entries 282, 8, 1.
* Second column (strings with tail length 1) for n = 1..32: identical to A217210 (all 32 terms).
* Every row sums to 2^n (checked for n = 1..9, 22, 49, 50).
* NEW rows (A217209 currently has rows 1..48): row 49 (Omega = 131; tail 131: 1 string, tail 130: 1 string) and
  row 50 (Omega = 131; tail 131: 2, tail 130: 1, tail 129: 1); in A217209 numbering k = tail + 1: T(49,132)=1, T(49,131)=1; T(50,132)=2, T(50,131)=1, T(50,130)=1; see A217209_new_rows_49_50.txt.
  Rows 33..48 could not be compared (b-file not accessible here).

## 4. Obstruction for Conjecture 22, case (1b) - computer search (case1b3.cpp)
For every one-short state U (binary p<=14,k<=8; 3 letters p<=9,k<=6; 4 letters p<=7,k<=5) and every candidate later
period q (q <= |U|, p not dividing q, U q-periodic) the real curling dynamics was run and compared with the
q-periodic continuation. ~7.4e5 candidate pairs: NONE reaches a genuine later one-short state. But the dynamics can
mimic the periodic continuation for up to 22 consecutive steps before breaking, so a proof cannot rely on the first
few steps; it must track the long self-referential dynamics. Case (2) (q > |U|) was not searched.
Conclusion: the obstruction is NOT removed; Conjecture 22 remains open.
