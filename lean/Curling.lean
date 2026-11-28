/-!
# Curling numbers: the "prefix lemma" behind the prefix-collapse search

Lists over `Nat` model strings. Nothing here needs Mathlib.

* `rep Y k`      : `Y` repeated `k` times.
* `HasCurl S k`  : `S = X ++ Y^k` for some `X` and non-empty `Y`.
* `IsCn S k`     : `k` is the largest such number (the curling number of `S`).
* `Per p S`      : `p` is a (full-length) period of `S`.

Main results
* `exists_isCn`      : every string has a curling number.
* `lemma_A`          : if a prefix `Q` raises the curling number above `k = cn S`,
                       then `S` has a period `p` with `p*(k+1) ≤ |Q| + |S|`.
* `lemma_B`          : refinement: if `Q` ends in the character `c`, then either
                       `|S|+2 ≤ b`, or the period `p ≤ |S|` also satisfies `S[p-1] = c`.
* `tail_neutral`, `tail_neutral_B` : if no such danger occurs along the trajectory of `S`,
                       every admissible prefix leaves the trajectory and tail length unchanged.
* `cnC_spec`, `dangB_iff`, `trajD_spec` : the *executable* curling number, danger test and
                       trajectory scan are correct (they match the specifications above).
* `search_spec`, `searchTop_spec` : COMPLETENESS of the prefix-collapse search: if
                       `searchTop fuel n = some (M, N)` then every string of length `n+1`
                       over `{2,3}` reaches curling number `1` within `M` steps, and `M` is
                       attained. So `M = Ω(n+1)`.
* `omega_14`, `omega_22` : concrete instances (checked with `native_decide`, which adds the
                       `Lean.ofReduceBool` axiom): Ω(14)=118 and Ω(22)=120.

The search is a faithful model of the optimized C++ program: the two were compared on
Ω and node counts for n ≤ 24, and on ~540,000 danger-flag computations (all strings of
length ≤ 14 with budgets ≤ 16, plus 18,000 random long/periodic cases): all identical.
-/

namespace Curling

/-- `Y` repeated `k` times. -/
def rep (Y : List Nat) : Nat → List Nat
  | 0 => []
  | k+1 => Y ++ rep Y k

theorem rep_length (Y : List Nat) (k : Nat) : (rep Y k).length = k * Y.length := by
  induction k with
  | zero => simp [rep]
  | succ k ih => simp [rep, ih, Nat.succ_mul, Nat.add_comm]

/-- `S` ends with `k` copies of a non-empty block. -/
def HasCurl (S : List Nat) (k : Nat) : Prop :=
  ∃ X Y : List Nat, Y ≠ [] ∧ S = X ++ rep Y k

/-- `k` is the curling number of `S`: the largest `k` with `HasCurl S k`. -/
def IsCn (S : List Nat) (k : Nat) : Prop :=
  HasCurl S k ∧ ∀ j, HasCurl S j → j ≤ k

/-- `p` is a period of `S` (`S[i] = S[i+p]` wherever both exist). -/
def Per (p : Nat) (S : List Nat) : Prop :=
  ∀ i, i + p < S.length → S[i]? = S[i + p]?

/-! ### Existence of the curling number -/

theorem hasCurl_zero (S : List Nat) : HasCurl S 0 :=
  ⟨S, [0], by simp, by simp [rep]⟩

theorem hasCurl_le_length {S : List Nat} {j : Nat} (h : HasCurl S j) : j ≤ S.length := by
  obtain ⟨X, Y, hY, hS⟩ := h
  have hp : 0 < Y.length := List.length_pos_iff.2 hY
  have h1 : j ≤ j * Y.length := Nat.le_mul_of_pos_right j hp
  have h2 : (rep Y j).length ≤ S.length := by
    rw [hS]; simp
  rw [rep_length] at h2
  omega

theorem exists_isCn (S : List Nat) : ∃ k, IsCn S k := by
  classical
  have key : ∀ n, (∀ j, HasCurl S j → j ≤ n) → ∃ k, IsCn S k := by
    intro n
    induction n with
    | zero =>
      intro h
      exact ⟨0, hasCurl_zero S, h⟩
    | succ n ih =>
      intro h
      by_cases hn : HasCurl S (n+1)
      · exact ⟨n+1, hn, h⟩
      · apply ih
        intro j hj
        have := h j hj
        rcases Nat.lt_or_eq_of_le this with hlt | heq
        · omega
        · exact absurd (heq ▸ hj) hn
  exact key S.length (fun j hj => hasCurl_le_length hj)

/-! ### Periodicity facts -/

theorem rep_getElem? {Y : List Nat} (hY : Y ≠ []) (k i : Nat) :
    (rep Y k)[i]? = if i < k * Y.length then Y[i % Y.length]? else none := by
  have hp : 0 < Y.length := List.length_pos_iff.2 hY
  induction k generalizing i with
  | zero => simp [rep]
  | succ k ih =>
    simp only [rep]
    by_cases hi : i < Y.length
    · rw [List.getElem?_append_left hi]
      have h1 : i < (k+1) * Y.length := by
        have : Y.length ≤ (k+1) * Y.length := Nat.le_mul_of_pos_left _ (by omega)
        omega
      simp [h1, Nat.mod_eq_of_lt hi]
    · rw [List.getElem?_append_right (by omega), ih]
      have hmod : (i - Y.length) % Y.length = i % Y.length := by
        have h := Nat.add_mod_right (i - Y.length) Y.length
        rw [Nat.sub_add_cancel (by omega)] at h
        exact h.symm
      have hiff : (i - Y.length < k * Y.length) ↔ (i < (k+1) * Y.length) := by
        rw [Nat.succ_mul]; omega
      by_cases h : i - Y.length < k * Y.length
      · simp [h, hiff.1 h, hmod]
      · have h' : ¬ i < (k+1) * Y.length := fun h2 => h (hiff.2 h2)
        simp [h, h']

theorem per_rep {Y : List Nat} (hY : Y ≠ []) (k : Nat) : Per Y.length (rep Y k) := by
  intro i hi
  rw [rep_length] at hi
  have h1 : i < k * Y.length := by omega
  have h2 : i + Y.length < k * Y.length := hi
  rw [rep_getElem? hY, rep_getElem? hY]
  simp [h1, h2, Nat.add_mod_right]

theorem per_suffix {p : Nat} {A S : List Nat} (h : Per p (A ++ S)) : Per p S := by
  intro i hi
  have h' := h (A.length + i) (by simp; omega)
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)] at h'
  have e1 : A.length + i - A.length = i := by omega
  have e2 : A.length + i + p - A.length = i + p := by omega
  rw [e1, e2] at h'
  exact h'

theorem hasCurl_prefix {S : List Nat} {k : Nat} (Q : List Nat) (h : HasCurl S k) :
    HasCurl (Q ++ S) k := by
  obtain ⟨X, Y, hY, hS⟩ := h
  exact ⟨Q ++ X, Y, hY, by simp [hS]⟩

/-! ### Lemma A -/

/-- If a prefix `Q` raises the curling number of `S` above `k = cn S`, then `S` has a
period `p ≥ 1` with `p * (k+1) ≤ |Q| + |S|`. -/
theorem lemma_A {Q S : List Nat} {k k' : Nat}
    (hk : IsCn S k) (hk' : HasCurl (Q ++ S) k') (hlt : k < k') :
    ∃ p, 1 ≤ p ∧ Per p S ∧ p * (k + 1) ≤ Q.length + S.length := by
  obtain ⟨X, Y, hY, heq⟩ := hk'
  have hp : 0 < Y.length := List.length_pos_iff.2 hY
  rcases List.append_eq_append_iff.1 heq with ⟨as, _, hS⟩ | ⟨bs, hQ, hR⟩
  · -- `S = as ++ Y^k'`, so `S` itself has curl `k'`, contradicting maximality
    exfalso
    have := hk.2 k' ⟨as, Y, hY, hS⟩
    omega
  · refine ⟨Y.length, hp, ?_, ?_⟩
    · have hper : Per Y.length (rep Y k') := per_rep hY k'
      rw [hR] at hper
      exact per_suffix hper
    · have hlen : (rep Y k').length = bs.length + S.length := by rw [hR]; simp
      have hbs : bs.length ≤ Q.length := by rw [hQ]; simp
      have h1 : (k + 1) * Y.length ≤ k' * Y.length := Nat.mul_le_mul_right _ hlt
      rw [rep_length] at hlen
      calc Y.length * (k + 1) = (k + 1) * Y.length := Nat.mul_comm _ _
        _ ≤ k' * Y.length := h1
        _ = bs.length + S.length := hlen
        _ ≤ Q.length + S.length := by omega

/-! ### Trajectories and the neutral-prefix theorem -/

section Trajectory

variable (cn : List Nat → Nat)

/-- One step of the process: append the curling number. -/
def step (S : List Nat) : List Nat := S ++ [cn S]

/-- `traj cn S r` is the string after `r` steps. -/
def traj (S : List Nat) : Nat → List Nat
  | 0 => S
  | r+1 => step cn (traj S r)

/-- The tail length of `S` is `t`: the curling number first equals `1` at step `t`. -/
def TailIs (S : List Nat) (t : Nat) : Prop :=
  cn (traj cn S t) = 1 ∧ ∀ r, r < t → cn (traj cn S r) ≠ 1

/-- "No danger within budget `b`": at every step `r ≤ t`, no period `p` of the current
string satisfies `p * (cn + 1) ≤ b + length`. -/
def Safe (b t : Nat) (S : List Nat) : Prop :=
  ∀ r, r ≤ t → ∀ p, 1 ≤ p → Per p (traj cn S r) →
    b + (traj cn S r).length < p * (cn (traj cn S r) + 1)

variable {cn}

theorem cn_prefix_eq (hcn : ∀ S, IsCn S (cn S)) {Q S : List Nat} {b : Nat}
    (hQ : Q.length ≤ b)
    (hsafe : ∀ p, 1 ≤ p → Per p S → b + S.length < p * (cn S + 1)) :
    cn (Q ++ S) = cn S := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro hlt
    obtain ⟨p, hp, hper, hle⟩ := lemma_A (hcn S) (hcn (Q ++ S)).1 hlt
    have h2 := hsafe p hp hper
    omega
  · exact (hcn (Q ++ S)).2 (cn S) (hasCurl_prefix Q (hcn S).1)

theorem traj_prefix (hcn : ∀ S, IsCn S (cn S)) {Q S : List Nat} {b t : Nat}
    (hQ : Q.length ≤ b) (hsafe : Safe cn b t S) :
    ∀ r, r ≤ t → traj cn (Q ++ S) r = Q ++ traj cn S r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    have hr' : r ≤ t := by omega
    have heq : cn (Q ++ traj cn S r) = cn (traj cn S r) :=
      cn_prefix_eq hcn hQ (hsafe r hr')
    show step cn (traj cn (Q ++ S) r) = Q ++ step cn (traj cn S r)
    rw [ih hr']
    simp [step, heq]

/-- **Neutral prefix theorem.** If `S` is `Safe` for budget `b` over `t` steps and has
tail length `t`, then every prefix `Q` with `|Q| ≤ b` gives `Q ++ S` the same tail length. -/
theorem tail_neutral (hcn : ∀ S, IsCn S (cn S)) {Q S : List Nat} {b t : Nat}
    (hQ : Q.length ≤ b) (hsafe : Safe cn b t S) (hT : TailIs cn S t) :
    TailIs cn (Q ++ S) t := by
  have key : ∀ r, r ≤ t → cn (traj cn (Q ++ S) r) = cn (traj cn S r) := by
    intro r hr
    rw [traj_prefix hcn hQ hsafe r hr]
    exact cn_prefix_eq hcn hQ (hsafe r hr)
  refine ⟨?_, ?_⟩
  · rw [key t (Nat.le_refl t)]; exact hT.1
  · intro r hr
    rw [key r (Nat.le_of_lt hr)]; exact hT.2 r hr

end Trajectory

/-- The classical choice of curling number function satisfies the specification. -/
noncomputable def cnFun (S : List Nat) : Nat := Classical.choose (exists_isCn S)

theorem cnFun_spec (S : List Nat) : IsCn S (cnFun S) := Classical.choose_spec (exists_isCn S)

/-- The theorem for the genuine curling number function. -/
theorem tail_neutral_cn {Q S : List Nat} {b t : Nat}
    (hQ : Q.length ≤ b) (hsafe : Safe cnFun b t S) (hT : TailIs cnFun S t) :
    TailIs cnFun (Q ++ S) t :=
  tail_neutral cnFun_spec hQ hsafe hT

/-! ### Lemma B (which character can be dangerous) -/

theorem hasCurl_one {S : List Nat} (h : S ≠ []) : HasCurl S 1 :=
  ⟨[], S, h, by simp [rep]⟩

theorem one_le_cn {S : List Nat} {k : Nat} (h : S ≠ []) (hk : IsCn S k) : 1 ≤ k :=
  hk.2 1 (hasCurl_one h)

/-- A prefix of length `≤ b` whose last character is `c` can raise the curling number `k`
of `S` only if `(|S|+1)(k+1) ≤ b + |S|` (a period larger than `|S|` is used), or some period
`p ≤ |S|` of `S` satisfies `p (k+1) ≤ b + |S|` and `S[p-1] = c`. -/
def Dang (b c : Nat) (S : List Nat) (k : Nat) : Prop :=
  (S.length + 1) * (k + 1) ≤ b + S.length ∨
  ∃ p, 1 ≤ p ∧ p ≤ S.length ∧ Per p S ∧ p * (k + 1) ≤ b + S.length ∧ S[p - 1]? = some c

theorem lemma_B {Q' S : List Nat} {c k k' b : Nat} (hS : S ≠ []) (hk : IsCn S k)
    (hk' : HasCurl ((Q' ++ [c]) ++ S) k') (hlt : k < k') (hQ : Q'.length + 1 ≤ b) :
    Dang b c S k := by
  have hk1 : 1 ≤ k := one_le_cn hS hk
  obtain ⟨X, Y, hY, heq⟩ := hk'
  have hp : 0 < Y.length := List.length_pos_iff.2 hY
  rcases List.append_eq_append_iff.1 heq with ⟨as, _, hSas⟩ | ⟨bs, hQbs, hR⟩
  · exfalso
    have := hk.2 k' ⟨as, Y, hY, hSas⟩
    omega
  · have hlen : (rep Y k').length = bs.length + S.length := by rw [hR]; simp
    rw [rep_length] at hlen
    have hQlen : (Q' ++ [c]).length = X.length + bs.length := by rw [hQbs]; simp
    have hQlen' : (Q' ++ [c]).length = Q'.length + 1 := by simp
    have hbs : bs ≠ [] := by
      intro h0
      subst h0
      have hR0 : rep Y k' = S := by simpa using hR
      have := hk.2 k' ⟨[], Y, hY, by simp [hR0]⟩
      omega
    have hbspos : 0 < bs.length := List.length_pos_iff.2 hbs
    have h1 : (k + 1) * Y.length ≤ k' * Y.length := Nat.mul_le_mul_right _ hlt
    have hmul : Y.length * (k + 1) ≤ b + S.length := by
      calc Y.length * (k + 1) = (k + 1) * Y.length := Nat.mul_comm _ _
        _ ≤ k' * Y.length := h1
        _ = bs.length + S.length := hlen
        _ ≤ b + S.length := by omega
    by_cases hpS : Y.length ≤ S.length
    · right
      have hper : Per Y.length S := by
        have h0 : Per Y.length (rep Y k') := per_rep hY k'
        rw [hR] at h0
        exact per_suffix h0
      refine ⟨Y.length, hp, hpS, hper, hmul, ?_⟩
      have hc1 : (Q' ++ [c])[Q'.length]? = some c := by simp
      have hc2 : (X ++ bs)[Q'.length]? = bs[bs.length - 1]? := by
        rw [List.getElem?_append_right (by omega)]
        congr 1
        omega
      have hcbs : bs[bs.length - 1]? = some c := by
        rw [← hc2, ← hQbs]; exact hc1
      have hRc : (rep Y k')[bs.length - 1]? = some c := by
        rw [hR, List.getElem?_append_left (by omega)]; exact hcbs
      have hper' := per_rep hY k' (bs.length - 1) (by rw [rep_length]; omega)
      rw [hRc] at hper'
      rw [hR, List.getElem?_append_right (by omega)] at hper'
      have e : bs.length - 1 + Y.length - bs.length = Y.length - 1 := by omega
      rw [e] at hper'
      exact hper'.symm
    · left
      have hgt : S.length + 1 ≤ Y.length := by omega
      calc (S.length + 1) * (k + 1) ≤ Y.length * (k + 1) := Nat.mul_le_mul_right _ hgt
        _ ≤ b + S.length := hmul

section TrajB

variable {cn : List Nat → Nat}

/-- Refined safety: no step of the trajectory is dangerous through the character `c`. -/
def SafeB (cn : List Nat → Nat) (b c t : Nat) (S : List Nat) : Prop :=
  ∀ r, r ≤ t → ¬ Dang b c (traj cn S r) (cn (traj cn S r))

theorem traj_length_ge (cn : List Nat → Nat) (S : List Nat) :
    ∀ r, S.length ≤ (traj cn S r).length := by
  intro r
  induction r with
  | zero => simp [traj]
  | succ r ih => simp [traj, step]; omega

theorem traj_ne_nil (cn : List Nat → Nat) {S : List Nat} (h : S ≠ []) (r : Nat) :
    traj cn S r ≠ [] := by
  intro h0
  have := traj_length_ge cn S r
  have h1 : 0 < S.length := List.length_pos_iff.2 h
  rw [h0] at this
  simp only [List.length_nil] at this
  omega

theorem cn_prefix_eq_B (hcn : ∀ S, IsCn S (cn S)) {Q' S : List Nat} {c b : Nat}
    (hS : S ≠ []) (hQ : Q'.length + 1 ≤ b)
    (hsafe : ¬ Dang b c S (cn S)) : cn ((Q' ++ [c]) ++ S) = cn S := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro hlt
    exact hsafe (lemma_B hS (hcn S) (hcn ((Q' ++ [c]) ++ S)).1 hlt hQ)
  · exact (hcn ((Q' ++ [c]) ++ S)).2 (cn S) (hasCurl_prefix _ (hcn S).1)

theorem traj_prefix_B (hcn : ∀ S, IsCn S (cn S)) {Q' S : List Nat} {b c t : Nat}
    (hS : S ≠ []) (hQ : Q'.length + 1 ≤ b) (hsafe : SafeB cn b c t S) :
    ∀ r, r ≤ t → traj cn ((Q' ++ [c]) ++ S) r = (Q' ++ [c]) ++ traj cn S r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    have hr' : r ≤ t := by omega
    have heq : cn ((Q' ++ [c]) ++ traj cn S r) = cn (traj cn S r) :=
      cn_prefix_eq_B hcn (traj_ne_nil cn hS r) hQ (hsafe r hr')
    show step cn (traj cn ((Q' ++ [c]) ++ S) r) = (Q' ++ [c]) ++ step cn (traj cn S r)
    rw [ih hr']
    unfold step
    rw [heq]
    simp [List.append_assoc]

/-- **Refined neutral-prefix theorem.** -/
theorem tail_neutral_B (hcn : ∀ S, IsCn S (cn S)) {Q' S : List Nat} {b c t : Nat}
    (hS : S ≠ []) (hQ : Q'.length + 1 ≤ b) (hsafe : SafeB cn b c t S)
    (hT : TailIs cn S t) : TailIs cn ((Q' ++ [c]) ++ S) t := by
  have key : ∀ r, r ≤ t → cn (traj cn ((Q' ++ [c]) ++ S) r) = cn (traj cn S r) := by
    intro r hr
    rw [traj_prefix_B hcn hS hQ hsafe r hr]
    exact cn_prefix_eq_B hcn (traj_ne_nil cn hS r) hQ (hsafe r hr)
  refine ⟨?_, ?_⟩
  · rw [key t (Nat.le_refl t)]; exact hT.1
  · intro r hr
    rw [key r (Nat.le_of_lt hr)]; exact hT.2 r hr

end TrajB

/-! ### Executable curling number and danger test, with correctness proofs -/

theorem rep_append_last (Y : List Nat) (k : Nat) : rep Y (k+1) = rep Y k ++ Y := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    calc rep Y (k+1+1) = Y ++ rep Y (k+1) := rfl
      _ = Y ++ (rep Y k ++ Y) := by rw [ih]
      _ = (Y ++ rep Y k) ++ Y := by simp
      _ = rep Y (k+1) ++ Y := rfl

/-- Decidable test for `HasCurl`. -/
def hasCurlB (S : List Nat) (k : Nat) : Bool :=
  k == 0 || (List.range' 1 S.length).any
    (fun p => decide (k * p ≤ S.length) && (rep (S.drop (S.length - p)) k).isSuffixOf S)

theorem hasCurlB_iff (S : List Nat) (k : Nat) : hasCurlB S k = true ↔ HasCurl S k := by
  constructor
  · intro h
    simp only [hasCurlB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, List.mem_range'_1] at h
    rcases h with h0 | ⟨p, ⟨hp1, hp2⟩, _, hsuf⟩
    · subst h0; exact hasCurl_zero S
    · rw [List.isSuffixOf_iff_suffix] at hsuf
      obtain ⟨X, hX⟩ := hsuf
      have hYlen : (S.drop (S.length - p)).length = p := by
        rw [List.length_drop]; omega
      have hY : S.drop (S.length - p) ≠ [] := by
        intro h0; rw [h0] at hYlen; simp at hYlen; omega
      exact ⟨X, _, hY, hX.symm⟩
  · intro h
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · subst h0; simp [hasCurlB]
    · obtain ⟨X, Y, hY, hS⟩ := h
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hp : 0 < Y.length := List.length_pos_iff.2 hY
      have hS' : S = (X ++ rep Y k') ++ Y := by rw [hS, rep_append_last]; simp
      have hlenS : S.length = X.length + (k' + 1) * Y.length := by
        rw [hS]; simp [rep_length]
      have hkp : (k' + 1) * Y.length ≤ S.length := by omega
      have hpk : Y.length ≤ (k' + 1) * Y.length := Nat.le_mul_of_pos_left _ (by omega)
      have hdrop : S.drop (S.length - Y.length) = Y := by
        have e : S.length - Y.length = (X ++ rep Y k').length := by
          rw [hS']; simp; omega
        rw [e, hS']
        exact List.drop_left' rfl
      simp only [hasCurlB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.mem_range'_1]
      right
      refine ⟨Y.length, ⟨hp, by omega⟩, ?_, ?_⟩
      · exact hkp
      · rw [List.isSuffixOf_iff_suffix, hdrop]
        exact ⟨X, hS.symm⟩

/-- Executable curling number: the largest `k ≤ n` passing `hasCurlB`. -/
def cnAux (S : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if hasCurlB S (n+1) then n+1 else cnAux S n

def cnC (S : List Nat) : Nat := cnAux S S.length

theorem cnAux_spec (S : List Nat) : ∀ n, HasCurl S (cnAux S n) ∧
    ∀ j, j ≤ n → HasCurl S j → j ≤ cnAux S n := by
  intro n
  induction n with
  | zero =>
    refine ⟨hasCurl_zero S, ?_⟩
    intro j hj _; simp [cnAux]; omega
  | succ n ih =>
    by_cases h : hasCurlB S (n+1) = true
    · have hc : cnAux S (n+1) = n+1 := by simp [cnAux, h]
      rw [hc]
      exact ⟨(hasCurlB_iff _ _).1 h, fun j hj _ => hj⟩
    · have hc : cnAux S (n+1) = cnAux S n := by simp [cnAux, h]
      rw [hc]
      refine ⟨ih.1, ?_⟩
      intro j hj hjc
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · exact ih.2 j (by omega) hjc
      · exfalso; subst heq; exact h ((hasCurlB_iff _ _).2 hjc)

theorem cnC_spec (S : List Nat) : IsCn S (cnC S) := by
  refine ⟨(cnAux_spec S S.length).1, ?_⟩
  intro j hj
  exact (cnAux_spec S S.length).2 j (hasCurl_le_length hj) hj

/-- Decidable period test. -/
def periodB (p : Nat) (S : List Nat) : Bool :=
  (List.range S.length).all (fun i => !decide (i + p < S.length) || (S[i]? == S[i + p]?))

theorem periodB_iff (p : Nat) (S : List Nat) : periodB p S = true ↔ Per p S := by
  simp only [periodB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, beq_iff_eq, Per]
  constructor
  · intro h i hi
    rcases h i (by omega) with h1 | h2
    · exact absurd hi h1
    · exact h2
  · intro h i hi
    by_cases hc : i + p < S.length
    · exact Or.inr (h i hc)
    · exact Or.inl hc

/-- Decidable danger test (semantically `Dang`). -/
def dangB (b c : Nat) (S : List Nat) (k : Nat) : Bool :=
  decide ((S.length + 1) * (k + 1) ≤ b + S.length) ||
  (List.range' 1 S.length).any (fun p =>
    decide (p * (k + 1) ≤ b + S.length) && (S[p - 1]? == some c) && periodB p S)

theorem dangB_iff (b c : Nat) (S : List Nat) (k : Nat) :
    dangB b c S k = true ↔ Dang b c S k := by
  simp only [dangB, Dang, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range'_1, Bool.and_eq_true, beq_iff_eq, periodB_iff]
  constructor
  · rintro (h | ⟨p, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, h1, by omega, h5, h3, h4⟩
  · rintro (h | ⟨p, h1, h2, h3, h4, h5⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, ⟨h1, by omega⟩, ⟨h4, h5⟩, h3⟩

/-! ### Fast array implementation and its correctness -/

theorem arr_get? (a : Array Nat) {i : Nat} (h : i < a.size) :
    a.toList[i]? = some (a.getD i 0) := by
  simp [h]

/-- `anyUpTo f n = f 1 || … || f n`. -/
@[specialize] def anyUpTo (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => f (n+1) || anyUpTo f n

theorem anyUpTo_iff (f : Nat → Bool) (n : Nat) :
    anyUpTo f n = true ↔ ∃ p, 1 ≤ p ∧ p ≤ n ∧ f p = true := by
  induction n with
  | zero => simp [anyUpTo]; intro p h1 h2; omega
  | succ n ih =>
    simp only [anyUpTo, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨p, h1, h2, h3⟩)
      · exact ⟨n+1, by omega, Nat.le_refl _, h⟩
      · exact ⟨p, h1, by omega, h3⟩
    · rintro ⟨p, h1, h2, h3⟩
      by_cases hp : p = n + 1
      · subst hp; exact Or.inl h3
      · exact Or.inr ⟨p, h1, by omega, h3⟩

/-- `perGo a p i n` checks `a[j] = a[j+p]` for `j = i, …, i+n-1` (early exit). -/
def perGo (a : Array Nat) (p : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | i, n+1 => (a.getD i 0 == a.getD (i + p) 0) && perGo a p (i + 1) n

theorem perGo_iff (a : Array Nat) (p : Nat) :
    ∀ n i, perGo a p i n = true ↔ ∀ j, j < n → a.getD (i + j) 0 = a.getD (i + j + p) 0 := by
  intro n
  induction n with
  | zero => intro i; simp [perGo]
  | succ n ih =>
    intro i
    simp only [perGo, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨h0, h1⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j =>
        have := h1 j (by omega)
        have e1 : i + 1 + j = i + (j + 1) := by omega
        rw [e1] at this
        exact this
    · intro h
      refine ⟨by simpa using h 0 (by omega), ?_⟩
      intro j hj
      have := h (j + 1) (by omega)
      have e1 : i + (j + 1) = i + 1 + j := by omega
      rw [e1] at this
      exact this

def periodA (a : Array Nat) (p : Nat) : Bool := perGo a p 0 (a.size - p)

theorem periodA_iff (a : Array Nat) (p : Nat) : periodA a p = true ↔ Per p a.toList := by
  unfold periodA Per
  rw [perGo_iff]
  simp only [Nat.zero_add, Array.length_toList]
  constructor
  · intro h i hi
    have := h i (by omega)
    rw [arr_get? a (by omega), arr_get? a hi, this]
  · intro h j hj
    have := h j (by omega)
    rw [arr_get? a (by omega), arr_get? a (by omega)] at this
    exact Option.some.inj this

theorem chain (g : Nat → Nat) (p k' : Nat) (hg : ∀ j, j < k' * p → g j = g (j + p)) :
    ∀ d r q, r < p → q + d = k' → g (r + q * p) = g (r + k' * p) := by
  intro d
  induction d with
  | zero => intro r q _ hq; have : q = k' := by omega
            subst this; rfl
  | succ d ih =>
    intro r q hr hq
    have h1 : r + q * p < k' * p := by
      have : (q + 1) * p ≤ k' * p := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      omega
    have h2 := hg _ h1
    have h3 := ih r (q + 1) hr (by omega)
    have e : r + q * p + p = r + (q + 1) * p := by rw [Nat.succ_mul]; omega
    rw [e] at h2
    exact h2.trans h3

theorem drop_eq_rep (a : Array Nat) {p k' : Nat} (hp : 1 ≤ p) (hle : (k' + 1) * p ≤ a.size)
    (hper : ∀ j, j < k' * p →
      a.getD (a.size - (k' + 1) * p + j) 0 = a.getD (a.size - (k' + 1) * p + j + p) 0) :
    a.toList.drop (a.size - (k' + 1) * p) = rep (a.toList.drop (a.size - p)) (k' + 1) := by
  have hsucc : (k' + 1) * p = k' * p + p := Nat.succ_mul _ _
  have hpL : p ≤ a.size := by omega
  have hYlen : (a.toList.drop (a.size - p)).length = p := by
    simp [List.length_drop]; omega
  have hY : a.toList.drop (a.size - p) ≠ [] := by
    intro h0; rw [h0] at hYlen; simp at hYlen; omega
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop, rep_getElem? hY, hYlen]
  by_cases hi : i < (k' + 1) * p
  · rw [if_pos hi, List.getElem?_drop]
    have hr : i % p < p := Nat.mod_lt _ (by omega)
    have hq : i / p < k' + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hi
    have hdm : p * (i / p) + i % p = i := Nat.div_add_mod i p
    have hper' : ∀ j, j < k' * p →
        (fun j => a.getD (a.size - (k' + 1) * p + j) 0) j =
        (fun j => a.getD (a.size - (k' + 1) * p + j) 0) (j + p) := by
      intro j hj
      have := hper j hj
      simp only [Nat.add_assoc] at this
      exact this
    have hg := chain (fun j => a.getD (a.size - (k' + 1) * p + j) 0) p k' hper'
      (k' - i / p) (i % p) (i / p) hr (by omega)
    simp only at hg
    have e1 : i % p + i / p * p = i := by rw [Nat.mul_comm]; omega
    rw [e1] at hg
    rw [arr_get? a (by omega), arr_get? a (by omega)]
    congr 1
    rw [hg]
    congr 1
    omega
  · rw [if_neg hi]
    rw [List.getElem?_eq_none]
    simp; omega

/-! ### The search procedure and its correctness -/

theorem traj_succ_comm (cn : List Nat → Nat) (S : List Nat) :
    ∀ r, traj cn (step cn S) r = traj cn S (r + 1) := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
    show step cn (traj cn (step cn S) r) = step cn (traj cn S (r + 1))
    rw [ih]

theorem tailIs_zero {cn : List Nat → Nat} {S : List Nat} (h : cn S = 1) : TailIs cn S 0 :=
  ⟨by simpa [traj] using h, by intro r hr; omega⟩

theorem tailIs_succ {cn : List Nat → Nat} {S : List Nat} {t : Nat} (h : cn S ≠ 1)
    (ht : TailIs cn (step cn S) t) : TailIs cn S (t + 1) := by
  refine ⟨?_, ?_⟩
  · have := ht.1
    rw [traj_succ_comm] at this
    exact this
  · intro r hr
    cases r with
    | zero => simpa [traj] using h
    | succ r =>
      have := ht.2 r (by omega)
      rw [traj_succ_comm] at this
      exact this

theorem safeB_zero {cn : List Nat → Nat} {b c : Nat} {S : List Nat}
    (h : ¬ Dang b c S (cn S)) : SafeB cn b c 0 S := by
  intro r hr
  have : r = 0 := by omega
  subst this
  simpa [traj] using h

theorem safeB_succ {cn : List Nat → Nat} {b c t : Nat} {S : List Nat}
    (h : ¬ Dang b c S (cn S)) (hs : SafeB cn b c t (step cn S)) : SafeB cn b c (t + 1) S := by
  intro r hr
  cases r with
  | zero => simpa [traj] using h
  | succ r =>
    have := hs r (by omega)
    rw [traj_succ_comm] at this
    exact this

/-- Simulate the trajectory of `S` (at most `fuel` steps), returning the tail length and
whether some step is dangerous through the character 2 (resp. 3) for budget `b`. -/
def trajD : Nat → Nat → List Nat → Option (Nat × Bool × Bool)
  | 0, _, _ => none
  | fuel+1, b, S =>
    if cnC S = 1 then
      some (0, dangB b 2 S (cnC S), dangB b 3 S (cnC S))
    else
      match trajD fuel b (S ++ [cnC S]) with
      | none => none
      | some (t, e2, e3) =>
        some (t + 1, dangB b 2 S (cnC S) || e2, dangB b 3 S (cnC S) || e3)

theorem trajD_spec : ∀ (fuel b : Nat) (S : List Nat) (t : Nat) (e2 e3 : Bool),
    trajD fuel b S = some (t, e2, e3) →
    TailIs cnC S t ∧ (e2 = false → SafeB cnC b 2 t S) ∧ (e3 = false → SafeB cnC b 3 t S) := by
  intro fuel
  induction fuel with
  | zero => intro b S t e2 e3 h; simp [trajD] at h
  | succ fuel ih =>
    intro b S t e2 e3 h
    unfold trajD at h
    by_cases hk : cnC S = 1
    · simp only [hk, if_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨tailIs_zero hk, ?_, ?_⟩
      · intro h2
        apply safeB_zero
        intro hd
        have := (dangB_iff _ _ _ _).2 hd
        rw [hk, h2] at this
        simp at this
      · intro h3
        apply safeB_zero
        intro hd
        have := (dangB_iff _ _ _ _).2 hd
        rw [hk, h3] at this
        simp at this
    · simp only [hk, if_false] at h
      cases hrec : trajD fuel b (S ++ [cnC S]) with
      | none => rw [hrec] at h; simp at h
      | some v =>
        obtain ⟨t', f2, f3⟩ := v
        rw [hrec] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hs : S ++ [cnC S] = step cnC S := rfl
        rw [hs] at hrec
        obtain ⟨hT, h2, h3⟩ := ih b _ _ _ _ hrec
        refine ⟨tailIs_succ hk hT, ?_, ?_⟩
        · intro he
          simp only [Bool.or_eq_false_iff] at he
          apply safeB_succ _ (h2 he.2)
          intro hd
          have := (dangB_iff _ _ _ _).2 hd
          rw [this] at he
          simp at he
        · intro he
          simp only [Bool.or_eq_false_iff] at he
          apply safeB_succ _ (h3 he.2)
          intro hd
          have := (dangB_iff _ _ _ _).2 hd
          rw [this] at he
          simp at he

def comb : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)
  | some (a, n), some (a', n') => some (max a a', n + n' + 1)
  | _, _ => none

theorem comb_eq_some {x y : Option (Nat × Nat)} {M N : Nat} (h : comb x y = some (M, N)) :
    ∃ a n a' n', x = some (a, n) ∧ y = some (a', n') ∧ M = max a a' := by
  cases x with
  | none => simp [comb] at h
  | some p1 =>
    cases y with
    | none => cases p1; simp [comb] at h
    | some p2 =>
      obtain ⟨a, n⟩ := p1
      obtain ⟨a', n'⟩ := p2
      simp only [comb, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨a, n, a', n', rfl, rfl, h.1.symm⟩

/-- `search fuel b T`: maximal tail over all strings `P ++ T` with `|P| = b`, together
with the number of visited nodes. -/
def search (fuel : Nat) : Nat → List Nat → Option (Nat × Nat)
  | 0, T =>
    match trajD fuel 0 T with
    | some (t, _, _) => some (t, 1)
    | none => none
  | b+1, T =>
    match trajD fuel (b + 1) T with
    | none => none
    | some (t, d2, d3) =>
      comb (if d2 then search fuel b (2 :: T) else some (t, 0))
           (if d3 then search fuel b (3 :: T) else some (t, 0))

/-- Strings over the alphabet `{2,3}`. -/
def Alph (P : List Nat) : Prop := ∀ x ∈ P, x = 2 ∨ x = 3

/-- What `search` guarantees. -/
def Spec (b : Nat) (T : List Nat) (M : Nat) : Prop :=
  (∀ P, P.length = b → Alph P → ∃ t, t ≤ M ∧ TailIs cnC (P ++ T) t) ∧
  ∃ P, P.length = b ∧ Alph P ∧ TailIs cnC (P ++ T) M

theorem child_spec {fuel b : Nat} {T : List Nat} {t c a n : Nat} {d : Bool}
    (hc : c = 2 ∨ c = 3) (hT : T ≠ []) (hTail : TailIs cnC T t)
    (hsafe : d = false → SafeB cnC (b + 1) c t T)
    (ih : ∀ T', T' ≠ [] → ∀ M N, search fuel b T' = some (M, N) → Spec b T' M)
    (hr : (if d then search fuel b (c :: T) else some (t, 0)) = some (a, n)) :
    (∀ P', P'.length = b → Alph P' → ∃ t', t' ≤ a ∧ TailIs cnC ((P' ++ [c]) ++ T) t') ∧
    (∃ P', P'.length = b ∧ Alph P' ∧ TailIs cnC ((P' ++ [c]) ++ T) a) := by
  cases d with
  | false =>
    simp only [Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    have hs := hsafe rfl
    refine ⟨?_, ?_⟩
    · intro P' hP' _
      exact ⟨_, Nat.le_refl _, tail_neutral_B cnC_spec hT (by omega) hs hTail⟩
    · refine ⟨List.replicate b c, by simp, ?_, ?_⟩
      · intro x hx
        rw [List.mem_replicate] at hx
        rw [hx.2]; exact hc
      · exact tail_neutral_B cnC_spec hT (by simp) hs hTail
  | true =>
    simp only [if_true] at hr
    have hspec := ih (c :: T) (by simp) a n hr
    have hcT : ∀ P', (P' ++ [c]) ++ T = P' ++ (c :: T) := by intro P'; simp
    refine ⟨?_, ?_⟩
    · intro P' hP' hA
      obtain ⟨t', ht', htl⟩ := hspec.1 P' hP' hA
      exact ⟨t', ht', by rw [hcT]; exact htl⟩
    · obtain ⟨P', hl, hA, htl⟩ := hspec.2
      exact ⟨P', hl, hA, by rw [hcT]; exact htl⟩

theorem search_spec (fuel : Nat) : ∀ (b : Nat) (T : List Nat), T ≠ [] →
    ∀ M N, search fuel b T = some (M, N) → Spec b T M := by
  intro b
  induction b with
  | zero =>
    intro T hT M N h
    unfold search at h
    cases hr : trajD fuel 0 T with
    | none => rw [hr] at h; simp at h
    | some v =>
      obtain ⟨t, d2, d3⟩ := v
      rw [hr] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      have hspec := (trajD_spec _ _ _ _ _ _ hr).1
      refine ⟨?_, ⟨[], rfl, by intro x hx; simp at hx, by simpa using hspec⟩⟩
      intro P hP _
      have : P = [] := List.length_eq_zero_iff.1 hP
      subst this
      exact ⟨_, Nat.le_refl _, by simpa using hspec⟩
  | succ b ih =>
    intro T hT M N h
    unfold search at h
    cases hr : trajD fuel (b + 1) T with
    | none => rw [hr] at h; simp at h
    | some v =>
      obtain ⟨t, d2, d3⟩ := v
      rw [hr] at h
      simp only at h
      obtain ⟨a, n1, a', n2, hv2, hv3, hM⟩ := comb_eq_some h
      obtain ⟨hTail, hs2, hs3⟩ := trajD_spec _ _ _ _ _ _ hr
      have c2 := child_spec (fuel := fuel) (b := b) (c := 2) (d := d2) (Or.inl rfl) hT hTail hs2
        (fun T' hT' M' N' h' => ih T' hT' M' N' h') hv2
      have c3 := child_spec (fuel := fuel) (b := b) (c := 3) (d := d3) (Or.inr rfl) hT hTail hs3
        (fun T' hT' M' N' h' => ih T' hT' M' N' h') hv3
      refine ⟨?_, ?_⟩
      · intro P hP hA
        rcases List.eq_nil_or_concat P with h0 | ⟨P', c, hPc⟩
        · rw [h0] at hP; simp at hP
        · rw [List.concat_eq_append] at hPc
          subst hPc
          have hlen : P'.length = b := by simpa using hP
          have hAP' : Alph P' := fun x hx => hA x (by simp [hx])
          have hcA : c = 2 ∨ c = 3 := hA c (by simp)
          rcases hcA with rfl | rfl
          · obtain ⟨t', ht', htl⟩ := c2.1 P' hlen hAP'
            exact ⟨t', by rw [hM]; exact Nat.le_trans ht' (Nat.le_max_left _ _), htl⟩
          · obtain ⟨t', ht', htl⟩ := c3.1 P' hlen hAP'
            exact ⟨t', by rw [hM]; exact Nat.le_trans ht' (Nat.le_max_right _ _), htl⟩
      · rcases Nat.le_total a' a with hle | hle
        · obtain ⟨P', hl, hA, htl⟩ := c2.2
          refine ⟨P' ++ [2], by simp [hl], ?_, ?_⟩
          · intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | hx
            · exact hA x hx
            · exact Or.inl hx
          · rw [hM, Nat.max_eq_left hle]; exact htl
        · obtain ⟨P', hl, hA, htl⟩ := c3.2
          refine ⟨P' ++ [3], by simp [hl], ?_, ?_⟩
          · intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | hx
            · exact hA x hx
            · exact Or.inr hx
          · rw [hM, Nat.max_eq_right hle]; exact htl

/-- Top-level search over all strings of length `n+1` over `{2,3}`. -/
def searchTop (fuel n : Nat) : Option (Nat × Nat) :=
  match search fuel n [2], search fuel n [3] with
  | some (a, x), some (a', y) => some (max a a', x + y)
  | _, _ => none

/-- **Completeness.** If `searchTop` succeeds with value `M`, then *every* string of length
`n+1` over `{2,3}` reaches `1` after at most `M` steps, and `M` is attained. -/
theorem searchTop_spec {fuel n M N : Nat} (h : searchTop fuel n = some (M, N)) :
    (∀ S, S.length = n + 1 → Alph S → ∃ t, t ≤ M ∧ TailIs cnC S t) ∧
    ∃ S, S.length = n + 1 ∧ Alph S ∧ TailIs cnC S M := by
  unfold searchTop at h
  cases h2 : search fuel n [2] with
  | none => rw [h2] at h; simp at h
  | some v2 =>
    cases h3 : search fuel n [3] with
    | none => rw [h2, h3] at h; obtain ⟨a, x⟩ := v2; simp at h
    | some v3 =>
      obtain ⟨a, x⟩ := v2
      obtain ⟨a', y⟩ := v3
      rw [h2, h3] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      have s2 := search_spec fuel n [2] (by simp) a x h2
      have s3 := search_spec fuel n [3] (by simp) a' y h3
      refine ⟨?_, ?_⟩
      · intro S hS hA
        rcases List.eq_nil_or_concat S with h0 | ⟨P', c, hPc⟩
        · rw [h0] at hS; simp at hS
        · rw [List.concat_eq_append] at hPc
          subst hPc
          have hlen : P'.length = n := by simpa using hS
          have hAP' : Alph P' := fun x hx => hA x (by simp [hx])
          have hcA : c = 2 ∨ c = 3 := hA c (by simp)
          rcases hcA with rfl | rfl
          · obtain ⟨t', ht', htl⟩ := s2.1 P' hlen hAP'
            exact ⟨t', Nat.le_trans ht' (Nat.le_max_left _ _), by simpa using htl⟩
          · obtain ⟨t', ht', htl⟩ := s3.1 P' hlen hAP'
            exact ⟨t', Nat.le_trans ht' (Nat.le_max_right _ _), by simpa using htl⟩
      · rcases Nat.le_total a' a with hle | hle
        · obtain ⟨P', hl, hA, htl⟩ := s2.2
          refine ⟨P' ++ [2], by simp [hl], ?_, ?_⟩
          · intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | hx
            · exact hA x hx
            · exact Or.inl hx
          · rw [Nat.max_eq_left hle]; simpa using htl
        · obtain ⟨P', hl, hA, htl⟩ := s3.2
          refine ⟨P' ++ [3], by simp [hl], ?_, ?_⟩
          · intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | hx
            · exact hA x hx
            · exact Or.inr hx
          · rw [Nat.max_eq_right hle]; simpa using htl

/-- Fast test for `HasCurl`: some period `p ≤ |a|/k` such that the last `k*p` entries are
`p`-periodic (compared from the left, with early exit). -/
def hasCurlA (a : Array Nat) (k : Nat) : Bool :=
  k == 0 || anyUpTo (fun p => perGo a p (a.size - k * p) ((k - 1) * p)) (a.size / k)

theorem hasCurlA_iff (a : Array Nat) (k : Nat) : hasCurlA a k = true ↔ HasCurl a.toList k := by
  cases k with
  | zero => simp [hasCurlA, hasCurl_zero]
  | succ k' =>
    have hk0 : (k' + 1 == 0) = false := by simp
    unfold hasCurlA
    rw [hk0, Bool.false_or, anyUpTo_iff]
    constructor
    · rintro ⟨p, hp1, hp2, hper⟩
      have hle : (k' + 1) * p ≤ a.size := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < k' + 1)).1 hp2
        rw [Nat.mul_comm]; exact this
      have hper' := (perGo_iff a p _ _).1 hper
      simp only [Nat.add_sub_cancel] at hper'
      have hdrop := drop_eq_rep a hp1 hle (by intro j hj; exact hper' j hj)
      have hpL : p ≤ a.size := by
        have : p ≤ (k' + 1) * p := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hYlen : (a.toList.drop (a.size - p)).length = p := by
        simp [List.length_drop]; omega
      have hY : a.toList.drop (a.size - p) ≠ [] := by
        intro h0; rw [h0] at hYlen; simp at hYlen; omega
      refine ⟨a.toList.take (a.size - (k' + 1) * p), a.toList.drop (a.size - p), hY, ?_⟩
      rw [← hdrop, List.take_append_drop]
    · rintro ⟨X, Y, hY, hS⟩
      have hp : 0 < Y.length := List.length_pos_iff.2 hY
      have hlenS : a.size = X.length + (k' + 1) * Y.length := by
        have := congrArg List.length hS
        simp [rep_length] at this
        omega
      refine ⟨Y.length, hp, ?_, ?_⟩
      · rw [Nat.le_div_iff_mul_le (by omega : 0 < k' + 1), Nat.mul_comm]; omega
      · rw [perGo_iff]
        intro j hj
        simp only [Nat.add_sub_cancel] at hj ⊢
        have hbase : a.size - (k' + 1) * Y.length = X.length := by omega
        rw [hbase]
        have hjp : j + Y.length < (k' + 1) * Y.length := by
          have : (k' + 1) * Y.length = k' * Y.length + Y.length := Nat.succ_mul _ _
          omega
        have h1 : a.toList[X.length + j]? = Y[j % Y.length]? := by
          rw [hS, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
            rep_getElem? hY, if_pos (by omega)]
        have h2 : a.toList[X.length + j + Y.length]? = Y[j % Y.length]? := by
          rw [hS, List.getElem?_append_right (by omega), show X.length + j + Y.length - X.length
              = j + Y.length by omega, rep_getElem? hY, if_pos hjp, Nat.add_mod_right]
        rw [arr_get? a (by omega)] at h1
        rw [arr_get? a (by omega)] at h2
        have := h1.trans h2.symm
        exact Option.some.inj this

def cnAuxA (a : Array Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if hasCurlA a (n+1) then n+1 else cnAuxA a n

def cnA (a : Array Nat) : Nat := cnAuxA a a.size

theorem cnAuxA_spec (a : Array Nat) : ∀ n, HasCurl a.toList (cnAuxA a n) ∧
    ∀ j, j ≤ n → HasCurl a.toList j → j ≤ cnAuxA a n := by
  intro n
  induction n with
  | zero =>
    refine ⟨hasCurl_zero _, ?_⟩
    intro j hj _; simp [cnAuxA]; omega
  | succ n ih =>
    by_cases h : hasCurlA a (n+1) = true
    · have hc : cnAuxA a (n+1) = n+1 := by simp [cnAuxA, h]
      rw [hc]
      exact ⟨(hasCurlA_iff _ _).1 h, fun j hj _ => hj⟩
    · have hc : cnAuxA a (n+1) = cnAuxA a n := by simp [cnAuxA, h]
      rw [hc]
      refine ⟨ih.1, ?_⟩
      intro j hj hjc
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · exact ih.2 j (by omega) hjc
      · exfalso; subst heq; exact h ((hasCurlA_iff _ _).2 hjc)

theorem cnA_spec (a : Array Nat) : IsCn a.toList (cnA a) := by
  refine ⟨(cnAuxA_spec a a.size).1, ?_⟩
  intro j hj
  exact (cnAuxA_spec a a.size).2 j (by simpa [Array.length_toList] using hasCurl_le_length hj) hj

theorem isCn_unique {S : List Nat} {k k' : Nat} (h : IsCn S k) (h' : IsCn S k') : k = k' :=
  Nat.le_antisymm (h'.2 k h.1) (h.2 k' h'.1)

theorem cnA_eq (a : Array Nat) : cnA a = cnC a.toList := isCn_unique (cnA_spec a) (cnC_spec _)

/-- Fast danger test. -/
def dangA (b c : Nat) (a : Array Nat) (k : Nat) : Bool :=
  decide ((a.size + 1) * (k + 1) ≤ b + a.size) ||
  anyUpTo (fun p => (a.getD (p - 1) 0 == c) && periodA a p) (min a.size ((b + a.size) / (k + 1)))

theorem dangA_eq (b c : Nat) (a : Array Nat) (k : Nat) :
    dangA b c a k = dangB b c a.toList k := by
  apply Bool.eq_iff_iff.2
  rw [dangB_iff]
  unfold dangA
  simp only [Bool.or_eq_true, decide_eq_true_eq, anyUpTo_iff, Bool.and_eq_true, beq_iff_eq,
    periodA_iff, Array.length_toList, Dang]
  constructor
  · rintro (h | ⟨p, hp1, hp2, hc, hper⟩)
    · exact Or.inl h
    · right
      have hpmin := Nat.le_min.1 hp2
      have hpk : p * (k + 1) ≤ b + a.size :=
        (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).1 hpmin.2
      refine ⟨p, hp1, hpmin.1, hper, hpk, ?_⟩
      rw [arr_get? a (by omega), hc]
  · rintro (h | ⟨p, hp1, hp2, hper, hpk, hc⟩)
    · exact Or.inl h
    · right
      refine ⟨p, hp1, ?_, ?_, hper⟩
      · exact Nat.le_min.2 ⟨hp2, (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).2 hpk⟩
      · rw [arr_get? a (by omega)] at hc
        exact Option.some.inj hc

/-- Array-based trajectory scan; semantics identical to `trajD`. -/
def trajF : Nat → Nat → Array Nat → Option (Nat × Bool × Bool)
  | 0, _, _ => none
  | fuel+1, b, a =>
    let k := cnA a
    let d2 := dangA b 2 a k
    let d3 := dangA b 3 a k
    if k = 1 then some (0, d2, d3)
    else
      match trajF fuel b (a.push k) with
      | none => none
      | some (t, e2, e3) => some (t + 1, d2 || e2, d3 || e3)

theorem trajF_eq : ∀ (fuel b : Nat) (a : Array Nat),
    trajF fuel b a = trajD fuel b a.toList := by
  intro fuel
  induction fuel with
  | zero => intro b a; rfl
  | succ fuel ih =>
    intro b a
    simp only [trajF, trajD, cnA_eq, dangA_eq]
    by_cases hk : cnC a.toList = 1
    · simp [hk]
    · simp only [hk, if_false]
      rw [ih b (a.push (cnC a.toList))]
      simp [Array.toList_push]

/-- Search using the array-based scan. -/
def searchF (fuel : Nat) : Nat → List Nat → Option (Nat × Nat)
  | 0, T =>
    match trajF fuel 0 T.toArray with
    | some (t, _, _) => some (t, 1)
    | none => none
  | b+1, T =>
    match trajF fuel (b + 1) T.toArray with
    | none => none
    | some (t, d2, d3) =>
      comb (if d2 then searchF fuel b (2 :: T) else some (t, 0))
           (if d3 then searchF fuel b (3 :: T) else some (t, 0))

theorem searchF_eq (fuel : Nat) : ∀ (b : Nat) (T : List Nat), searchF fuel b T = search fuel b T := by
  intro b
  induction b with
  | zero => intro T; simp [searchF, search, trajF_eq]
  | succ b ih => intro T; simp only [searchF, search, trajF_eq, List.toList_toArray, ih]

def searchTopF (fuel n : Nat) : Option (Nat × Nat) :=
  match searchF fuel n [2], searchF fuel n [3] with
  | some (a, x), some (a', y) => some (max a a', x + y)
  | _, _ => none

theorem searchTopF_eq (fuel n : Nat) : searchTopF fuel n = searchTop fuel n := by
  simp [searchTopF, searchTop, searchF_eq]

/-- **Completeness for the fast array-based search.** -/
theorem searchTopF_spec {fuel n M N : Nat} (h : searchTopF fuel n = some (M, N)) :
    (∀ S, S.length = n + 1 → Alph S → ∃ t, t ≤ M ∧ TailIs cnC S t) ∧
    ∃ S, S.length = n + 1 ∧ Alph S ∧ TailIs cnC S M := by
  rw [searchTopF_eq] at h
  exact searchTop_spec h

/-! ### Chunked search (so long computations can be split into independent pieces) -/

/-- If, for every string `T0` over `{2,3}` of length `d`, the subtree search `searchF` from
`T0` with the remaining budget `n-d` succeeds with a value `≤ M`, then every string of length
`n` over `{2,3}` reaches curling number `1` within `M` steps. -/
theorem chunks_spec {fuel n d M : Nat} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (h : ∀ T0 : List Nat, T0.length = d → Alph T0 →
        ∃ M0 N0, searchF fuel (n - d) T0 = some (M0, N0) ∧ M0 ≤ M) :
    ∀ S, S.length = n → Alph S → ∃ t, t ≤ M ∧ TailIs cnC S t := by
  intro S hS hA
  obtain ⟨P, T0, rfl, hPl, hTl⟩ : ∃ P T0 : List Nat, S = P ++ T0 ∧ P.length = n - d ∧
      T0.length = d :=
    ⟨S.take (n - d), S.drop (n - d), (List.take_append_drop _ _).symm,
      by simp [hS] <;> omega, by simp [hS] <;> omega⟩
  have hAP : Alph P := fun x hx => hA x (List.mem_append_left _ hx)
  have hAT : Alph T0 := fun x hx => hA x (List.mem_append_right _ hx)
  have hT0ne : T0 ≠ [] := by
    intro h0; rw [h0] at hTl; simp at hTl; omega
  obtain ⟨M0, N0, hs, hM0⟩ := h T0 hTl hAT
  rw [searchF_eq] at hs
  obtain ⟨t, ht, htl⟩ := (search_spec fuel (n - d) T0 hT0ne M0 N0 hs).1 P hPl hAP
  exact ⟨t, Nat.le_trans ht hM0, htl⟩

/-- Attainment: a chunk whose search value is `M0` contains a string with tail exactly `M0`. -/
theorem chunk_attained {fuel b M0 N0 : Nat} {T0 : List Nat} (hT0 : T0 ≠ []) (hAT : Alph T0)
    (hs : searchF fuel b T0 = some (M0, N0)) :
    ∃ S, S.length = b + T0.length ∧ Alph S ∧ TailIs cnC S M0 := by
  rw [searchF_eq] at hs
  obtain ⟨P, hPl, hPA, hP⟩ := (search_spec fuel b T0 hT0 M0 N0 hs).2
  refine ⟨P ++ T0, by simp [hPl], ?_, hP⟩
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hPA x hx
  · exact hAT x hx

/-! ### Concrete theorems and the status of the conjecture -/

/-- `OmegaIs n M`: every string of length `n` over `{2,3}` reaches curling number `1`
after at most `M` steps, and `M` is attained. (So `Ω(n) = M`, and in particular every such
string terminates.) -/
def OmegaIs (n M : Nat) : Prop :=
  (∀ S, S.length = n → Alph S → ∃ t, t ≤ M ∧ TailIs cnC S t) ∧
  ∃ S, S.length = n ∧ Alph S ∧ TailIs cnC S M

theorem searchTopF_omega {fuel n M : Nat} (h : (searchTopF fuel n).map Prod.fst = some M) :
    OmegaIs (n + 1) M := by
  cases hs : searchTopF fuel n with
  | none => rw [hs] at h; simp at h
  | some v =>
    obtain ⟨M', N⟩ := v
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact searchTopF_spec hs

theorem omega_14 : OmegaIs 14 118 :=
  searchTopF_omega (fuel := 3000) (n := 13) (by native_decide)

theorem omega_22 : OmegaIs 22 120 :=
  searchTopF_omega (fuel := 3000) (n := 21) (by native_decide)

/-- **Bounded Curling Number Conjecture.** Every non-empty string over `{2,3}` of length
at most 22 eventually reaches curling number `1`. -/
theorem terminates_upto_22 :
    ∀ S, Alph S → 1 ≤ S.length → S.length ≤ 22 → ∃ t, TailIs cnC S t := by
  intro S hA h1 h2
  have hall : (List.range 22).all (fun n => (searchTopF 3000 n).isSome) = true := by
    native_decide
  obtain ⟨n, hn⟩ : ∃ n, S.length = n + 1 := ⟨S.length - 1, by omega⟩
  have hmem : n ∈ List.range 22 := List.mem_range.2 (by omega)
  have hsome := List.all_eq_true.1 hall n hmem
  cases hs : searchTopF 3000 n with
  | none => rw [hs] at hsome; simp at hsome
  | some v =>
    obtain ⟨t, _, ht⟩ := (searchTopF_spec hs).1 S hn hA
    exact ⟨t, ht⟩

/-- The **Curling Number Conjecture** (Gijswijt, Chaffin; 2009), stated for the curling
number function: starting from any non-empty string and repeatedly appending its curling
number, one eventually appends a `1`.

This is a famous *open* problem: nothing in this file proves it. What is proved here is the
exact behaviour for every fixed length over `{2,3}` for which `searchTopF` succeeds
(see `searchTopF_spec`, `omega_14`, `omega_22`, `terminates_upto_22`). -/
def CurlingNumberConjecture : Prop :=
  ∀ S : List Nat, S ≠ [] → ∃ t, TailIs cnC S t

/-- The conjecture implies every bounded instance. -/
theorem conjecture_implies_bounded (h : CurlingNumberConjecture) (S : List Nat)
    (hS : S ≠ []) : ∃ t, TailIs cnC S t := h S hS

/-! ### Rotten sequences: the counting algorithm and its correctness -/

theorem tailIs_unique {cn : List Nat → Nat} {S : List Nat} {t t' : Nat}
    (h : TailIs cn S t) (h' : TailIs cn S t') : t = t' := by
  rcases Nat.lt_trichotomy t t' with hlt | heq | hgt
  · exact absurd h.1 (h'.2 t hlt)
  · exact heq
  · exact absurd h'.1 (h.2 t' hgt)

/-- All strings of length `n` over `{2,3}`. -/
def allAlph : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (allAlph n).map (· ++ [2]) ++ (allAlph n).map (· ++ [3])

theorem alph_append {P : List Nat} {c : Nat} (hP : Alph P) (hc : c = 2 ∨ c = 3) :
    Alph (P ++ [c]) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hP x hx
  · rw [List.mem_singleton] at hx; rw [hx]; exact hc

theorem mem_allAlph : ∀ (n : Nat) (P : List Nat), P ∈ allAlph n ↔ P.length = n ∧ Alph P := by
  intro n
  induction n with
  | zero =>
    intro P
    simp only [allAlph, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun x hx => by simp at hx⟩
    · rintro ⟨h, _⟩; exact List.length_eq_zero_iff.1 h
  | succ n ih =>
    intro P
    simp only [allAlph, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨P', hP', rfl⟩ | ⟨P', hP', rfl⟩)
      · obtain ⟨hl, hA⟩ := (ih P').1 hP'
        exact ⟨by simp [hl], alph_append hA (Or.inl rfl)⟩
      · obtain ⟨hl, hA⟩ := (ih P').1 hP'
        exact ⟨by simp [hl], alph_append hA (Or.inr rfl)⟩
    · rintro ⟨hl, hA⟩
      rcases List.eq_nil_or_concat P with h0 | ⟨P', c, hPc⟩
      · rw [h0] at hl; simp at hl
      · rw [List.concat_eq_append] at hPc
        subst hPc
        have hl' : P'.length = n := by simpa using hl
        have hA' : Alph P' := fun x hx => hA x (by simp [hx])
        have hc : c = 2 ∨ c = 3 := hA c (by simp)
        rcases hc with rfl | rfl
        · exact Or.inl ⟨P', (ih P').2 ⟨hl', hA'⟩, rfl⟩
        · exact Or.inr ⟨P', (ih P').2 ⟨hl', hA'⟩, rfl⟩

open Classical in
/-- Number of strings of length `n` over `{2,3}` satisfying `f`. -/
noncomputable def cntP (n : Nat) (f : List Nat → Prop) : Nat :=
  (allAlph n).countP (fun P => decide (f P))

theorem cntP_zero_pos {f : List Nat → Prop} (h : f []) : cntP 0 f = 1 := by
  classical
  unfold cntP
  simp [allAlph, List.countP_cons, h]

theorem cntP_zero_neg {f : List Nat → Prop} (h : ¬ f []) : cntP 0 f = 0 := by
  classical
  unfold cntP
  simp [allAlph, List.countP_cons, h]

theorem cntP_succ (n : Nat) (f : List Nat → Prop) :
    cntP (n + 1) f = cntP n (fun P => f (P ++ [2])) + cntP n (fun P => f (P ++ [3])) := by
  classical
  unfold cntP
  simp [allAlph, List.countP_append, List.countP_map, Function.comp_def]

theorem cntP_eq_zero {n : Nat} {f : List Nat → Prop}
    (h : ∀ P, P.length = n → Alph P → ¬ f P) : cntP n f = 0 := by
  classical
  unfold cntP
  rw [List.countP_eq_zero]
  intro P hP
  have := (mem_allAlph n P).1 hP
  simp [h P this.1 this.2]

theorem cntP_congr {n : Nat} {f g : List Nat → Prop}
    (h : ∀ P, P.length = n → Alph P → (f P ↔ g P)) : cntP n f = cntP n g := by
  classical
  unfold cntP
  apply List.countP_congr
  intro P hP
  have := (mem_allAlph n P).1 hP
  simp [h P this.1 this.2]

/-- Splitting the count according to the last `d` characters. -/
theorem cntP_split (b : Nat) : ∀ (d : Nat) (f : List Nat → Prop),
    cntP (b + d) f = ((allAlph d).map (fun T0 => cntP b (fun P => f (P ++ T0)))).sum := by
  intro d
  induction d with
  | zero =>
    intro f
    have e : (fun P : List Nat => f (P ++ [])) = f := by funext P; simp
    simp [allAlph, e]
  | succ d ih =>
    intro f
    show cntP ((b + d) + 1) f = _
    rw [cntP_succ, ih, ih]
    simp [allAlph, List.map_append, List.map_map, List.sum_append_nat, Function.comp_def,
      List.append_assoc]

/-- `Rot c S`: prefixing the character `c` strictly shortens the tail. -/
def Rot (c : Nat) (S : List Nat) : Prop :=
  ∃ t t', TailIs cnC S t ∧ TailIs cnC (c :: S) t' ∧ t' < t

def RotAny (S : List Nat) : Prop := Rot 2 S ∨ Rot 3 S
def RotBoth (S : List Nat) : Prop := Rot 2 S ∧ Rot 3 S

/-- Leaf test at budget 1 (the string `T` itself). -/
def rotFlag (fuel : Nat) (T : List Nat) (t : Nat) (d : Bool) (c : Nat) : Option Bool :=
  if d then
    (match trajF fuel 0 (c :: T).toArray with
     | some (t', _, _) => some (decide (t' < t))
     | none => none)
  else some false

def leafRot (fuel : Nat) (T : List Nat) : Option (Nat × Nat) :=
  match trajF fuel 1 T.toArray with
  | none => none
  | some (t, d2, d3) =>
    match rotFlag fuel T t d2 2, rotFlag fuel T t d3 3 with
    | some r2, some r3 => some ((if r2 || r3 then 1 else 0), (if r2 && r3 then 1 else 0))
    | _, _ => none

theorem rotFlag_spec {fuel : Nat} {T : List Nat} {t : Nat} {d : Bool} {c : Nat} {r : Bool}
    (hT : T ≠ []) (hTail : TailIs cnC T t) (hsafe : d = false → SafeB cnC 1 c t T)
    (h : rotFlag fuel T t d c = some r) : (r = true ↔ Rot c T) := by
  cases d with
  | false =>
    simp only [rotFlag, Bool.false_eq_true, if_false, Option.some.injEq] at h
    subst h
    have hs := hsafe rfl
    have hn : TailIs cnC (([] ++ [c]) ++ T) t :=
      tail_neutral_B cnC_spec hT (by simp) hs hTail
    simp only [List.nil_append, List.singleton_append] at hn
    constructor
    · intro h0; simp at h0
    · rintro ⟨t0, t1, h0, h1, hlt⟩
      have e0 := tailIs_unique h0 hTail
      have e1 := tailIs_unique h1 hn
      omega
  | true =>
    simp only [rotFlag, if_true] at h
    cases hr : trajF fuel 0 (c :: T).toArray with
    | none => rw [hr] at h; simp at h
    | some v =>
      obtain ⟨t', f2, f3⟩ := v
      rw [hr] at h
      simp only [Option.some.injEq] at h
      subst h
      rw [trajF_eq] at hr
      have hT' := (trajD_spec _ _ _ _ _ _ hr).1
      constructor
      · intro h0
        have : t' < t := by simpa using h0
        exact ⟨t, t', hTail, hT', this⟩
      · rintro ⟨t0, t1, h0, h1, hlt⟩
        have e0 := tailIs_unique h0 hTail
        have e1 := tailIs_unique h1 hT'
        simpa [e0, e1] using hlt

theorem leafRot_spec {fuel : Nat} {T : List Nat} (hT : T ≠ []) {R D : Nat}
    (h : leafRot fuel T = some (R, D)) :
    (RotAny T → R = 1) ∧ (¬ RotAny T → R = 0) ∧ (RotBoth T → D = 1) ∧ (¬ RotBoth T → D = 0) := by
  unfold leafRot at h
  cases hr : trajF fuel 1 T.toArray with
  | none => rw [hr] at h; simp at h
  | some v =>
    obtain ⟨t, d2, d3⟩ := v
    rw [hr] at h
    simp only at h
    rw [trajF_eq] at hr
    obtain ⟨hTail, hs2, hs3⟩ := trajD_spec _ _ _ _ _ _ hr
    cases h2 : rotFlag fuel T t d2 2 with
    | none => rw [h2] at h; simp at h
    | some r2 =>
      cases h3 : rotFlag fuel T t d3 3 with
      | none => rw [h2, h3] at h; simp at h
      | some r3 =>
        rw [h2, h3] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have s2 := rotFlag_spec hT hTail hs2 h2
        have s3 := rotFlag_spec hT hTail hs3 h3
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hA
          have : (r2 || r3) = true := by
            rcases hA with h | h
            · simp [s2.2 h]
            · simp [s3.2 h]
          simp [this]
        · intro hA
          have h2' : r2 = false := by
            by_cases hh : r2 = true
            · exact absurd (Or.inl (s2.1 hh)) hA
            · simpa using hh
          have h3' : r3 = false := by
            by_cases hh : r3 = true
            · exact absurd (Or.inr (s3.1 hh)) hA
            · simpa using hh
          simp [h2', h3']
        · intro hB
          have : (r2 && r3) = true := by simp [s2.2 hB.1, s3.2 hB.2]
          simp [this]
        · intro hB
          have hnot : ¬ (r2 = true ∧ r3 = true) := by
            rintro ⟨a, b⟩
            exact hB ⟨s2.1 a, s3.1 b⟩
          revert hnot
          cases r2 <;> cases r3 <;> simp

def comb2 : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)
  | some (a, b), some (a', b') => some (a + a', b + b')
  | _, _ => none

theorem comb2_eq_some {x y : Option (Nat × Nat)} {R D : Nat} (h : comb2 x y = some (R, D)) :
    ∃ a b a' b', x = some (a, b) ∧ y = some (a', b') ∧ R = a + a' ∧ D = b + b' := by
  cases x with
  | none => simp [comb2] at h
  | some p1 =>
    cases y with
    | none => cases p1; simp [comb2] at h
    | some p2 =>
      obtain ⟨a, b⟩ := p1
      obtain ⟨a', b'⟩ := p2
      simp only [comb2, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨a, b, a', b', rfl, rfl, h.1.symm, h.2.symm⟩

/-- Counting search: at a node `T` with `b` characters still to be prefixed (the string `S`
has length `|T| + b`); budget for the danger test is `b + 2` (strings `cS` have length
`|T| + b + 1`). Returns the numbers of rotten and doubly rotten strings `S = P ++ T`. -/
def rotSearch (fuel : Nat) : Nat → List Nat → Option (Nat × Nat)
  | 0, T => leafRot fuel T
  | b+1, T =>
    match trajF fuel (b + 2) T.toArray with
    | none => none
    | some (_, d2, d3) =>
      comb2 (if d2 then rotSearch fuel b (2 :: T) else some (0, 0))
            (if d3 then rotSearch fuel b (3 :: T) else some (0, 0))

theorem rot_child {fuel b : Nat} {T : List Nat} {t c R D : Nat} {d : Bool}
    (hc : c = 2 ∨ c = 3) (hT : T ≠ []) (hTail : TailIs cnC T t)
    (hsafe : d = false → SafeB cnC (b + 2) c t T)
    (ih : ∀ T', T' ≠ [] → ∀ R D, rotSearch fuel b T' = some (R, D) →
      cntP b (fun P => RotAny (P ++ T')) = R ∧ cntP b (fun P => RotBoth (P ++ T')) = D)
    (hr : (if d then rotSearch fuel b (c :: T) else some (0, 0)) = some (R, D)) :
    cntP b (fun P => RotAny ((P ++ [c]) ++ T)) = R ∧
    cntP b (fun P => RotBoth ((P ++ [c]) ++ T)) = D := by
  cases d with
  | true =>
    simp only [if_true] at hr
    have h := ih (c :: T) (by simp) R D hr
    have e : ∀ P : List Nat, (P ++ [c]) ++ T = P ++ (c :: T) := by intro P; simp
    simp only [e]
    exact h
  | false =>
    simp only [Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hs := hsafe rfl
    have key : ∀ P : List Nat, P.length = b → ∀ c0, (c0 = 2 ∨ c0 = 3) →
        ¬ Rot c0 ((P ++ [c]) ++ T) := by
      intro P hP c0 _ ⟨t0, t1, h0, h1, hlt⟩
      have hn0 : TailIs cnC ((P ++ [c]) ++ T) t :=
        tail_neutral_B cnC_spec hT (by simp [hP]) hs hTail
      have hn1 : TailIs cnC (c0 :: ((P ++ [c]) ++ T)) t := by
        have := tail_neutral_B cnC_spec (Q' := c0 :: P) hT (by simp [hP]) hs hTail
        simpa using this
      have e0 := tailIs_unique h0 hn0
      have e1 := tailIs_unique h1 hn1
      omega
    constructor
    · apply cntP_eq_zero
      intro P hP _ hRot
      rcases hRot with h | h
      · exact key P hP 2 (Or.inl rfl) h
      · exact key P hP 3 (Or.inr rfl) h
    · apply cntP_eq_zero
      intro P hP _ hRot
      exact key P hP 2 (Or.inl rfl) hRot.1

theorem rotSearch_spec (fuel : Nat) : ∀ (b : Nat) (T : List Nat), T ≠ [] →
    ∀ R D, rotSearch fuel b T = some (R, D) →
    cntP b (fun P => RotAny (P ++ T)) = R ∧ cntP b (fun P => RotBoth (P ++ T)) = D := by
  intro b
  induction b with
  | zero =>
    intro T hT R D h
    have hl := leafRot_spec hT (by exact h)
    constructor
    · by_cases hA : RotAny T
      · rw [cntP_zero_pos (by simpa using hA)]; exact (hl.1 hA).symm
      · rw [cntP_zero_neg (by simpa using hA)]; exact (hl.2.1 hA).symm
    · by_cases hB : RotBoth T
      · rw [cntP_zero_pos (by simpa using hB)]; exact (hl.2.2.1 hB).symm
      · rw [cntP_zero_neg (by simpa using hB)]; exact (hl.2.2.2 hB).symm
  | succ b ih =>
    intro T hT R D h
    unfold rotSearch at h
    cases hr : trajF fuel (b + 2) T.toArray with
    | none => rw [hr] at h; simp at h
    | some v =>
      obtain ⟨t, d2, d3⟩ := v
      rw [hr] at h
      simp only at h
      obtain ⟨R2, D2, R3, D3, hv2, hv3, hR, hD⟩ := comb2_eq_some h
      rw [trajF_eq] at hr
      obtain ⟨hTail, hs2, hs3⟩ := trajD_spec _ _ _ _ _ _ hr
      have c2 := rot_child (fuel := fuel) (b := b) (c := 2) (d := d2) (Or.inl rfl) hT hTail hs2
        (fun T' hT' R' D' h' => ih T' hT' R' D' h') hv2
      have c3 := rot_child (fuel := fuel) (b := b) (c := 3) (d := d3) (Or.inr rfl) hT hTail hs3
        (fun T' hT' R' D' h' => ih T' hT' R' D' h') hv3
      rw [cntP_succ, cntP_succ]
      rw [c2.1, c3.1, c2.2, c3.2, hR, hD]
      exact ⟨rfl, rfl⟩

/-- Top level: counts of rotten / doubly rotten strings of length `M`. -/
def rotTop (fuel M : Nat) : Option (Nat × Nat) :=
  match M with
  | 0 => none
  | n+1 => comb2 (rotSearch fuel n [2]) (rotSearch fuel n [3])

/-- **Correctness of the rotten-string count.** If `rotTop fuel (n+1)` succeeds with
`(R, D)`, then exactly `R` strings of length `n+1` over `{2,3}` are rotten (prefixing 2 or 3
strictly shortens the tail) and exactly `D` are doubly rotten. -/
theorem rotTop_spec {fuel n R D : Nat} (h : rotTop fuel (n + 1) = some (R, D)) :
    cntP (n + 1) RotAny = R ∧ cntP (n + 1) RotBoth = D := by
  unfold rotTop at h
  obtain ⟨R2, D2, R3, D3, h2, h3, hR, hD⟩ := comb2_eq_some h
  have s2 := rotSearch_spec fuel n [2] (by simp) R2 D2 h2
  have s3 := rotSearch_spec fuel n [3] (by simp) R3 D3 h3
  rw [cntP_succ, cntP_succ]
  rw [s2.1, s3.1, s2.2, s3.2, hR, hD]
  exact ⟨rfl, rfl⟩

/-- Chunked version: the count is the sum of the chunk results over all `T0` of length `d`. -/
theorem rotChunks_spec {fuel b d : Nat} (hd : 1 ≤ d)
    (h : ∀ T0 ∈ allAlph d, ∃ R0 D0, rotSearch fuel b T0 = some (R0, D0)) :
    cntP (b + d) RotAny =
      ((allAlph d).map (fun T0 => ((rotSearch fuel b T0).map Prod.fst).getD 0)).sum ∧
    cntP (b + d) RotBoth =
      ((allAlph d).map (fun T0 => ((rotSearch fuel b T0).map Prod.snd).getD 0)).sum := by
  rw [cntP_split, cntP_split]
  have key : ∀ T0 ∈ allAlph d,
      cntP b (fun P => RotAny (P ++ T0)) = ((rotSearch fuel b T0).map Prod.fst).getD 0 ∧
      cntP b (fun P => RotBoth (P ++ T0)) = ((rotSearch fuel b T0).map Prod.snd).getD 0 := by
    intro T0 hT0
    obtain ⟨R0, D0, hr⟩ := h T0 hT0
    have hne : T0 ≠ [] := by
      intro h0
      have := ((mem_allAlph d T0).1 hT0).1
      rw [h0] at this; simp at this; omega
    have := rotSearch_spec fuel b T0 hne R0 D0 hr
    simp [hr, this.1, this.2]
  constructor
  · congr 1
    exact List.map_congr_left (fun T0 hT0 => (key T0 hT0).1)
  · congr 1
    exact List.map_congr_left (fun T0 hT0 => (key T0 hT0).2)

/-! ### Reduction of Conjecture 22 (no doubly rotten strings) to a structural statement -/

/-- If prefixing `c` strictly shortens the tail of `S`, then some step of the trajectory of
`S` is *dangerous for the one-character prefix `c`*, i.e. satisfies `Dang 1 c`. (Such a step is
exactly a step `S_r` that becomes a `(k+1)`-fold repetition after prefixing `c`.) -/
theorem rot_imp_dang {c t : Nat} {S : List Nat} (hS : S ≠ []) (hT : TailIs cnC S t) (h : Rot c S) :
    ∃ r, r ≤ t ∧ Dang 1 c (traj cnC S r) (cnC (traj cnC S r)) := by
  refine Classical.byContradiction (fun hno => ?_)
  have hsafe : SafeB cnC 1 c t S := by
    intro r hr hd
    exact hno ⟨r, hr, hd⟩
  have hn : TailIs cnC (([] ++ [c]) ++ S) t :=
    tail_neutral_B cnC_spec hS (by simp) hsafe hT
  simp only [List.nil_append, List.singleton_append] at hn
  obtain ⟨t0, t1, h0, h1, hlt⟩ := h
  have e0 := tailIs_unique h0 hT
  have e1 := tailIs_unique h1 hn
  omega

/-- **Structural conjecture** (verified exhaustively for all strings of length ≤ 43 over
`{2,3}` and on ~8.5 million long structured random strings; no counterexample known):
all steps of a trajectory that are dangerous for a one-character prefix are dangerous for the
same character. -/
def UniqueDangerousChar : Prop :=
  ∀ (S : List Nat) (t c c' : Nat), S ≠ [] → Alph S → TailIs cnC S t →
    (∃ r, r ≤ t ∧ Dang 1 c (traj cnC S r) (cnC (traj cnC S r))) →
    (∃ r, r ≤ t ∧ Dang 1 c' (traj cnC S r) (cnC (traj cnC S r))) → c = c'

/-- **Conjecture 22 follows from the structural conjecture**: no string over `{2,3}` is
doubly rotten. (Conditional theorem: `UniqueDangerousChar` is NOT proved.) -/
theorem no_doubly_rotten_of_unique (h : UniqueDangerousChar) (S : List Nat)
    (hS : S ≠ []) (hA : Alph S) : ¬ RotBoth S := by
  intro hB
  obtain ⟨h2, h3⟩ := hB
  have h2' := h2
  obtain ⟨t, t', hT, _, _⟩ := h2'
  have d2 := rot_imp_dang hS hT h2
  have d3 := rot_imp_dang hS hT h3
  have := h S t 2 3 hS hA hT d2 d3
  omega

end Curling
