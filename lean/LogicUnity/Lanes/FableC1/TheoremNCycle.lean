import LogicUnity.Lanes.FableC1.TheoremN

/-!
# LogicUnity.Lanes.FableC1.TheoremNCycle

Theorem N (LU-C-T7) from a *cycle* of pumped pairs.

A node is a word with a marked block, `p · uⁿ · q`, together with a lengthening `c`
(`PumpNode`).  Its *source* is `p uⁿ q` and its *target* is `p u^(n+c) q`.  A cycle of
length `k` for dimension `d` (`PumpCycle d k`) is a family of nodes `N 0, …, N (k−1)` with

* `n ≥ d − 1` and `1, …, d − 1 ∣ c` at every node,
* a derivation `src (N i) →* tgt (N (i+1 mod k))` for every `i < k`,
* every one of the eleven rules applied on some derivation of some edge.

`theoremN_of_pumpCycle : PumpCycle d k → TheoremN d`.

The argument.  Let `V(w)` be the corner entry of the matrix of `w`.  Weak orientation gives
`V(src i) ≥ V(tgt (i+1))` along each edge and `pump_corner` gives
`V(tgt (i+1)) ≥ V(src (i+1))` at each node, so `V ∘ src` is weakly decreasing round the
cycle and therefore constant on it (`cycle_le`).  A strict rule applied on edge `i` gives
`V(src i) > V(tgt (i+1)) ≥ V(src (i+1)) = V(src i)`.  No hypothesis beyond those of
`theoremN_of_pumpCert` is needed.

Edges are `→*`, not `→⁺`: an edge may be the empty derivation.  This costs nothing (the
rule condition forces at least eleven steps in total) and it makes the cycle form contain
simultaneous pumping of several blocks of one word (`pumpCycle_two_of_double`): pump the
first block, then the second, the step between them being an empty edge.

* `pumpCycle_one_iff` — `PumpCycle d 1 ↔ PumpCert d`: the case `k = 1` is exactly the
  certificate of `TheoremN.lean`; `theoremN_of_pumpCert'` re-derives
  `theoremN_of_pumpCert` through the cycle theorem.
* `pumpCycle_of_runs`, `theoremN_four_of_cycle_runs` — the stored form (one replayed path
  per edge), and the exact shape a dimension-4 cycle search has to hit.

The last section does not use cycles.  It proves **Theorem N in dimension 4**
(`theoremN_four`, `dim4_natural`) from two certificates on the block `f`, one of period 2
and one of period 3, by a case split on the matrix of `f` (`pumping_nat_split4`): no
certificate with `6 ∣ c` is needed.
-/

namespace LogicUnity.Lanes.FableC1

open LogicUnity.TrackC Matrix

variable {d : ℕ}

/-- A real sequence that is weakly decreasing along every edge `i → i + 1 mod k` of a
cycle of length `k` is constant on the cycle (stated as `f j ≤ f i` for all `i, j < k`). -/
theorem cycle_le (k : ℕ) (f : ℕ → ℝ) (h : ∀ i, i < k → f ((i + 1) % k) ≤ f i) :
    ∀ i j, i < k → j < k → f j ≤ f i := by
  intro i j hi hj
  have hk : 0 < k := by omega
  have key : ∀ m, f ((i + m) % k) ≤ f i := by
    intro m
    induction m with
    | zero => rw [Nat.add_zero, Nat.mod_eq_of_lt hi]
    | succ m ih =>
      have h1 := h ((i + m) % k) (Nat.mod_lt _ hk)
      rw [Nat.mod_add_mod] at h1
      exact le_trans h1 ih
  have h2 := key (j + (k - i))
  have h3 : (i + (j + (k - i))) % k = j := by
    have h4 : i + (j + (k - i)) = j + k := by omega
    rw [h4, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  rwa [h3] at h2

/-- A word with a marked block `p · uⁿ · q` and a lengthening `c` of the block. -/
structure PumpNode where
  p : List Sym
  u : List Sym
  q : List Sym
  n : ℕ
  c : ℕ

/-- The word `p uⁿ q`. -/
def PumpNode.src (N : PumpNode) : List Sym := N.p ++ wpow N.u N.n ++ N.q

/-- The lengthened word `p u^(n+c) q`. -/
def PumpNode.tgt (N : PumpNode) : List Sym := N.p ++ wpow N.u (N.n + N.c) ++ N.q

/-- The arithmetic side condition of the pumping lemma in dimension `d`:
`n ≥ d − 1` and `1, …, d − 1 ∣ c`. -/
def PumpNode.Admissible (d : ℕ) (N : PumpNode) : Prop :=
  d - 1 ≤ N.n ∧ ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ N.c

/-- The pumping inequality at a node: the corner entry of the source is at most that of
the target. -/
theorem PumpNode.corner_le (I : MatrixInterp d) (hnat : I.IsNatural)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (N : PumpNode) (hN : N.Admissible d) :
    I.eval N.src 0 (Fin.last d) ≤ I.eval N.tgt 0 (Fin.last d) :=
  pump_corner I hnat h00 N.p N.u N.q hN.1 hN.2 0 (Fin.last d)

/-- A cycle of `k` pumped pairs for dimension `d`: nodes `N 0, …, N (k − 1)`, each
admissible, a derivation from the source of each node to the target of the next
(indices mod `k`), and every rule applied on some derivation of some edge. -/
def PumpCycle (d k : ℕ) : Prop :=
  ∃ N : ℕ → PumpNode,
    (∀ i, i < k → (N i).Admissible d) ∧
    (∀ i, i < k → Rewrites (N i).src (N ((i + 1) % k)).tgt) ∧
    (∀ r : Rule, ∃ i, i < k ∧ ∃ m₁ m₂,
      Rewrites (N i).src m₁ ∧ Step r m₁ m₂ ∧ Rewrites m₂ (N ((i + 1) % k)).tgt)

/-- **Theorem N from a cycle of pumped pairs.**  A cycle of pumped pairs for dimension
`d`, of any length, proves Theorem N in dimension `d`. -/
theorem theoremN_of_pumpCycle {k : ℕ} (h : PumpCycle d k) : TheoremN d := by
  obtain ⟨N, hadm, hedge, huse⟩ := h
  intro I hnat h00 hw r hs
  have hstep : ∀ i, i < k →
      I.eval (N ((i + 1) % k)).src 0 (Fin.last d) ≤ I.eval (N i).src 0 (Fin.last d) := by
    intro i hi
    have hk : 0 < k := by omega
    have a := I.rewrites_matGE hw (hedge i hi) 0 (Fin.last d)
    have b := (N ((i + 1) % k)).corner_le I hnat h00 (hadm _ (Nat.mod_lt _ hk))
    linarith
  obtain ⟨i, hi, m₁, m₂, h1, h2, h3⟩ := huse r
  have hk : 0 < k := by omega
  have hj : (i + 1) % k < k := Nat.mod_lt _ hk
  have a1 := I.rewrites_matGE hw h1 0 (Fin.last d)
  have a2 := I.step_strict hw h00 hs h2
  have a3 := I.rewrites_matGE hw h3 0 (Fin.last d)
  have a4 := (N ((i + 1) % k)).corner_le I hnat h00 (hadm _ hj)
  have a5 : I.eval (N i).src 0 (Fin.last d) ≤ I.eval (N ((i + 1) % k)).src 0 (Fin.last d) :=
    cycle_le k (fun i => I.eval (N i).src 0 (Fin.last d)) hstep ((i + 1) % k) i hj hi
  linarith

/-- A cycle for dimension `d` is a cycle for every smaller dimension. -/
theorem PumpCycle.mono {d d' k : ℕ} (hd : d' ≤ d) (h : PumpCycle d k) : PumpCycle d' k := by
  obtain ⟨N, hadm, hedge, huse⟩ := h
  exact ⟨N, fun i hi => ⟨by have := (hadm i hi).1; omega,
    fun ℓ h1 h2 => (hadm i hi).2 ℓ h1 (by omega)⟩, hedge, huse⟩

/-! ### The case `k = 1` is the pumping certificate of `TheoremN.lean` -/

theorem pumpCycle_one_of_pumpCert (h : PumpCert d) : PumpCycle d 1 := by
  obtain ⟨p, u, q, n, c, hn, hc, huse⟩ := h
  refine ⟨fun _ => ⟨p, u, q, n, c⟩, fun _ _ => ⟨hn, hc⟩, fun _ _ => ?_, fun r => ?_⟩
  · obtain ⟨m₁, m₂, h1, h2, h3⟩ := huse Rule.fR
    exact h1.trans (Rewrites.step h2 h3)
  · obtain ⟨m₁, m₂, h1, h2, h3⟩ := huse r
    exact ⟨0, Nat.one_pos, m₁, m₂, h1, h2, h3⟩

theorem pumpCert_of_pumpCycle_one (h : PumpCycle d 1) : PumpCert d := by
  obtain ⟨N, hadm, _, huse⟩ := h
  refine ⟨(N 0).p, (N 0).u, (N 0).q, (N 0).n, (N 0).c, (hadm 0 Nat.one_pos).1,
    (hadm 0 Nat.one_pos).2, fun r => ?_⟩
  obtain ⟨i, hi, m₁, m₂, h1, h2, h3⟩ := huse r
  have hi0 : i = 0 := by omega
  subst hi0
  exact ⟨m₁, m₂, h1, h2, h3⟩

/-- A cycle of length one is exactly a pumping certificate. -/
theorem pumpCycle_one_iff : PumpCycle d 1 ↔ PumpCert d :=
  ⟨pumpCert_of_pumpCycle_one, pumpCycle_one_of_pumpCert⟩

/-- `theoremN_of_pumpCert`, re-derived as the case `k = 1` of the cycle theorem. -/
theorem theoremN_of_pumpCert' (h : PumpCert d) : TheoremN d :=
  theoremN_of_pumpCycle (pumpCycle_one_of_pumpCert h)

/-! ### Stored form: one replayed path per edge -/

/-- Replayed paths, one per edge, that together apply every rule give a `PumpCycle`.
`edge r` names an edge on which rule `r` is applied and `pos r` its position there. -/
theorem pumpCycle_of_runs (k : ℕ) (N : ℕ → PumpNode)
    (hadm : ∀ i, i < k → (N i).Admissible d) (path : ℕ → List (Rule × ℕ))
    (hrun : ∀ i, i < k → runDerivation (path i) (N i).src = some (N ((i + 1) % k)).tgt)
    (edge pos : Rule → ℕ) (hedge : ∀ r, edge r < k)
    (hmem : ∀ r, (r, pos r) ∈ path (edge r)) : PumpCycle d k :=
  ⟨N, hadm, fun i hi => runDerivation_sound _ _ _ (hrun i hi),
    fun r => ⟨edge r, hedge r,
      runDerivation_uses _ _ _ r (pos r) (hrun _ (hedge r)) (hmem r)⟩⟩

/-- The side condition in dimension 4 is `n ≥ 3` and `6 ∣ c`. -/
theorem PumpNode.admissible_four {N : PumpNode} (hn : 3 ≤ N.n) (hc : 6 ∣ N.c) :
    N.Admissible 4 :=
  ⟨hn, fun ℓ h1 h2 => by
    have h3 : ℓ ≤ 3 := h2
    interval_cases ℓ
    · exact one_dvd _
    · exact Dvd.dvd.trans (by decide) hc
    · exact Dvd.dvd.trans (by decide) hc⟩

/-- Any cycle of pumped pairs with `n ≥ 3` and `6 ∣ c` at every node, replayed edge by
edge and applying every rule, would settle dimension 4: the exact shape a cycle search
has to hit. -/
theorem theoremN_four_of_cycle_runs (k : ℕ) (N : ℕ → PumpNode)
    (hn : ∀ i, i < k → 3 ≤ (N i).n) (hc : ∀ i, i < k → 6 ∣ (N i).c)
    (path : ℕ → List (Rule × ℕ))
    (hrun : ∀ i, i < k → runDerivation (path i) (N i).src = some (N ((i + 1) % k)).tgt)
    (edge pos : Rule → ℕ) (hedge : ∀ r, edge r < k)
    (hmem : ∀ r, (r, pos r) ∈ path (edge r)) : TheoremN 4 :=
  theoremN_of_pumpCycle (pumpCycle_of_runs k N
    (fun i hi => PumpNode.admissible_four (hn i hi) (hc i hi)) path hrun edge pos hedge hmem)

/-! ### Two blocks pumped at once -/

/-- A derivation `p uⁿ q vᵐ r →* p u^(n+c) q v^(m+c') r` that applies every rule is a
cycle of length two: node 0 pumps the `u`-block, node 1 the `v`-block, and the edge from
node 1 back to node 0 is the empty derivation. -/
theorem pumpCycle_two_of_double (p u q v r : List Sym) (n c m c' : ℕ)
    (hn : d - 1 ≤ n) (hc : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c)
    (hm : d - 1 ≤ m) (hc' : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c')
    (huse : UsesAllRules (p ++ wpow u n ++ q ++ wpow v m ++ r)
      (p ++ wpow u (n + c) ++ q ++ wpow v (m + c') ++ r)) : PumpCycle d 2 := by
  let A : PumpNode := ⟨p, u, q ++ wpow v m ++ r, n, c⟩
  let B : PumpNode := ⟨p ++ wpow u (n + c) ++ q, v, r, m, c'⟩
  have hAsrc : A.src = p ++ wpow u n ++ q ++ wpow v m ++ r := by
    simp [A, PumpNode.src, List.append_assoc]
  have hAtgt : A.tgt = B.src := by
    simp [A, B, PumpNode.src, PumpNode.tgt, List.append_assoc]
  have hBtgt : B.tgt = p ++ wpow u (n + c) ++ q ++ wpow v (m + c') ++ r := rfl
  refine ⟨fun i => if i = 0 then A else B, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · exact ⟨hn, hc⟩
    · exact ⟨hm, hc'⟩
  · intro i hi
    interval_cases i
    · show Rewrites A.src B.tgt
      rw [hAsrc, hBtgt]
      obtain ⟨m₁, m₂, h1, h2, h3⟩ := huse Rule.fR
      exact h1.trans (Rewrites.step h2 h3)
    · show Rewrites B.src A.tgt
      rw [hAtgt]
      exact Rewrites.refl _
  · intro ρ
    obtain ⟨m₁, m₂, h1, h2, h3⟩ := huse ρ
    refine ⟨0, by decide, m₁, m₂, ?_, h2, ?_⟩
    · show Rewrites A.src m₁
      rw [hAsrc]
      exact h1
    · show Rewrites m₂ B.tgt
      rw [hBtgt]
      exact h3

/-- Theorem N in dimension `d` from one derivation that lengthens two blocks at once. -/
theorem theoremN_of_double_pump (p u q v r : List Sym) (n c m c' : ℕ)
    (hn : d - 1 ≤ n) (hc : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c)
    (hm : d - 1 ≤ m) (hc' : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c')
    (huse : UsesAllRules (p ++ wpow u n ++ q ++ wpow v m ++ r)
      (p ++ wpow u (n + c) ++ q ++ wpow v (m + c') ++ r)) : TheoremN d :=
  theoremN_of_pumpCycle (pumpCycle_two_of_double p u q v r n c m c' hn hc hm hc' huse)

/-! ### Split period: dimension 4 from a period-2 and a period-3 certificate

The pumping lemma asks for `1, …, d − 1 ∣ c` because a walk among the `d − 1` middle states
may close a cycle of any of those lengths.  In dimension 4 there are three middle states,
and the two periods can be handled by *different* certificates on the same block `u`:

* if every middle state lies on a closed walk of length 3 of the matrix `A` of `u`, then
  every diagonal entry of `A³` is at least 1 and `A^(n+3) ≥ A^n` for all `n`;
* otherwise no walk runs round all three middle states, every first return among them of
  length at most 3 yields a closed walk of length 2, and `A^(n+2) ≥ A^n` for `n ≥ 3`.

So a derivation `p uⁿ q →⁺ p u^(n+2) q` with `n ≥ 3` and a derivation
`p' u^n' q' →⁺ p' u^(n'+3) q'`, each applying all eleven rules, give Theorem N in
dimension 4 (`theoremN_four_of_splitCert`).  Both exist for `u = f`:
`cert71 : ◁f³ttt▷ →⁺ ◁f⁵ttt▷` (below) and `cert73 : ◁tf³1▷ →⁺ ◁tf⁶1▷` (`ProofsReal.lean`).
-/

section Split

open Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Three entries along a closed walk bound a diagonal entry of the cube. -/
theorem three_cycle_le (A : Matrix ι ι ℕ) (x y z : ι) :
    A x y * A y z * A z x ≤ (A ^ 3) x x := by
  have h1 : A x y * A y z ≤ (A ^ 2) x z := by simpa using pow_entry_mul_le A 1 1 x y z
  have h2 : (A ^ 2) x z * A z x ≤ (A ^ 3) x x := by simpa using pow_entry_mul_le A 2 1 x z x
  exact (Nat.mul_le_mul_right _ h1).trans h2

/-- **Pumping by 2 inside three states.**  If some state of the three-element set `T` lies
on no closed walk of length 3, walks that start in `T` and stay in `T` for `n ≥ 3` steps
can be extended by 2 steps.  (`pump_colRestrict` with `|T| = 3` would need `3 ∣ c`; here a
first return of length 3 either repeats a state, which gives a closed walk of length 2, or
runs round all of `T`, which the hypothesis excludes.) -/
theorem pump_colRestrict_three_two (A : Matrix ι ι ℕ) (T : Finset ι) (hT : T.card = 3)
    (hno : ∃ x ∈ T, (A ^ 3) x x = 0) :
    ∀ i ∈ T, ∀ n, 3 ≤ n → ∀ j,
      (colRestrict A T ^ n) i j ≤ (colRestrict A T ^ (n + 2)) i j := by
  intro i hi n hn j
  have hT' : (T.erase i).card = 2 := by rw [Finset.card_erase_of_mem hi, hT]
  have hdiv : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ 2 → ℓ ∣ 2 := by
    intro ℓ h1 h2
    interval_cases ℓ <;> decide
  have H' := pump_out A (T.erase i) 2 2 (pump_colRestrict A 2 (T.erase i) hT' 2 hdiv)
  have hRent : ∀ x y, colRestrict A T x y = if y ∈ T then A x y else 0 := fun _ _ => rfl
  have hR'ent : ∀ x y, colRestrict A (T.erase i) x y = if y ∈ T.erase i then A x y else 0 :=
    fun _ _ => rfl
  set R := colRestrict A T with hRdef
  set R' := colRestrict A (T.erase i) with hR'def
  set G : ℕ → ℕ := fun r => (R' ^ r * A) i i with hG
  have ren : ∀ N j, (R ^ (N + 1)) i j =
      (R' ^ (N + 1)) i j + ∑ r ∈ range (N + 1), G r * (R ^ (N - r)) i j :=
    fun N j => renewal_entry A hi N j
  -- a first return is a closed walk
  have hGle : ∀ r, G r ≤ (R ^ (r + 1)) i i := by
    intro r
    rw [ren r i]
    refine le_add_left ?_
    have := Finset.single_le_sum (f := fun s => G s * (R ^ (r - s)) i i)
      (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ r)
    simpa using this
  -- a first return of length at most 3 gives a closed walk of length 2
  have hR2 : ∀ r, r < 3 → 0 < G r → 1 ≤ (R ^ 2) i i := by
    intro r hr hpos
    interval_cases r
    · have h1 : 1 ≤ (R ^ 1) i i := Nat.le_trans hpos (hGle 0)
      calc 1 = 1 * 1 := rfl
        _ ≤ (R ^ 1) i i * (R ^ 1) i i := Nat.mul_le_mul h1 h1
        _ ≤ (R ^ 2) i i := pow_entry_mul_le R 1 1 i i i
    · exact Nat.le_trans hpos (hGle 1)
    · by_contra hcon
      have h0 : (R ^ 2) i i = 0 := by omega
      have hpos' : 0 < (R' ^ 2 * A) i i := hpos
      rw [Matrix.mul_apply] at hpos'
      obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hpos')
      have hb1 : (R' ^ 2) i b ≠ 0 := left_ne_zero_of_mul hb
      have hbi : A b i ≠ 0 := right_ne_zero_of_mul hb
      rw [pow_two, Matrix.mul_apply] at hb1
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb1
      have ha1 : R' i a ≠ 0 := left_ne_zero_of_mul ha
      have ha2 : R' a b ≠ 0 := right_ne_zero_of_mul ha
      have haT : a ∈ T.erase i := by
        by_contra hc
        exact ha1 (by rw [hR'ent, if_neg hc])
      have hbT : b ∈ T.erase i := by
        by_contra hc
        exact ha2 (by rw [hR'ent, if_neg hc])
      have hia : A i a ≠ 0 := by
        rw [hR'ent, if_pos haT] at ha1
        exact ha1
      have hab : A a b ≠ 0 := by
        rw [hR'ent, if_pos hbT] at ha2
        exact ha2
      have haT' : a ∈ T := Finset.mem_of_mem_erase haT
      have hbT' : b ∈ T := Finset.mem_of_mem_erase hbT
      have hai : a ≠ i := Finset.ne_of_mem_erase haT
      have hbi' : b ≠ i := Finset.ne_of_mem_erase hbT
      have pia := Nat.pos_of_ne_zero hia
      have pab := Nat.pos_of_ne_zero hab
      have pbi := Nat.pos_of_ne_zero hbi
      by_cases hEq : a = b
      · -- `i → a → i` is a closed walk of length 2
        rw [← hEq] at pbi
        have h2 : R i a * R a i ≤ (R ^ 2) i i := by simpa using pow_entry_mul_le R 1 1 i a i
        rw [hRent i a, if_pos haT', hRent a i, if_pos hi, h0] at h2
        exact absurd h2 (Nat.not_le.mpr (Nat.mul_pos pia pbi))
      · -- `i → a → b → i` runs round all of `T`
        have hTeq : ({i, a, b} : Finset ι) = T := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with h | h | h <;> rw [h] <;> assumption
          · rw [hT]
            exact (Finset.card_eq_three.mpr
              ⟨i, a, b, fun h => hai h.symm, fun h => hbi' h.symm, hEq, rfl⟩).ge
        obtain ⟨x, hx, hx0⟩ := hno
        rw [← hTeq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · have h3 := three_cycle_le A i a b
          rw [h] at hx0
          rw [hx0] at h3
          exact absurd h3 (Nat.not_le.mpr (Nat.mul_pos (Nat.mul_pos pia pab) pbi))
        · have h3 := three_cycle_le A a b i
          rw [h] at hx0
          rw [hx0] at h3
          exact absurd h3 (Nat.not_le.mpr (Nat.mul_pos (Nat.mul_pos pab pbi) pia))
        · have h3 := three_cycle_le A b i a
          rw [h] at hx0
          rw [hx0] at h3
          exact absurd h3 (Nat.not_le.mpr (Nat.mul_pos (Nat.mul_pos pbi pia) pab))
  -- a short first return can be followed by a closed walk of length 2
  have hshort : ∀ r, r < 3 → ∀ s j, G r * (R ^ s) i j ≤ G r * (R ^ (s + 2)) i j := by
    intro r hr s j
    rcases Nat.eq_zero_or_pos (G r) with h0 | hpos
    · simp [h0]
    · refine Nat.mul_le_mul_left _ ?_
      have h2 : 1 ≤ (R ^ 2) i i := hR2 r hr hpos
      calc (R ^ s) i j = 1 * (R ^ s) i j := (one_mul _).symm
        _ ≤ (R ^ 2) i i * (R ^ s) i j := Nat.mul_le_mul_right _ h2
        _ ≤ (R ^ (2 + s)) i j := pow_entry_mul_le R 2 s i i j
        _ = (R ^ (s + 2)) i j := by rw [Nat.add_comm]
  -- a long first return can be pumped inside `T \ {i}`
  have hlong : ∀ r, 3 ≤ r → G r ≤ G (r + 2) := by
    intro r hr
    simp only [hG, Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (H' i r hr k)
  -- assemble, as in `pump_colRestrict`
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_right_comm, ren n j, ren (n + 2) j]
  refine Nat.add_le_add ?_ ?_
  · have := H' i (n + 1) (by omega) j
    rwa [Nat.add_right_comm] at this
  · set φ : ℕ → ℕ := fun r => if r < 3 then r else r + 2 with hφ
    set h : ℕ → ℕ := fun s => G s * (R ^ (n + 2 - s)) i j with hh
    have step1 : ∀ r ∈ range (n + 1), G r * (R ^ (n - r)) i j ≤ h (φ r) := by
      intro r hr
      have hrn : r ≤ n := by simpa [Nat.lt_succ_iff] using hr
      simp only [hφ, hh]
      split_ifs with hlt
      · have e : n + 2 - r = n - r + 2 := by omega
        rw [e]
        exact hshort r hlt _ j
      · have e : n + 2 - (r + 2) = n - r := by omega
        rw [e]
        exact Nat.mul_le_mul_right _ (hlong r (by omega))
    have hinj : ∀ x ∈ range (n + 1), ∀ y ∈ range (n + 1), φ x = φ y → x = y := by
      intro x _ y _ hxy
      simp only [hφ] at hxy
      split_ifs at hxy <;> omega
    have hsub : (range (n + 1)).image φ ⊆ range (n + 2 + 1) := by
      intro s hs
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hs
      have hrn : r < n + 1 := Finset.mem_range.1 hr
      simp only [hφ, Finset.mem_range]
      split_ifs <;> omega
    calc ∑ r ∈ range (n + 1), G r * (R ^ (n - r)) i j
        ≤ ∑ r ∈ range (n + 1), h (φ r) := Finset.sum_le_sum step1
      _ = ∑ s ∈ (range (n + 1)).image φ, h s := (Finset.sum_image hinj).symm
      _ ≤ ∑ s ∈ range (n + 2 + 1), h s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _

/-- `pow_add_ge_of_monotone_rows` with the pumping inside `Pᶜ` supplied as a hypothesis
instead of derived from divisibility. -/
theorem pow_add_ge_of_monotone_rows_mid (A : Matrix ι ι ℕ) (P : Finset ι)
    (hP : ∀ p ∈ P, ∀ n j, (A ^ n) p j ≤ (A ^ (n + 1)) p j) (c m : ℕ) (hm : 1 ≤ m)
    (hmid : ∀ i ∈ Pᶜ, ∀ n, m ≤ n → ∀ j,
      (colRestrict A Pᶜ ^ n) i j ≤ (colRestrict A Pᶜ ^ (n + c)) i j)
    (n : ℕ) (hn : m ≤ n) (i j : ι) : (A ^ n) i j ≤ (A ^ (n + c)) i j := by
  have hP' : ∀ c, ∀ p ∈ P, ∀ n j, (A ^ n) p j ≤ (A ^ (n + c)) p j := by
    intro c
    induction c with
    | zero => intro p _ n j; exact le_refl _
    | succ c ih => intro p hp n j; exact (ih p hp n j).trans (hP p hp (n + c) j)
  by_cases hi : i ∈ P
  · exact hP' c i hi n j
  have hiT : i ∈ Pᶜ := Finset.mem_compl.2 hi
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hmid' := hmid i hiT (n + 1) hn j
  set R' := colRestrict A Pᶜ with hR'def
  set E := colRestrict A P with hEdef
  have hA : A = R' + E := by
    ext a b
    simp only [hR'def, hEdef, colRestrict, Matrix.add_apply, Finset.mem_compl]
    by_cases hb : b ∈ P <;> simp [hb]
  have key : ∀ N, A ^ (N + 1) =
      R' ^ (N + 1) + ∑ r ∈ range (N + 1), R' ^ r * E * A ^ (N - r) := by
    intro N
    have := add_pow_succ_renewal R' E N
    rwa [← hA] at this
  rw [Nat.add_right_comm, key n, key (n + c), Matrix.add_apply, Matrix.add_apply,
    Matrix.sum_apply, Matrix.sum_apply]
  refine Nat.add_le_add ?_ ?_
  · rwa [Nat.add_right_comm] at hmid'
  · calc ∑ r ∈ range (n + 1), (R' ^ r * E * A ^ (n - r)) i j
        ≤ ∑ r ∈ range (n + 1), (R' ^ r * E * A ^ (n + c - r)) i j := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrn : r < n + 1 := Finset.mem_range.1 hr
          have e : n + c - r = n - r + c := by omega
          rw [e]
          exact mul_colRestrict_mul_le _ _ _ _ _ (fun p hp j => hP' c p hp (n - r) j) i j
      _ ≤ ∑ r ∈ range (n + c + 1), (R' ^ r * E * A ^ (n + c - r)) i j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (by omega)) fun _ _ _ => Nat.zero_le _

end Split

/-- **Split-period pumping in dimension 4, natural entries.**  `A` is `5 × 5` over `ℕ` with
`A 0 0 ≥ 1` and last row `e₄`.  Then `A^(n+3) ≥ A^n` for all `n`, or `A^(n+2) ≥ A^n` for
all `n ≥ 3`. -/
theorem pumping_nat_split4 (A : Matrix (Fin (4 + 1)) (Fin (4 + 1)) ℕ) (h00 : 1 ≤ A 0 0)
    (hbot : ∀ j, A (Fin.last 4) j = if j = Fin.last 4 then 1 else 0) :
    (∀ n i j, (A ^ n) i j ≤ (A ^ (n + 3)) i j) ∨
      (∀ n, 3 ≤ n → ∀ i j, (A ^ n) i j ≤ (A ^ (n + 2)) i j) := by
  have hcard : ({0, Fin.last 4} : Finset (Fin (4 + 1)))ᶜ.card = 3 := by decide
  -- the first and the last state carry a loop
  have hloop : ∀ p ∈ ({0, Fin.last 4} : Finset (Fin (4 + 1))), 1 ≤ A p p := by
    intro p hp
    rcases Finset.mem_insert.1 hp with h0 | h4
    · rw [h0]; exact h00
    · rw [Finset.mem_singleton.1 h4, hbot, if_pos rfl]
  by_cases h : ∀ x ∈ ({0, Fin.last 4} : Finset (Fin (4 + 1)))ᶜ, 1 ≤ (A ^ 3) x x
  · left
    have hdiag : ∀ x, 1 ≤ (A ^ 3) x x := by
      intro x
      by_cases hx : x ∈ ({0, Fin.last 4} : Finset (Fin (4 + 1)))
      · have h3 := pow_diag_pow_le A 1 3 x
        simp only [pow_one, one_mul] at h3
        exact (Nat.one_le_pow _ _ (hloop x hx)).trans h3
      · exact h x (Finset.mem_compl.2 hx)
    intro n i j
    calc (A ^ n) i j = 1 * (A ^ n) i j := (one_mul _).symm
      _ ≤ (A ^ 3) i i * (A ^ n) i j := Nat.mul_le_mul_right _ (hdiag i)
      _ ≤ (A ^ (3 + n)) i j := pow_entry_mul_le A 3 n i i j
      _ = (A ^ (n + 3)) i j := by rw [Nat.add_comm 3 n]
  · right
    obtain ⟨x, hx'⟩ := not_forall.mp h
    obtain ⟨hx, hx3⟩ := Classical.not_imp.mp hx'
    have hx0 : (A ^ 3) x x = 0 := by omega
    have hrows : ∀ p ∈ ({0, Fin.last 4} : Finset (Fin (4 + 1))), ∀ n j,
        (A ^ n) p j ≤ (A ^ (n + 1)) p j := by
      intro p hp n j
      rw [pow_succ', Matrix.mul_apply]
      calc (A ^ n) p j = 1 * (A ^ n) p j := (one_mul _).symm
        _ ≤ A p p * (A ^ n) p j := Nat.mul_le_mul_right _ (hloop p hp)
        _ ≤ ∑ k, A p k * (A ^ n) k j :=
            Finset.single_le_sum (f := fun k => A p k * (A ^ n) k j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
    intro n hn i j
    exact pow_add_ge_of_monotone_rows_mid A _ hrows 2 3 (by decide)
      (pump_colRestrict_three_two A _ hcard ⟨x, hx, hx0⟩) n hn i j

/-- `pumping_nat_split4` for a real matrix with natural entries. -/
theorem pumping_real_split4 {A : Matrix (Fin (4 + 1)) (Fin (4 + 1)) ℝ}
    (hnat : ∀ i j, ∃ k : ℕ, A i j = (k : ℝ)) (h00 : 1 ≤ A 0 0)
    (hbot : ∀ j, A (Fin.last 4) j = if j = Fin.last 4 then 1 else 0) :
    (∀ n, MatGE (A ^ (n + 3)) (A ^ n)) ∨ (∀ n, 3 ≤ n → MatGE (A ^ (n + 2)) (A ^ n)) := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin (4 + 1)) (Fin (4 + 1)) ℕ, ∀ i j, A i j = (B i j : ℝ) := by
    choose B hB using hnat
    exact ⟨B, hB⟩
  have hA : A = (Nat.castRingHom ℝ).mapMatrix B := by
    ext i j
    simp [hB]
  have h00' : 1 ≤ B 0 0 := by
    have := h00
    rw [hB] at this
    exact_mod_cast this
  have hbot' : ∀ j, B (Fin.last 4) j = if j = Fin.last 4 then 1 else 0 := by
    intro j
    have := hbot j
    rw [hB] at this
    split_ifs at this ⊢ <;> exact_mod_cast this
  rcases pumping_nat_split4 B h00' hbot' with h | h
  · left
    intro n i j
    rw [hA, ← map_pow, ← map_pow]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_natCast]
    exact_mod_cast h n i j
  · right
    intro n hn i j
    rw [hA, ← map_pow, ← map_pow]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_natCast]
    exact_mod_cast h n hn i j

/-- An inequality between the matrices of two words survives a common context. -/
theorem matGE_context (I : MatrixInterp d) (p q : List Sym) {X Y : List Sym}
    (h : MatGE (I.eval X) (I.eval Y)) :
    MatGE (I.eval (p ++ X ++ q)) (I.eval (p ++ Y ++ q)) := by
  rw [I.eval_append, I.eval_append, I.eval_append, I.eval_append]
  exact matGE_mul (matGE_mul (matGE_refl _) h (I.eval_nonneg _) (I.eval_nonneg _))
    (matGE_refl _) (fun i j => by rw [← I.eval_append]; exact I.eval_nonneg _ i j)
    (I.eval_nonneg _)

/-- **The split pumping step in dimension 4.**  For every block word `u`, under a natural
interpretation of dimension 4: either `p u^(n+3) q ≥ p uⁿ q` for all `p, q, n`, or
`p u^(n+2) q ≥ p uⁿ q` for all `p, q` and all `n ≥ 3`. -/
theorem pump_corner_split4 (I : MatrixInterp 4) (hnat : I.IsNatural)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (u : List Sym) :
    (∀ (p q : List Sym) (n : ℕ),
        MatGE (I.eval (p ++ wpow u (n + 3) ++ q)) (I.eval (p ++ wpow u n ++ q))) ∨
      (∀ (p q : List Sym) (n : ℕ), 3 ≤ n →
        MatGE (I.eval (p ++ wpow u (n + 2) ++ q)) (I.eval (p ++ wpow u n ++ q))) := by
  rcases pumping_real_split4 (eval_natural I hnat u) (I.eval_first h00 u) (I.eval_bottom u)
    with h | h
  · left
    intro p q n
    refine matGE_context I p q ?_
    rw [eval_wpow, eval_wpow]
    exact h n
  · right
    intro p q n hn
    refine matGE_context I p q ?_
    rw [eval_wpow, eval_wpow]
    exact h n hn

/-- A split-period certificate for dimension 4: for one block word `u`, a derivation
`p uⁿ q →⁺ p u^(n+2) q` with `n ≥ 3` and a derivation `p' u^n' q' →⁺ p' u^(n'+3) q'`,
each applying every rule. -/
def SplitCert4 : Prop :=
  ∃ u : List Sym,
    (∃ (p q : List Sym) (n : ℕ), 3 ≤ n ∧
      UsesAllRules (p ++ wpow u n ++ q) (p ++ wpow u (n + 2) ++ q)) ∧
    (∃ (p q : List Sym) (n : ℕ),
      UsesAllRules (p ++ wpow u n ++ q) (p ++ wpow u (n + 3) ++ q))

/-- A split-period certificate proves Theorem N in dimension 4. -/
theorem theoremN_four_of_splitCert (h : SplitCert4) : TheoremN 4 := by
  obtain ⟨u, ⟨p₂, q₂, n₂, hn₂, huse₂⟩, ⟨p₃, q₃, n₃, huse₃⟩⟩ := h
  intro I hnat h00 hw r hs
  rcases pump_corner_split4 I hnat h00 u with hp | hp
  · obtain ⟨m₁, m₂, h1, h2, h3⟩ := huse₃ r
    have a1 := I.rewrites_matGE hw h1 0 (Fin.last 4)
    have a2 := I.step_strict hw h00 hs h2
    have a3 := I.rewrites_matGE hw h3 0 (Fin.last 4)
    have a4 := hp p₃ q₃ n₃ 0 (Fin.last 4)
    linarith
  · obtain ⟨m₁, m₂, h1, h2, h3⟩ := huse₂ r
    have a1 := I.rewrites_matGE hw h1 0 (Fin.last 4)
    have a2 := I.step_strict hw h00 hs h2
    have a3 := I.rewrites_matGE hw h3 0 (Fin.last 4)
    have a4 := hp p₂ q₂ n₂ hn₂ 0 (Fin.last 4)
    linarith

/-! ### The period-2 certificate for the block `f` -/

/-- `◁fffttt▷` (value 71). -/
def s71 : List Sym := [.lmark, .f, .f, .f, .t, .t, .t, .rmark]
/-- `◁fffffttt▷` (value 263). -/
def e263 : List Sym := [.lmark, .f, .f, .f, .f, .f, .t, .t, .t, .rmark]

/-- A derivation `s71 →⁺ e263` of 79 steps that applies all eleven rules
(found by `lanes/claudep/U4-cycles/gen_cert.py`). -/
def cert71 : List (Rule × ℕ) :=
  [
   (.tR, 6), (.t2, 5), (.tR, 6), (.t2, 4), (.f2, 3), (.f1, 2), (.f0, 1), (.t2, 5),
   (.tR, 6), (.f2, 4), (.f2, 5), (.fR, 6), (.t1, 3), (.f1, 4), (.tR, 5), (.f2, 2),
   (.f0, 3), (.f2, 4), (.fR, 5), (.l0, 0), (.t1, 1), (.f0, 2), (.f1, 3), (.tR, 4),
   (.l2, 0), (.t0, 2), (.f1, 1), (.t0, 3), (.t1, 2), (.t2, 4), (.tR, 5), (.f2, 3),
   (.f2, 4), (.fR, 5), (.l0, 0), (.t2, 1), (.t1, 2), (.f1, 3), (.tR, 4), (.l2, 0),
   (.t2, 2), (.f2, 1), (.t0, 3), (.f1, 2), (.t2, 4), (.tR, 5), (.t2, 3), (.t2, 4),
   (.tR, 5), (.l1, 0), (.f0, 2), (.f0, 1), (.f2, 3), (.f1, 2), (.f2, 4), (.f2, 5),
   (.fR, 6), (.t1, 3), (.f1, 4), (.tR, 5), (.l0, 0), (.t0, 1), (.t2, 2), (.t0, 3),
   (.t2, 4), (.l1, 0), (.f2, 2), (.f1, 1), (.f1, 3), (.t0, 2), (.t2, 4), (.t2, 3),
   (.l0, 0), (.t1, 1), (.f2, 2), (.l2, 0), (.t1, 2), (.f2, 1), (.l1, 0)
  ]

def cert71Pos : Rule → ℕ
  | .fR => 6
  | .tR => 6
  | .f0 => 1
  | .f1 => 2
  | .f2 => 3
  | .t0 => 2
  | .t1 => 3
  | .t2 => 5
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0

set_option maxRecDepth 100000 in
theorem cert71_runs : runDerivation cert71 s71 = some e263 := by decide
set_option maxRecDepth 100000 in
theorem cert71_mem (r : Rule) : (r, cert71Pos r) ∈ cert71 := by cases r <;> decide

/-- The split-period certificate for dimension 4, on the block `f`:
`cert71 : ◁f³ttt▷ →⁺ ◁f⁵ttt▷` (`n = 3`, period 2) and
`cert73 : ◁tf³1▷ →⁺ ◁tf⁶1▷` (`n = 3`, period 3). -/
theorem splitCert4 : SplitCert4 :=
  ⟨[.f],
    ⟨[.lmark], [.t, .t, .t, .rmark], 3, le_refl 3,
      usesAllRules_of_run cert71 _ _ cert71_runs cert71Pos cert71_mem⟩,
    ⟨[.lmark, .t], [.d1, .rmark], 3,
      usesAllRules_of_run cert73 _ _ cert73_runs cert73Pos cert73_mem⟩⟩

/-- **Theorem N in dimension 4.**  No matrix interpretation of dimension 4 with natural
entries and first diagonal entries at least 1 orients all eleven rules of `𝒯` weakly and
any rule strictly. -/
theorem theoremN_four : TheoremN 4 := theoremN_four_of_splitCert splitCert4

/-- Theorem N for every dimension at most 4. -/
theorem theoremN_le_four {d : ℕ} (hd : d ≤ 4) : TheoremN d := by
  rcases Nat.lt_or_eq_of_le hd with h | h
  · exact theoremN_le_three (by omega)
  · rw [h]; exact theoremN_four

/-- The statement of `dim3_natural`, one dimension up. -/
theorem dim4_natural (I : MatrixInterp 4) (hnat : I.IsNatural) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hw : I.WeaklyOrients) : ∀ r : Rule, ¬ I.StrictlyOrients r :=
  theoremN_four I hnat h00 hw

end LogicUnity.Lanes.FableC1

#print axioms LogicUnity.Lanes.FableC1.pump_colRestrict_three_two
#print axioms LogicUnity.Lanes.FableC1.pumping_nat_split4
#print axioms LogicUnity.Lanes.FableC1.pump_corner_split4
#print axioms LogicUnity.Lanes.FableC1.theoremN_four_of_splitCert
#print axioms LogicUnity.Lanes.FableC1.cert71_runs
#print axioms LogicUnity.Lanes.FableC1.splitCert4
#print axioms LogicUnity.Lanes.FableC1.theoremN_four
#print axioms LogicUnity.Lanes.FableC1.theoremN_le_four
#print axioms LogicUnity.Lanes.FableC1.dim4_natural
#print axioms LogicUnity.Lanes.FableC1.cycle_le
#print axioms LogicUnity.Lanes.FableC1.theoremN_of_pumpCycle
#print axioms LogicUnity.Lanes.FableC1.PumpCycle.mono
#print axioms LogicUnity.Lanes.FableC1.pumpCycle_one_iff
#print axioms LogicUnity.Lanes.FableC1.theoremN_of_pumpCert'
#print axioms LogicUnity.Lanes.FableC1.pumpCycle_of_runs
#print axioms LogicUnity.Lanes.FableC1.theoremN_four_of_cycle_runs
#print axioms LogicUnity.Lanes.FableC1.pumpCycle_two_of_double
#print axioms LogicUnity.Lanes.FableC1.theoremN_of_double_pump
