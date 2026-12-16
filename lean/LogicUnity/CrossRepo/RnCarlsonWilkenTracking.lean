import LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega
import LogicUnity.CrossRepo.RnWilken313
import R1Calculator.Correctness

/-!
# RnCarlsonWilkenTracking: Carlson–Wilken Structural & Tracking-Sequence Laws for Pure R₁, R₂, R₃

Formalizes the core structural and tracking-sequence lemmas of Carlson (2009) and Wilken (2018, 2021)
in the `OriginalProblems.Patterns.presents` semantics:

1. **Carlson 2009 Lemma 7.5 / Wilken 2021 Lemma 3.1** (general `presents A ad R` with `A 1, A 2`):
   * `rowTwo_source_cofinal_rowOne`: every proper `<₂`-source `a` is a limit of `<₁`-predecessors.
   * `exists_rowOne_chain_of_rowTwo`: explicit cofinal strictly increasing `<₁`-chain below `a`.
   * `not_rowTwo_of_min1`: no `≤₁`-minimal ordinal `κ` is a proper `<₂`-source (`∀ β > κ, ¬ R 2 κ β`),
     generalizing `not_rowTwo_from_coreBound` to every `≤₁`-minimal ordinal in `Ord`.

2. **Left-closedness of `<₁` and `<₂`, and greatest `<₂`-predecessor** (general `presents A ad R`):
   * `rowOne_closed_left`, `rowTwo_closed_left`: if `S ⊆ Iio α` is nonempty, every `β ∈ S` satisfies
     `R k β α` (`k ∈ {1, 2}`), and `sSup S < α`, then `R k (sSup S) α`.
   * `exists_greatest_rowTwo_pred`: any `α` with a proper `<₂`-predecessor that does not have cofinal
     `<₂`-predecessors admits a unique greatest proper `<₂`-predecessor.
   * `rowTwo_pred_trichotomy`: every `α : Ord` has either no proper `<₂`-predecessor, a unique greatest
     proper `<₂`-predecessor, or cofinally many proper `<₂`-predecessors.

3. **Wilken 2021 Lemma 3.2(1) for Pure `R₁` + `R1Calculator` `< ε₀` checks (`by decide`)**:
   * `pureR1_rowOne_succ_iff`: in every `presents (· ≤ 1) false rows`,
     `rows 1 α (α + 1) ↔ Order.IsSuccLimit α`.
   * Verified concrete `< ε₀` instances (`0, 1, ω, ω+1, ω², ω²+3, ω^ω`) via `R1Calculator`'s
     `endpoint` and `intervalCheck` (`by decide`).

4. **Wilken 2021 Lemma 3.2(2) for Pure `R₂` & Global Hard-Wall / `lh(κ)` Limit Dichotomy**:
   * `pureR2_rowOne_succ_iff`: in every `presents (· ≤ 2) false rows`,
     `rows 1 α (α + 1) ↔ Order.IsSuccLimit α ∧ ∀ β < α, rows 2 β α → ∀ u < α, ∃ γ, u < γ ∧ γ < α ∧ rows 2 β γ`.
   * `not_rowOne_of_isolated_rowTwo_target`, `rowOne_succ_of_limit_no_rowTwo_pred`,
     `rowOne_succ_of_limit_min1`.
   * `not_hardWall_of_limitOfWalls`: **global** exclusion — no strict limit of hard walls is a hard
     wall anywhere in `Ord` (removing the `< coreBound` restriction in `RnKappaIndex`).
   * `hardWall_isLimit_iff_isolated_rowTwo_pred`: a hard wall `H` (equivalently `H = lh(κ)`) is a
     limit ordinal iff it has an isolated `<₂`-predecessor.

5. **Wilken 2021 Equation (1) — Unique Maximal Tracking-Sequence Decomposition**:
   * `existsUnique_maxRowTwoChain` & `existsUnique_tracking_decomposition`: for any `α` with
     `NoCofinalRowTwoBelow R α`, there is a unique maximal `<₂`-predecessor chain
     `cs = [α₁, …, α_n]` (`α_n = α`, `α₁` having no proper `<₂`-predecessor) and unique
     `≤₁`-minimal root `α₀ = root (R 1) α₁` with `R 1 α₀ α₁` and `α₀ < α₁` whenever `2 ≤ cs.length`.
   * `pureR2_existsUnique_tracking_decomposition_through_omega_pow_omega`: holds unconditionally
     for every `α ≤ coreBound * ω ^ ω` in every pure-`R₂` presentation.

6. **Pure-`R₃` Transfer through `coreBound * ω ^ ω`**:
   * `pureR3_rowOne_succ_iff_below_omega_pow_omega`: Wilken Lemma 3.2(2) holds in every pure-`R₃`
     presentation at every `α < coreBound * ω ^ ω`.
   * `pureR3_existsUnique_tracking_decomposition_through_omega_pow_omega`: unique maximal
     tracking-sequence decomposition holds identically in every pure-`R₃` presentation for all
     `α ≤ coreBound * ω ^ ω`, and agrees with canonical pure `R₂` (`S2`).
-/

namespace LogicUnity.CrossRepo.RnCarlsonWilkenTracking

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open Alexander313.Wilken.PureRelations (R1 R2)
open Alexander313.Wilken.PureRelations.SuccessorCriterion
  (R1_successor_iff_limit_suprema secondSuccessors_above_cut)
open LogicUnity.CrossRepo.R3FirstLaws (rowTwo_preds_related rowTwo_closed)
open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents)
open LogicUnity.CrossRepo.RnKappaIndex (Laws Min1 IsLh LimitOfWalls Wall root root_mem root_min
  rows1_trans limit_min1)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows_refl rows2_rows1)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega
  (coreBound_mul_omega_pow_omega_lt_of_cofinal_rowTwo
   agreement_through_coreBound_mul_omega_pow_omega)
open scoped Ordinal

/-! ### 1. Carlson 2009 Lemma 7.5 / Wilken 2021 Lemma 3.1 -/

section Lemma31

variable {R : Rows} {A : ℕ → Prop} {ad : Bool}

/-- **Carlson 2009 Lemma 7.5 / Wilken 2021 Lemma 3.1 (cofinal form).**
Every proper `<₂`-source `a` has cofinally many strict `<₁`-predecessors. -/
theorem rowTwo_source_cofinal_rowOne (hR : presents A ad R) (h1 : A 1) (h2 : A 2)
    {a b : Ord} (hab : a < b) (h : R 2 a b) :
    ∀ u < a, ∃ x, u < x ∧ x < a ∧ R 1 x a := by
  intro u hu
  obtain ⟨x, hxa, hux, hx1⟩ := strict_higher_incoming_rowOne hR h1 (le_refl 2) h2 hab h u hu
  exact ⟨x, hux, hxa, hx1⟩

/-- **Carlson 2009 Lemma 7.5 / Wilken 2021 Lemma 3.1 (infinite `<₁`-chain form).**
If `a <₂ b` and `u < a`, there is a strictly increasing `<₁`-chain `f : ℕ → Ord` above `u`
and below `a` with `R 1 (f n) (f (n + 1))` and `R 1 (f n) a` for all `n`. -/
theorem exists_rowOne_chain_of_rowTwo (hR : presents A ad R) (h1 : A 1) (h2 : A 2)
    {a b : Ord} (hab : a < b) (h : R 2 a b) {u : Ord} (hu : u < a) :
    ∃ f : ℕ → Ord, u < f 0 ∧ (∀ n, f n < f (n + 1)) ∧ (∀ n, f n < a) ∧
      (∀ n, R 1 (f n) (f (n + 1))) ∧ (∀ n, R 1 (f n) a) := by
  have hstep : ∀ p < a, ∃ x, p < x ∧ x < a ∧ R 1 x a :=
    rowTwo_source_cofinal_rowOne hR h1 h2 hab h
  let step : {p : Ord // p < a} → {x : Ord // x < a ∧ R 1 x a} := fun p =>
    let hx := hstep p.1 p.2
    ⟨Classical.choose hx, (Classical.choose_spec hx).2.1, (Classical.choose_spec hx).2.2⟩
  have hstep_gt : ∀ p : {p : Ord // p < a}, p.1 < (step p).1 := fun p =>
    (Classical.choose_spec (hstep p.1 p.2)).1
  let seq : ℕ → {x : Ord // x < a ∧ R 1 x a} :=
    Nat.rec (step ⟨u, hu⟩) (fun _ prev => step ⟨prev.1, prev.2.1⟩)
  refine ⟨fun n => (seq n).1, hstep_gt ⟨u, hu⟩, fun n => hstep_gt ⟨(seq n).1, (seq n).2.1⟩,
    fun n => (seq n).2.1, ?_, fun n => (seq n).2.2⟩
  intro n
  have hlt : (seq n).1 < (seq (n + 1)).1 := hstep_gt ⟨(seq n).1, (seq n).2.1⟩
  exact rowOne_between hR h1 hlt.le (seq (n + 1)).2.1.le (seq n).2.2

/-- **Global non-`<₂`-source property of `≤₁`-minimal ordinals.**
No `≤₁`-minimal ordinal `κ` is a proper `<₂`-source in any `presents A ad R` with `A 1, A 2`. -/
theorem not_rowTwo_of_min1 (hR : presents A ad R) (h1 : A 1) (h2 : A 2)
    {κ β : Ord} (hκ : Min1 (R 1) κ) (hlt : κ < β) : ¬ R 2 κ β := by
  intro h2κ
  have hpos : 0 < κ := (strict_row_source_isLimit hR two_pos h2 hlt h2κ).bot_lt
  obtain ⟨x, -, hxκ, hx1⟩ := rowTwo_source_cofinal_rowOne hR h1 h2 hlt h2κ 0 hpos
  exact hκ x hxκ hx1

end Lemma31

/-! ### 2. Left-Closedness of `<₁` and `<₂`, and Greatest `<₂`-Predecessor -/

section LeftClosed

variable {R : Rows} {A : ℕ → Prop} {ad : Bool}

private lemma exists_mem_gt_of_sSup_not_mem {S : Set Ord} {b : Ord} (hS : S.Nonempty)
    (hb : b = sSup S) (hnot : b ∉ S) (hbdd : BddAbove S) {p : Ord} (hp : p < b) :
    ∃ x ∈ S, p < x ∧ x < b := by
  have hle_b : ∀ x ∈ S, x ≤ b := fun x hx => hb ▸ le_csSup hbdd hx
  by_contra hno
  push Not at hno
  have hle_p : ∀ x ∈ S, x ≤ p := by
    intro x hx
    have hlt : x < b := lt_of_le_of_ne (hle_b x hx) (fun h => hnot (h ▸ hx))
    by_contra hgt
    have hbx : b ≤ x := hno x hx (lt_of_not_ge hgt)
    exact hbx.not_gt hlt
  have : b ≤ p := hb ▸ csSup_le hS hle_p
  exact hp.not_ge this

private lemma fin_sup_lt_of_lt {n : ℕ} {b : Ord} (hb : 0 < b) (v : ℕ → Ord)
    (hv : ∀ i < n, v i < b) :
    ∃ m < b, ∀ i < n, v i ≤ m := by
  induction n with
  | zero => exact ⟨0, hb, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨m, hmb, hm⟩ := ih (fun i hi => hv i (Nat.lt_succ_of_lt hi))
    refine ⟨max m (v k), max_lt hmb (hv k (Nat.lt_succ_self k)), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · exact (hm i hlt).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- **Left-closedness of row 1.** If `S ⊆ Iio α` is nonempty, every `β ∈ S` satisfies `R 1 β α`,
and `sSup S < α`, then `R 1 (sSup S) α`. -/
theorem rowOne_closed_left (hR : presents A ad R) (h1 : A 1) {α : Ord} {S : Set Ord}
    (hS : S.Nonempty) (hsub : ∀ β ∈ S, β < α) (hrel : ∀ β ∈ S, R 1 β α)
    (hsup : sSup S < α) : R 1 (sSup S) α := by
  by_cases hmem : sSup S ∈ S
  · exact hrel _ hmem
  · have hbdd : BddAbove S := ⟨α, fun β hβ => (hsub β hβ).le⟩
    have hpos : 0 < sSup S := by
      obtain ⟨β, hβ⟩ := hS
      exact lt_of_le_of_lt zero_le (lt_of_le_of_ne (le_csSup hbdd hβ) (fun h => hmem (h ▸ hβ)))
    refine (hR.2 1 one_pos h1 (sSup S) α).mpr ⟨hsup.le, fun blocks hlen n p hs v hv => ?_⟩
    rcases blocks with _ | ⟨k, _ | ⟨r, rs⟩⟩
    · exact Iff.rfl
    · constructor
      · rintro ⟨w, hw, hev⟩
        exact ⟨w, fun j => (hw j).trans hsup, hev⟩
      · intro hα
        obtain ⟨m, hmb, hm⟩ := fin_sup_lt_of_lt hpos v hv
        obtain ⟨β, hβS, hmβ, hβsup⟩ := exists_mem_gt_of_sSup_not_mem hS rfl hmem hbdd hmb
        have hvβ : ∀ i < n, v i < β := fun i hi => (hm i hi).trans_lt hmβ
        have Hβ := (hR.2 1 one_pos h1 β α).mp (hrel β hβS)
        obtain ⟨w, hw, hev⟩ := (Hβ.2 [k] (by simp) n p hs v hvβ).mpr hα
        exact ⟨w, fun j => (hw j).trans hβsup, hev⟩
    · simp at hlen

/-- **Left-closedness of row 2.** If `S ⊆ Iio α` is nonempty, every `β ∈ S` satisfies `R 2 β α`,
and `sSup S < α`, then `R 2 (sSup S) α`. -/
theorem rowTwo_closed_left (hR : presents A ad R) (h1 : A 1) (h2 : A 2) {α : Ord} {S : Set Ord}
    (hS : S.Nonempty) (hsub : ∀ β ∈ S, β < α) (hrel : ∀ β ∈ S, R 2 β α)
    (hsup : sSup S < α) : R 2 (sSup S) α := by
  by_cases hmem : sSup S ∈ S
  · exact hrel _ hmem
  · have hbdd : BddAbove S := ⟨α, fun β hβ => (hsub β hβ).le⟩
    have hpos : 0 < sSup S := by
      obtain ⟨β, hβ⟩ := hS
      exact lt_of_le_of_lt zero_le (lt_of_le_of_ne (le_csSup hbdd hβ) (fun h => hmem (h ▸ hβ)))
    have h1sup : R 1 (sSup S) α :=
      rowOne_closed_left hR h1 hS hsub (fun β hβ => presented_row_down hR h1 h2 (by decide) (hrel β hβ)) hsup
    have H1 := (hR.2 1 one_pos h1 (sSup S) α).mp h1sup
    refine (hR.2 2 (by decide) h2 (sSup S) α).mpr ⟨hsup.le, fun blocks hlen n p hs v hv => ?_⟩
    rcases blocks with _ | ⟨k, _ | ⟨l, _ | ⟨r, rs⟩⟩⟩
    · exact Iff.rfl
    · exact H1.2 [k] (by simp) n p hs v hv
    · have hs' : p.inScope ([l].sum + (k + n)) := by
        have : [l].sum + (k + n) = [k, l].sum + n := by simp; omega
        rw [this]; exact hs
      have env (w : Fin k → Ord) (bd : Ord) (hw : ∀ j, w j < bd) (hvb : ∀ j < n, v j < bd) :
          ∀ j < k + n, push k w v j < bd := by
        intro j hj
        unfold push
        split
        · exact hw _
        · exact hvb _ (by omega)
      constructor
      · rintro ⟨w, hw, hnot⟩
        obtain ⟨mv, hmv, hvm⟩ := fin_sup_lt_of_lt hpos v hv
        have hmw : Finset.univ.sup w < sSup S := finite_sup_lt hpos w hw
        obtain ⟨β, hβS, hgt, hβsup⟩ :=
          exists_mem_gt_of_sSup_not_mem hS rfl hmem hbdd (max_lt hmv hmw)
        have hvβ : ∀ i < n, v i < β := fun i hi => (hvm i hi).trans_lt ((le_max_left _ _).trans_lt hgt)
        have hwβ : ∀ j, w j < β := fun j =>
          (Finset.le_sup (f := w) (Finset.mem_univ j)).trans_lt ((le_max_right _ _).trans_lt hgt)
        have hβsig : sigma R A ad β p [k, l] v :=
          ⟨w, hwβ, fun h1β => hnot (one_block_up hβsup.le p [l] (by simp) _ h1β)⟩
        exact (((hR.2 2 (by decide) h2 β α).mp (hrel β hβS)).2 [k, l] (by simp) n p hs v hvβ).mp hβsig
      · intro hα
        obtain ⟨mv, hmv, hvm⟩ := fin_sup_lt_of_lt hpos v hv
        obtain ⟨β, hβS, hgt, hβsup⟩ := exists_mem_gt_of_sSup_not_mem hS rfl hmem hbdd hmv
        have hvβ : ∀ i < n, v i < β := fun i hi => (hvm i hi).trans_lt hgt
        obtain ⟨w, hwβ, hnotβ⟩ :=
          (((hR.2 2 (by decide) h2 β α).mp (hrel β hβS)).2 [k, l] (by simp) n p hs v hvβ).mpr hα
        refine ⟨w, fun j => (hwβ j).trans hβsup, fun h1sup' => hnotβ ?_⟩
        obtain ⟨u, hu, hev⟩ := h1sup'
        have hmu : Finset.univ.sup u < sSup S := finite_sup_lt hpos u hu
        obtain ⟨β', hβ'S, hgt', -⟩ :=
          exists_mem_gt_of_sSup_not_mem hS rfl hmem hbdd (max_lt hβsup hmu)
        have hβle : β ≤ β' := ((le_max_left _ _).trans_lt hgt').le
        have huβ' : ∀ j, u j < β' := fun j =>
          (Finset.le_sup (f := u) (Finset.mem_univ j)).trans_lt ((le_max_right _ _).trans_lt hgt')
        have h1β' : sigma R A ad β' p [l] (push k w v) := ⟨u, huβ', hev⟩
        have h2ββ' : R 2 β β' := rowTwo_preds_related hR h1 h2 hβle (hrel β hβS) (hrel β' hβ'S)
        have h1ββ' : R 1 β β' := presented_row_down hR h1 h2 (by decide) h2ββ'
        exact (((hR.2 1 one_pos h1 β β').mp h1ββ').2 [l] (by simp) (k + n) p hs'
          (push k w v) (env w β hwβ hvβ)).mpr h1β'
    · simp at hlen

/-- **Existence of greatest proper `<₂`-predecessor.**
If `α` has at least one proper `<₂`-predecessor and does not have cofinally many proper
`<₂`-predecessors, then `{x | x < α ∧ R 2 x α}` has a greatest element. -/
theorem exists_greatest_rowTwo_pred (hR : presents A ad R) (h1 : A 1) (h2 : A 2) {α : Ord}
    (hne : ∃ β < α, R 2 β α) (hnotcof : ¬ ∀ u < α, ∃ β, u < β ∧ β < α ∧ R 2 β α) :
    ∃ β, IsGreatest {x | x < α ∧ R 2 x α} β := by
  push Not at hnotcof
  obtain ⟨u, huα, hu⟩ := hnotcof
  let S : Set Ord := {x | x < α ∧ R 2 x α}
  have hSne : S.Nonempty := by obtain ⟨β, hβα, h2β⟩ := hne; exact ⟨β, hβα, h2β⟩
  have hSbd : ∀ x ∈ S, x ≤ u := fun x hx => le_of_not_gt fun hux => hu x hux hx.1 hx.2
  have hsup_le : sSup S ≤ u := csSup_le hSne hSbd
  have hsup_lt : sSup S < α := hsup_le.trans_lt huα
  have hrel : R 2 (sSup S) α :=
    rowTwo_closed_left hR h1 h2 hSne (fun x hx => hx.1) (fun x hx => hx.2) hsup_lt
  exact ⟨sSup S, ⟨hsup_lt, hrel⟩, fun x hx => le_csSup ⟨u, hSbd⟩ hx⟩

/-- **Trichotomy for proper `<₂`-predecessors of any ordinal `α`.**
Every ordinal `α` has either (1) no proper `<₂`-predecessor, (2) a unique greatest proper
`<₂`-predecessor, or (3) cofinally many proper `<₂`-predecessors. -/
theorem rowTwo_pred_trichotomy (hR : presents A ad R) (h1 : A 1) (h2 : A 2) (α : Ord) :
    (∀ β < α, ¬ R 2 β α) ∨
    (∃! β, IsGreatest {x | x < α ∧ R 2 x α} β) ∨
    (∀ u < α, ∃ β, u < β ∧ β < α ∧ R 2 β α) := by
  by_cases hne : ∃ β < α, R 2 β α
  · by_cases hcof : ∀ u < α, ∃ β, u < β ∧ β < α ∧ R 2 β α
    · exact Or.inr (Or.inr hcof)
    · obtain ⟨β, hβ⟩ := exists_greatest_rowTwo_pred hR h1 h2 hne hcof
      exact Or.inr (Or.inl ⟨β, hβ, fun _ h' => h'.unique hβ⟩)
  · push Not at hne
    exact Or.inl hne

end LeftClosed

/-! ### 3. Wilken 2021 Lemma 3.2(1) for Pure `R₁` + `R1Calculator` `< ε₀` Verification -/

section Lemma32PureR1

private lemma matrix_eval_congr_pureR1 {rows : Rows} (hR : presents (· ≤ 1) false rows)
    {n : ℕ} {p : Matrix} (hs : p.inScope n) {v v' : ℕ → Ord}
    (heq : ∀ i < n, ∀ j < n, v i = v j ↔ v' i = v' j)
    (hle : ∀ i < n, ∀ j < n, v i ≤ v j ↔ v' i ≤ v' j)
    (h1 : ∀ i < n, ∀ j < n, rows 1 (v i) (v j) ↔ rows 1 (v' i) (v' j)) :
    p.eval rows (· ≤ 1) false v ↔ p.eval rows (· ≤ 1) false v' := by
  induction p with
  | eqn i j => exact heq i hs.1 j hs.2
  | le i j => exact hle i hs.1 j hs.2
  | row k i j =>
    simp only [Matrix.eval]
    cases k with
    | zero =>
      have h0 : ∀ a b, rows 0 a b ↔ a ≤ b := hR.1
      simp only [Nat.zero_le, true_and, h0]
      exact hle i hs.1 j hs.2
    | succ k' =>
      cases k' with
      | zero =>
        simp only [le_refl, true_and]
        exact h1 i hs.1 j hs.2
      | succ k'' =>
        have hgt : ¬ (k'' + 2 ≤ 1) := by omega
        simp [hgt]
  | add _ _ _ => simp [Matrix.eval]
  | neg φ ih => exact not_congr (ih hs)
  | conj φ ψ ihφ ihψ => exact and_congr (ihφ hs.1) (ihψ hs.2)

private lemma rowOne_neg_bound_at_limit {rows : Rows} {A : ℕ → Prop} {ad : Bool}
    (hR : presents A ad rows) (h1 : A 1) {x α : Ord} (hxα : x < α) (hlim : Order.IsSuccLimit α)
    (hnot : ¬ rows 1 x α) :
    ∃ u < α, ∀ γ, u < γ → γ < α → ¬ rows 1 x γ := by
  by_contra hcof
  push Not at hcof
  apply hnot
  refine rowOne_right_at_limit hR h1 hxα
    (fun p hp => hlim.isSuccPrelimit.lt_iff_exists_lt.mp hp) ?_
  intro d hd hdα
  obtain ⟨γ, hdγ, hγα, hxγ⟩ := hcof d hdα
  exact rowOne_between hR h1 hd hdγ.le hxγ

/-- **Wilken 2021 Lemma 3.2(1) (Pure `R₁` successor criterion).**
In every pure-`R₁` presentation `presents (· ≤ 1) false rows`,
`rows 1 α (α + 1)` holds if and only if `α` is a limit ordinal. -/
theorem pureR1_rowOne_succ_iff {rows : Rows} (hR : presents (· ≤ 1) false rows) (α : Ord) :
    rows 1 α (α + 1) ↔ Order.IsSuccLimit α := by
  constructor
  · intro h
    exact strict_row_source_isLimit hR one_pos (by decide) (lt_add_one α) h
  · intro hlim
    refine (hR.2 1 one_pos (by decide) α (α + 1)).mpr
      ⟨(lt_add_one α).le, fun blocks hlen n p hs v hv => ?_⟩
    rcases blocks with _ | ⟨k, _ | ⟨r, rs⟩⟩
    · exact Iff.rfl
    · constructor
      · rintro ⟨w, hw, hev⟩
        exact ⟨w, fun j => (hw j).trans (lt_add_one α), hev⟩
      · rintro ⟨w, hw, hev⟩
        -- Collect all coordinates of `push k w v` strictly below `α`, plus negative bounds for `¬ rows 1 x α`.
        let u := push k w v
        have hu_le : ∀ i < k + n, u i ≤ α := by
          intro i hi
          unfold u push
          split
          · exact Order.lt_add_one_iff.1 (hw _)
          · exact (hv _ (by omega)).le
        let boundOf : Fin (k + n) → Ord := fun i =>
          if hlt : u i.1 < α then
            if hnr : ¬ rows 1 (u i.1) α then
              max (u i.1) (Classical.choose (rowOne_neg_bound_at_limit hR (by decide) hlt hlim hnr))
            else u i.1
          else 0
        have hbound_lt : ∀ i : Fin (k + n), boundOf i < α := by
          intro i
          dsimp only [boundOf]
          by_cases hlt : u i.1 < α
          · rw [dif_pos hlt]
            by_cases hnr : ¬ rows 1 (u i.1) α
            · rw [dif_pos hnr]
              exact max_lt hlt (Classical.choose_spec (rowOne_neg_bound_at_limit hR (by decide) hlt hlim hnr)).1
            · rw [dif_neg hnr]; exact hlt
          · rw [dif_neg hlt]; exact hlim.bot_lt
        let c : Ord := Finset.univ.sup boundOf
        have hc_lt : c < α := finite_sup_lt hlim.bot_lt boundOf hbound_lt
        let γ : Ord := c + 1
        have hγ_lt : γ < α := hlim.add_one_lt hc_lt
        have hc_lt_γ : c < γ := lt_add_one c
        have hu_lt_γ : ∀ i (hi : i < k + n), u i < α → u i < γ := by
          intro i hi hlt
          have hle : u i ≤ boundOf ⟨i, hi⟩ := by
            dsimp only [boundOf]
            rw [dif_pos hlt]
            by_cases hnr : ¬ rows 1 (u i) α
            · rw [dif_pos hnr]; exact le_max_left _ _
            · rw [dif_neg hnr]
          exact (hle.trans (Finset.le_sup (f := boundOf) (Finset.mem_univ (⟨i, hi⟩ : Fin (k + n))))).trans_lt hc_lt_γ
        have hneg_γ : ∀ i (hi : i < k + n), u i < α → ¬ rows 1 (u i) α → ¬ rows 1 (u i) γ := by
          intro i hi hlt hnr
          have hspec := Classical.choose_spec (rowOne_neg_bound_at_limit hR (by decide) hlt hlim hnr)
          have hle : Classical.choose (rowOne_neg_bound_at_limit hR (by decide) hlt hlim hnr) ≤
              boundOf ⟨i, hi⟩ := by
            dsimp only [boundOf]
            rw [dif_pos hlt, dif_pos hnr]
            exact le_max_right _ _
          have hgt : Classical.choose (rowOne_neg_bound_at_limit hR (by decide) hlt hlim hnr) < γ :=
            (hle.trans (Finset.le_sup (f := boundOf) (Finset.mem_univ (⟨i, hi⟩ : Fin (k + n))))).trans_lt hc_lt_γ
          exact hspec.2 γ hgt hγ_lt
        let w' : Fin k → Ord := fun j => if w j = α then γ else w j
        have hw'_lt : ∀ j, w' j < α := by
          intro j
          dsimp only [w']
          split_ifs with heq
          · exact hγ_lt
          · exact lt_of_le_of_ne (Order.lt_add_one_iff.1 (hw j)) heq
        let u' := push k w' v
        have hu'_eq : ∀ i < k + n, u' i = if u i = α then γ else u i := by
          intro i hi
          unfold u' u push
          split_ifs with h1 h2 h3
          · simp [w', h2]
          · simp [w', h2]
          · exact absurd h3 (hv (i - k) (by omega)).ne
          · rfl
        have hs' : p.inScope (k + n) := by simpa using hs
        refine ⟨w', hw'_lt, fun h' => hev ((matrix_eval_congr_pureR1 hR hs' ?_ ?_ ?_).mpr h')⟩
        · intro i hi j hj
          change u i = u j ↔ u' i = u' j
          rw [hu'_eq i hi, hu'_eq j hj]
          by_cases hiα : u i = α <;> by_cases hjα : u j = α
          · simp [hiα, hjα]
          · have hlt : u j < γ := hu_lt_γ j hj (lt_of_le_of_ne (hu_le j hj) hjα)
            simp [hiα, hjα, Ne.symm hjα, hlt.ne']
          · have hlt : u i < γ := hu_lt_γ i hi (lt_of_le_of_ne (hu_le i hi) hiα)
            simp [hiα, hjα, hlt.ne]
          · simp [hiα, hjα]
        · intro i hi j hj
          change u i ≤ u j ↔ u' i ≤ u' j
          rw [hu'_eq i hi, hu'_eq j hj]
          by_cases hiα : u i = α <;> by_cases hjα : u j = α
          · simp [hiα, hjα]
          · have hjlt : u j < α := lt_of_le_of_ne (hu_le j hj) hjα
            have hlt : u j < γ := hu_lt_γ j hj hjlt
            simp [hiα, hjα, hjlt.not_ge, hlt.not_ge]
          · have hilt : u i < α := lt_of_le_of_ne (hu_le i hi) hiα
            have hlt : u i < γ := hu_lt_γ i hi hilt
            simp [hiα, hjα, hilt.le, hlt.le]
          · simp [hiα, hjα]
        · intro i hi j hj
          change rows 1 (u i) (u j) ↔ rows 1 (u' i) (u' j)
          rw [hu'_eq i hi, hu'_eq j hj]
          by_cases hiα : u i = α <;> by_cases hjα : u j = α
          · simp only [hiα, hjα, ↓reduceIte]
            exact iff_of_true (row_reflexive hR one_pos (by decide) _)
              (row_reflexive hR one_pos (by decide) _)
          · have hjlt : u j < α := lt_of_le_of_ne (hu_le j hj) hjα
            have hlt : u j < γ := hu_lt_γ j hj hjlt
            simp only [hiα, hjα, ↓reduceIte]
            exact iff_of_false
              (fun hr => hjlt.not_ge ((hR.2 1 one_pos (by decide) α (u j)).mp hr).1)
              (fun hr => hlt.not_ge ((hR.2 1 one_pos (by decide) γ (u j)).mp hr).1)
          · have hilt : u i < α := lt_of_le_of_ne (hu_le i hi) hiα
            have hlt : u i < γ := hu_lt_γ i hi hilt
            simp only [hiα, hjα, ↓reduceIte]
            constructor
            · intro hr
              exact rowOne_between hR (by decide) hlt.le hγ_lt.le hr
            · intro hr
              by_contra hnr
              exact hneg_γ i hi hilt hnr hr
          · simp [hiα, hjα]
    · simp at hlen

/-! #### Verified `< ε₀` instances of Lemma 3.2(1) via `R1Calculator` (`by decide`) -/

open R1Calculator

private def noteZero : ONote := ONote.zero
private def noteOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def noteTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def noteOmega : ONote := ONote.oadd noteOne 1 ONote.zero
private def noteOmegaSucc : ONote := ONote.oadd noteOne 1 noteOne
private def noteOmegaPlusTwo : ONote := ONote.oadd noteOne 1 noteTwo
private def noteOmegaSq : ONote := ONote.oadd noteTwo 1 ONote.zero
private def noteOmegaSqSucc : ONote := ONote.oadd noteTwo 1 noteOne
private def noteOmegaSqPlus3 : ONote := ONote.oadd noteTwo 1 (ONote.oadd ONote.zero 3 ONote.zero)
private def noteOmegaSqPlus4 : ONote := ONote.oadd noteTwo 1 (ONote.oadd ONote.zero 4 ONote.zero)
private def noteOmegaPowOmega : ONote := ONote.oadd noteOmega 1 ONote.zero
private def noteOmegaPowOmegaSucc : ONote := ONote.oadd noteOmega 1 noteOne

/-- `R1Calculator` check: `0` is not a limit, so `¬ (0 ≤₁ 1)` and `endpoint 0 = 0`. -/
theorem r1calc_zero_not_succ :
    endpoint noteZero = noteZero ∧
      intervalCheck ⟨noteZero, by decide⟩ ⟨noteOne, by decide⟩ = false := by decide

/-- `R1Calculator` check: `1` is not a limit, so `¬ (1 ≤₁ 2)` and `endpoint 1 = 1`. -/
theorem r1calc_one_not_succ :
    endpoint noteOne = noteOne ∧
      intervalCheck ⟨noteOne, by decide⟩ ⟨noteTwo, by decide⟩ = false := by decide

/-- `R1Calculator` check: `ω` is a limit, so `ω ≤₁ ω + 1` (and `endpoint ω = ω + 1`). -/
theorem r1calc_omega_succ :
    endpoint noteOmega = noteOmegaSucc ∧
      intervalCheck ⟨noteOmega, by decide⟩ ⟨noteOmegaSucc, by decide⟩ = true := by decide

/-- `R1Calculator` check: `ω + 1` is not a limit, so `¬ (ω + 1 ≤₁ ω + 2)`. -/
theorem r1calc_omega_plus_one_not_succ :
    endpoint noteOmegaSucc = noteOmegaSucc ∧
      intervalCheck ⟨noteOmegaSucc, by decide⟩ ⟨noteOmegaPlusTwo, by decide⟩ = false := by decide

/-- `R1Calculator` check: `ω²` is a limit, so `ω² ≤₁ ω² + 1` (and `endpoint ω² = ω² + 2`). -/
theorem r1calc_omega_sq_succ :
    endpoint noteOmegaSq = ONote.oadd noteTwo 1 noteTwo ∧
      intervalCheck ⟨noteOmegaSq, by decide⟩ ⟨noteOmegaSqSucc, by decide⟩ = true := by decide

/-- `R1Calculator` check: `ω² + 3` is not a limit, so `¬ (ω² + 3 ≤₁ ω² + 4)`. -/
theorem r1calc_omega_sq_plus_3_not_succ :
    endpoint noteOmegaSqPlus3 = noteOmegaSqPlus3 ∧
      intervalCheck ⟨noteOmegaSqPlus3, by decide⟩ ⟨noteOmegaSqPlus4, by decide⟩ = false := by decide

/-- `R1Calculator` check: `ω^ω` is a limit, so `ω^ω ≤₁ ω^ω + 1` (and `endpoint (ω^ω) = ω^ω + ω + 1`). -/
theorem r1calc_omega_pow_omega_succ :
    endpoint noteOmegaPowOmega = ONote.oadd noteOmega 1 noteOmegaSucc ∧
      intervalCheck ⟨noteOmegaPowOmega, by decide⟩ ⟨noteOmegaPowOmegaSucc, by decide⟩ = true := by decide

end Lemma32PureR1

/-! ### 4. Wilken 2021 Lemma 3.2(2) for Pure `R₂` & Global Hard-Wall / `lh(κ)` Limit Dichotomy -/

section Lemma32PureR2

variable {rows : Rows}

/-- **Wilken 2021 Lemma 3.2(2) / Carlson 2009 Lemma 7.2 (Pure `R₂` successor criterion).**
In every pure-`R₂` presentation `presents (· ≤ 2) false rows`,
`rows 1 α (α + 1)` holds iff `α` is a limit ordinal and every proper `<₂`-predecessor `β <₂ α`
has cofinally many `<₂`-targets below `α`. -/
theorem pureR2_rowOne_succ_iff (hR : presents (· ≤ 2) false rows) (α : Ord) :
    rows 1 α (α + 1) ↔
      Order.IsSuccLimit α ∧
        ∀ β < α, rows 2 β α → ∀ u < α, ∃ γ, u < γ ∧ γ < α ∧ rows 2 β γ := by
  have hag := RnWilken313.agree hR
  rw [hag.1, hag.2, R1_successor_iff_limit_suprema]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h β hβα h2β u huα
    exact secondSuccessors_above_cut α β u (h β hβα h2β) huα
  · intro h β hβα h2β
    refine ⟨fun y hy => hy.1.le, fun u hu => ?_⟩
    by_contra hlt
    obtain ⟨γ, huγ, hγα, h2γ⟩ := h β hβα h2β u (lt_of_not_ge hlt)
    have hγmem : γ ∈ Alexander313.Wilken.PureRelations.SecondSuccessorsBelow α β :=
      ⟨hγα, h2γ⟩
    exact huγ.not_ge (hu hγmem)

/-- **Isolated `<₂`-targets have no proper `<₁`-successors.**
If `β <₂ α` has bounded `<₂`-targets below `α`, then `∀ y > α, ¬ rows 1 α y`. -/
theorem not_rowOne_of_isolated_rowTwo_target (hR : presents (· ≤ 2) false rows) {α β u : Ord}
    (hβα : β < α) (h2 : rows 2 β α) (huα : u < α)
    (hisol : ∀ γ, u < γ → γ < α → ¬ rows 2 β γ) :
    ∀ y, α < y → ¬ rows 1 α y := by
  intro y hy hr
  have hsucc : rows 1 α (α + 1) :=
    rows1_between hR (lt_add_one α).le (Order.add_one_le_iff.2 hy) hr
  obtain ⟨-, hcof⟩ := (pureR2_rowOne_succ_iff hR α).mp hsucc
  obtain ⟨γ, huγ, hγα, h2γ⟩ := hcof β hβα h2 u huα
  exact hisol γ huγ hγα h2γ

/-- Every limit ordinal with no proper `<₂`-predecessors satisfies `rows 1 α (α + 1)`. -/
theorem rowOne_succ_of_limit_no_rowTwo_pred (hR : presents (· ≤ 2) false rows) {α : Ord}
    (hlim : Order.IsSuccLimit α) (hno : ∀ β < α, ¬ rows 2 β α) :
    rows 1 α (α + 1) :=
  (pureR2_rowOne_succ_iff hR α).mpr ⟨hlim, fun β hβα h2 => absurd h2 (hno β hβα)⟩

/-- Every `≤₁`-minimal limit ordinal satisfies `rows 1 α (α + 1)`. -/
theorem rowOne_succ_of_limit_min1 (hR : presents (· ≤ 2) false rows) {α : Ord}
    (hlim : Order.IsSuccLimit α) (hmin : Min1 (rows 1) α) :
    rows 1 α (α + 1) :=
  rowOne_succ_of_limit_no_rowTwo_pred hR hlim fun β hβα h2 =>
    hmin β hβα (rows2_rows1 hR h2)

/-- **Global exclusion of limit hard walls of hard walls (all of `Ord`).**
In pure `R₂`, no strict limit of hard walls is a hard wall anywhere in `Ord`.
(Removes the `< coreBound` restriction noted in `RnKappaIndex.lean`.) -/
theorem not_hardWall_of_limitOfWalls (hR : presents (· ≤ 2) false rows) {σ : Ord}
    (hL : LimitOfWalls (rows 1) σ) : ¬ HardWall rows σ := by
  have hmin : Min1 (rows 1) σ := by
    intro u hu hr
    obtain ⟨H, huH, hHσ, hWH⟩ := hL.2 u hu
    exact hWH u huH.le σ hHσ hr
  have hlim : Order.IsSuccLimit σ :=
    Ordinal.isSuccLimit_iff.mpr ⟨hL.1.ne', fun b hcov => by
      obtain ⟨H, hbH, hHσ, -⟩ := hL.2 b hcov.lt
      exact hcov.2 hbH hHσ⟩
  have hsucc : rows 1 σ (σ + 1) := rowOne_succ_of_limit_min1 hR hlim hmin
  intro hW
  exact hW σ le_rfl (σ + 1) (lt_add_one σ) hsucc

/-- **Exact Hard-Wall / `lh(κ)` Limit Dichotomy in Pure `R₂`.**
A hard wall `H` (equivalently `H = lh(κ)` for `Min1 (rows 1) κ`) is a limit ordinal if and only
if it has a proper `<₂`-predecessor `β <₂ H` whose `<₂`-targets below `H` are bounded. -/
theorem hardWall_isLimit_iff_isolated_rowTwo_pred (hR : presents (· ≤ 2) false rows) {H : Ord}
    (hW : HardWall rows H) :
    Order.IsSuccLimit H ↔
      ∃ β < H, rows 2 β H ∧ ∃ u < H, ∀ γ, u < γ → γ < H → ¬ rows 2 β γ := by
  constructor
  · intro hlim
    have hnot : ¬ rows 1 H (H + 1) := hW H le_rfl (H + 1) (lt_add_one H)
    rw [pureR2_rowOne_succ_iff hR H] at hnot
    push Not at hnot
    exact hnot hlim
  · rintro ⟨β, hβH, h2, -⟩
    exact strict_higher_row_target_isLimit hR (le_refl 2) (by decide) hβH h2

end Lemma32PureR2

/-! ### 5. Wilken 2021 Equation (1) — Unique Maximal Tracking-Sequence Decomposition -/

section TrackingSequences

/-- No nonzero ordinal `γ ≤ B` has cofinally many proper `<₂`-predecessors. -/
def NoCofinalRowTwoBelow (R : Rows) (B : Ord) : Prop :=
  ∀ γ ≤ B, 0 < γ → ¬ ∀ u < γ, ∃ β, u < β ∧ β < γ ∧ R 2 β γ

/-- `cs` is a maximal greatest-`<₂`-predecessor chain ending at `α`:
`cs = [α₁, …, α_n]` with `α_n = α`, `α₁` having no proper `<₂`-predecessor, and each `α_i`
being the greatest proper `<₂`-predecessor of `α_{i+1}`. -/
def IsMaxRowTwoChain (R : Rows) (cs : List Ord) (α : Ord) : Prop :=
  ∃ hne : cs ≠ [],
    cs.getLast hne = α ∧
    (∀ x < cs.head hne, ¬ R 2 x (cs.head hne)) ∧
    ∀ (i : ℕ) (hi : i + 1 < cs.length),
      IsGreatest {x | x < cs[i + 1] ∧ R 2 x cs[i + 1]} cs[i]

/-- Full **Wilken 2021 eq. (1)** tracking-sequence decomposition `(α₀, cs)` of `α`:
`α₀` is the unique `≤₁`-minimal root of `α₁ = cs.head`, `cs = [α₁, …, α_n]` is the maximal
greatest-`<₂`-predecessor chain ending at `α`, and whenever `2 ≤ cs.length` we have `α₀ < α₁`. -/
def IsTrackingDecomposition (R : Rows) (α₀ : Ord) (cs : List Ord) (α : Ord) : Prop :=
  IsMaxRowTwoChain R cs α ∧
  ∃ hne : cs ≠ [],
    Min1 (R 1) α₀ ∧ R 1 α₀ (cs.head hne) ∧ α₀ = root (R 1) (cs.head hne) ∧
    (2 ≤ cs.length → α₀ < cs.head hne)

variable {R : Rows} {A : ℕ → Prop} {ad : Bool}

/-- Existence of a maximal greatest-`<₂`-predecessor chain for every `α` with
`NoCofinalRowTwoBelow R α`. -/
theorem exists_maxRowTwoChain (hR : presents A ad R) (h1 : A 1) (h2 : A 2) {α : Ord}
    (hnc : NoCofinalRowTwoBelow R α) :
    ∃ cs : List Ord, IsMaxRowTwoChain R cs α := by
  induction α using Ordinal.lt_wf.induction with
  | h α ih =>
    by_cases hpred : ∃ β < α, R 2 β α
    · have hα0 : 0 < α := by
        obtain ⟨β, hβα, -⟩ := hpred
        exact lt_of_le_of_lt zero_le hβα
      obtain ⟨β, hβ⟩ := exists_greatest_rowTwo_pred hR h1 h2 hpred (hnc α le_rfl hα0)
      have hβα : β < α := hβ.1.1
      obtain ⟨cs, hne, hlast, hhead, hstep⟩ :=
        ih β hβα (fun γ hγ hγ0 => hnc γ (hγ.trans hβα.le) hγ0)
      refine ⟨cs ++ [α], List.append_ne_nil_of_right_ne_nil cs (List.cons_ne_nil _ _), ?_, ?_, ?_⟩
      · simp
      · simpa [List.head_append_of_ne_nil hne] using hhead
      · intro i hi
        have hlen : (cs ++ [α]).length = cs.length + 1 := by simp
        rw [hlen] at hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi1 | heq
        · have hget1 : (cs ++ [α])[i] = cs[i] := List.getElem_append_left (Nat.lt_of_succ_lt hi1)
          have hget2 : (cs ++ [α])[i + 1] = cs[i + 1] := List.getElem_append_left hi1
          simpa only [hget1, hget2] using hstep i hi1
        · have hpos : 0 < cs.length := List.length_pos_of_ne_nil hne
          have hi_lt : i < cs.length := by omega
          have hi_eq : i = cs.length - 1 := by omega
          have hget1 : (cs ++ [α])[i] = cs.getLast hne := by
            rw [List.getElem_append_left hi_lt, List.getLast_eq_getElem]
            congr 1
          have hget2 : (cs ++ [α])[i + 1] = α := by
            simp [heq]
          rw [hget1, hget2, hlast]
          exact hβ
    · push Not at hpred
      refine ⟨[α], List.cons_ne_nil _ _, rfl, hpred, ?_⟩
      intro i hi
      simp at hi

/-- Uniqueness of the maximal greatest-`<₂`-predecessor chain ending at `α`. -/
theorem IsMaxRowTwoChain.unique {cs₁ cs₂ : List Ord} {α : Ord}
    (h₁ : IsMaxRowTwoChain R cs₁ α) (h₂ : IsMaxRowTwoChain R cs₂ α) :
    cs₁ = cs₂ := by
  induction cs₁ using List.reverseRecOn generalizing cs₂ α with
  | nil =>
    obtain ⟨hne, -⟩ := h₁
    exact absurd rfl hne
  | append_singleton p₁ a₁ ih =>
    obtain ⟨hne₁, hlast₁, hhead₁, hstep₁⟩ := h₁
    obtain ⟨hne₂, hlast₂, hhead₂, hstep₂⟩ := h₂
    have ha₁ : a₁ = α := by simpa using hlast₁
    subst a₁
    induction cs₂ using List.reverseRecOn with
    | nil => exact absurd rfl hne₂
    | append_singleton p₂ a₂ _ =>
      have ha₂ : a₂ = α := by simpa using hlast₂
      subst a₂
      cases p₁ with
      | nil =>
        cases p₂ with
        | nil => rfl
        | cons x xs =>
          have hlast_idx : (x :: xs).length - 1 + 1 < (x :: xs ++ [α]).length := by simp
          have hgt := hstep₂ ((x :: xs).length - 1) hlast_idx
          have hget2 : (x :: xs ++ [α])[(x :: xs).length - 1 + 1] = α := by simp
          rw [hget2] at hgt
          have hno : ∀ y < α, ¬ R 2 y α := by simpa using hhead₁
          exact absurd hgt.1.2 (hno _ hgt.1.1)
      | cons y ys =>
        cases p₂ with
        | nil =>
          have hlast_idx : (y :: ys).length - 1 + 1 < (y :: ys ++ [α]).length := by simp
          have hgt := hstep₁ ((y :: ys).length - 1) hlast_idx
          have hget2 : (y :: ys ++ [α])[(y :: ys).length - 1 + 1] = α := by simp
          rw [hget2] at hgt
          have hno : ∀ z < α, ¬ R 2 z α := by simpa using hhead₂
          exact absurd hgt.1.2 (hno _ hgt.1.1)
        | cons x xs =>
          let q₁ := y :: ys
          let q₂ := x :: xs
          have hq₁ne : q₁ ≠ [] := List.cons_ne_nil _ _
          have hq₂ne : q₂ ≠ [] := List.cons_ne_nil _ _
          have hi₁ : q₁.length - 1 + 1 < (q₁ ++ [α]).length := by simp [q₁]
          have hi₂ : q₂.length - 1 + 1 < (q₂ ++ [α]).length := by simp [q₂]
          have hgt₁ := hstep₁ (q₁.length - 1) hi₁
          have hgt₂ := hstep₂ (q₂.length - 1) hi₂
          have hget1a : (q₁ ++ [α])[q₁.length - 1] = q₁.getLast hq₁ne := by
            rw [List.getElem_append_left (by simp [q₁]), List.getLast_eq_getElem]
          have hget1b : (q₁ ++ [α])[q₁.length - 1 + 1] = α := by simp [q₁]
          have hget2a : (q₂ ++ [α])[q₂.length - 1] = q₂.getLast hq₂ne := by
            rw [List.getElem_append_left (by simp [q₂]), List.getLast_eq_getElem]
          have hget2b : (q₂ ++ [α])[q₂.length - 1 + 1] = α := by simp [q₂]
          rw [hget1a, hget1b] at hgt₁
          rw [hget2a, hget2b] at hgt₂
          have hpred_eq : q₁.getLast hq₁ne = q₂.getLast hq₂ne := hgt₁.unique hgt₂
          have hsub₁ : IsMaxRowTwoChain R q₁ (q₁.getLast hq₁ne) := by
            refine ⟨hq₁ne, rfl, ?_, ?_⟩
            · simpa [q₁] using hhead₁
            · intro i hi
              have hi' : i + 1 < (q₁ ++ [α]).length := by simp; omega
              have h1 := hstep₁ i hi'
              have hg1 : (q₁ ++ [α])[i] = q₁[i] := List.getElem_append_left (Nat.lt_of_succ_lt hi)
              have hg2 : (q₁ ++ [α])[i + 1] = q₁[i + 1] := List.getElem_append_left hi
              simp only [q₁] at hg1 hg2
              simpa only [hg1, hg2] using h1
          have hsub₂ : IsMaxRowTwoChain R q₂ (q₁.getLast hq₁ne) := by
            refine ⟨hq₂ne, hpred_eq.symm, ?_, ?_⟩
            · simpa [q₂] using hhead₂
            · intro i hi
              have hi' : i + 1 < (q₂ ++ [α]).length := by simp; omega
              have h2 := hstep₂ i hi'
              have hg1 : (q₂ ++ [α])[i] = q₂[i] := List.getElem_append_left (Nat.lt_of_succ_lt hi)
              have hg2 : (q₂ ++ [α])[i + 1] = q₂[i + 1] := List.getElem_append_left hi
              simp only [q₂] at hg1 hg2
              simpa only [hg1, hg2] using h2
          have hpeq : q₁ = q₂ := ih hsub₁ hsub₂
          exact congrArg (· ++ [α]) hpeq

/-- **Unique maximal `<₂`-chain for every `α` with `NoCofinalRowTwoBelow R α`.** -/
theorem existsUnique_maxRowTwoChain (hR : presents A ad R) (h1 : A 1) (h2 : A 2) {α : Ord}
    (hnc : NoCofinalRowTwoBelow R α) :
    ∃! cs : List Ord, IsMaxRowTwoChain R cs α := by
  obtain ⟨cs, hcs⟩ := exists_maxRowTwoChain hR h1 h2 hnc
  exact ⟨cs, hcs, fun cs' hcs' => hcs'.unique hcs⟩

private lemma laws_of_presents (hR : presents A ad R) (h1 : A 1) : Laws (R 1) :=
  ⟨fun a => row_reflexive hR one_pos h1 a,
   fun h => ((hR.2 1 one_pos h1 _ _).mp h).1,
   fun {a b c} hab hbc => by
     have hA := (hR.2 1 one_pos h1 a b).mp hab
     have hB := (hR.2 1 one_pos h1 b c).mp hbc
     refine (hR.2 1 one_pos h1 a c).mpr ⟨hA.1.trans hB.1, fun blocks hlen n p hs v hv => ?_⟩
     exact (hA.2 blocks hlen n p hs v hv).trans
       (hB.2 blocks hlen n p hs v (fun i hi => (hv i hi).trans_le hA.1)),
   fun h hab hbc => rowOne_between hR h1 hab hbc h⟩

/-- **Wilken 2021 Equation (1) — Unique Maximal Tracking-Sequence Decomposition (general form).**
For any `presents A ad R` with `A 1, A 2` and any `α` with `NoCofinalRowTwoBelow R α`, there is a
unique pair `(α₀, cs)` with `IsTrackingDecomposition R α₀ cs α`. In particular, whenever
`2 ≤ cs.length`, we have strictly `α₀ <₁ cs[0] <₂ cs[1] <₂ … <₂ α`. -/
theorem existsUnique_tracking_decomposition (hR : presents A ad R) (h1 : A 1) (h2 : A 2)
    {α : Ord} (hnc : NoCofinalRowTwoBelow R α) :
    ∃! p : Ord × List Ord, IsTrackingDecomposition R p.1 p.2 α := by
  have hL := laws_of_presents hR h1
  obtain ⟨cs, hcs, hcs_uniq⟩ := existsUnique_maxRowTwoChain hR h1 h2 hnc
  have ⟨hne, hlast, hhead, hstep⟩ := hcs
  let α₀ := root (R 1) (cs.head hne)
  have hstrict : 2 ≤ cs.length → α₀ < cs.head hne := by
    intro hlen
    have hlt_le : α₀ ≤ cs.head hne := hL.le (root_mem hL (cs.head hne))
    refine lt_of_le_of_ne hlt_le fun heq => ?_
    have hgt := hstep 0 hlen
    have h0 : cs[0] = cs.head hne := (List.head_eq_getElem hne).symm
    rw [h0] at hgt
    have hmin_head : Min1 (R 1) (cs.head hne) := heq ▸ root_min hL (cs.head hne)
    exact not_rowTwo_of_min1 hR h1 h2 hmin_head hgt.1.1 hgt.1.2
  refine ⟨(α₀, cs), ⟨hcs, hne, root_min hL _, root_mem hL _, rfl, hstrict⟩, ?_⟩
  rintro ⟨α₀', cs'⟩ ⟨hcs', hne', -, -, hroot', -⟩
  have hceq : cs' = cs := hcs_uniq cs' hcs'
  subst hceq
  exact Prod.ext hroot' rfl

/-- In every pure-`R₂` presentation, no nonzero ordinal `≤ coreBound * ω ^ ω` has cofinally many
proper `<₂`-predecessors. -/
theorem pureR2_noCofinalRowTwo_through_omega_pow_omega {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {α : Ord} (hα : α ≤ coreBound * ω ^ ω) :
    NoCofinalRowTwoBelow rows α := by
  intro γ hγα hγ0 hcof
  have hagR := RnWilken313.agree hR
  have hagS := RnWilken313.agree S2_presents
  have hcofS : ∀ q < γ, ∃ x, q < x ∧ x < γ ∧ S2 2 x γ := by
    intro q hq
    obtain ⟨x, hqx, hxγ, hx2⟩ := hcof q hq
    refine ⟨x, hqx, hxγ, ?_⟩
    rw [hagS.2, ← hagR.2]
    exact hx2
  exact (coreBound_mul_omega_pow_omega_lt_of_cofinal_rowTwo hγ0 hcofS).not_ge (hγα.trans hα)

/-- **Unconditional Wilken 2021 eq. (1) in pure `R₂` through `coreBound * ω ^ ω`.**
Every ordinal `α ≤ coreBound * ω ^ ω` (including all of `Core(R₂)` and all finite-power
beyond-core forks) has a unique maximal tracking-sequence decomposition in pure `R₂`. -/
theorem pureR2_existsUnique_tracking_decomposition_through_omega_pow_omega {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {α : Ord} (hα : α ≤ coreBound * ω ^ ω) :
    ∃! p : Ord × List Ord, IsTrackingDecomposition rows p.1 p.2 α :=
  existsUnique_tracking_decomposition hR (by decide) (by decide)
    (pureR2_noCofinalRowTwo_through_omega_pow_omega hR hα)

end TrackingSequences

/-! ### 6. Pure-`R₃` Transfer through `coreBound * ω ^ ω` -/

section PureR3Transfer

/-- **Pure-`R₃` transfer of Wilken Lemma 3.2(2) below `coreBound * ω ^ ω`.**
In every pure-`R₃` presentation `presents (· ≤ 3) false R`, for every `α < coreBound * ω ^ ω`,
`R 1 α (α + 1)` holds iff `α` is a limit ordinal and every proper `<₂`-predecessor `β <₂ α`
has cofinally many `<₂`-targets below `α`. -/
theorem pureR3_rowOne_succ_iff_below_omega_pow_omega {R : Rows}
    (hR : presents (· ≤ 3) false R) {α : Ord} (hα : α < coreBound * ω ^ ω) :
    R 1 α (α + 1) ↔
      Order.IsSuccLimit α ∧
        ∀ β < α, R 2 β α → ∀ u < α, ∃ γ, u < γ ∧ γ < α ∧ R 2 β γ := by
  have hsucc_le : α + 1 ≤ Order.succ (coreBound * ω ^ ω) :=
    Order.succ_le_succ hα.le
  have hα_le : α ≤ Order.succ (coreBound * ω ^ ω) :=
    hα.le.trans (Order.le_succ _)
  rw [agreement_through_coreBound_mul_omega_pow_omega hR (α + 1) hsucc_le 1 (by decide) α,
    pureR2_rowOne_succ_iff S2_presents α]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h β hβα h2R u huα
    have h2S : S2 2 β α :=
      (agreement_through_coreBound_mul_omega_pow_omega hR α hα_le 2 le_rfl β).mp h2R
    obtain ⟨γ, huγ, hγα, h2γS⟩ := h β hβα h2S u huα
    have hγ_le : γ ≤ Order.succ (coreBound * ω ^ ω) := hγα.le.trans hα_le
    exact ⟨γ, huγ, hγα,
      (agreement_through_coreBound_mul_omega_pow_omega hR γ hγ_le 2 le_rfl β).mpr h2γS⟩
  · intro h β hβα h2S u huα
    have h2R : R 2 β α :=
      (agreement_through_coreBound_mul_omega_pow_omega hR α hα_le 2 le_rfl β).mpr h2S
    obtain ⟨γ, huγ, hγα, h2γR⟩ := h β hβα h2R u huα
    have hγ_le : γ ≤ Order.succ (coreBound * ω ^ ω) := hγα.le.trans hα_le
    exact ⟨γ, huγ, hγα,
      (agreement_through_coreBound_mul_omega_pow_omega hR γ hγ_le 2 le_rfl β).mp h2γR⟩

/-- In every pure-`R₃` presentation, no ordinal `≤ coreBound * ω ^ ω` has cofinally many proper
`<₂`-predecessors. -/
theorem pureR3_noCofinalRowTwo_through_omega_pow_omega {R : Rows}
    (hR : presents (· ≤ 3) false R) {α : Ord} (hα : α ≤ coreBound * ω ^ ω) :
    NoCofinalRowTwoBelow R α := by
  intro γ hγα hγ0 hcof
  have hγ_le : γ ≤ Order.succ (coreBound * ω ^ ω) := (hγα.trans hα).trans (Order.le_succ _)
  have hcofS : ∀ u < γ, ∃ β, u < β ∧ β < γ ∧ S2 2 β γ := by
    intro u hu
    obtain ⟨β, huβ, hβγ, h2⟩ := hcof u hu
    exact ⟨β, huβ, hβγ,
      (agreement_through_coreBound_mul_omega_pow_omega hR γ hγ_le 2 le_rfl β).mp h2⟩
  exact pureR2_noCofinalRowTwo_through_omega_pow_omega S2_presents hα γ hγα hγ0 hcofS

/-- **Pure-`R₃` transfer of Wilken 2021 eq. (1) through `coreBound * ω ^ ω`.**
In every pure-`R₃` presentation `presents (· ≤ 3) false R`, every `α ≤ coreBound * ω ^ ω` has a
unique maximal tracking-sequence decomposition, and it coincides identically with the canonical
pure-`R₂` (`S2`) tracking-sequence decomposition. -/
theorem pureR3_existsUnique_tracking_decomposition_through_omega_pow_omega {R : Rows}
    (hR : presents (· ≤ 3) false R) {α : Ord} (hα : α ≤ coreBound * ω ^ ω) :
    (∃! p : Ord × List Ord, IsTrackingDecomposition R p.1 p.2 α) ∧
    ∀ p : Ord × List Ord, IsTrackingDecomposition R p.1 p.2 α ↔
      IsTrackingDecomposition S2 p.1 p.2 α := by
  have huniqR := existsUnique_tracking_decomposition hR (by decide) (by decide)
    (pureR3_noCofinalRowTwo_through_omega_pow_omega hR hα)
  have hle_of_chain : ∀ {rows' : Rows} {cs : List Ord} (hcs : IsMaxRowTwoChain rows' cs α),
      ∀ i (hi : i < cs.length), cs[i] ≤ α := by
    intro rows' cs ⟨hne, hlast, _, hstep⟩
    have hmono : ∀ d, ∀ i (hi : i + d < cs.length), cs[i] ≤ cs[i + d] := by
      intro d
      induction d with
      | zero => intro i _; exact le_rfl
      | succ d ih =>
        intro i hi
        have h1 := ih i (by omega)
        have h2 := (hstep (i + d) hi).1.1.le
        exact h1.trans h2
    intro i hi
    have hpos : 0 < cs.length := List.length_pos_of_ne_nil hne
    have hle_last : cs[i] ≤ cs[cs.length - 1] := by
      have h := hmono (cs.length - 1 - i) i (by omega)
      have heq : i + (cs.length - 1 - i) = cs.length - 1 := by omega
      simpa [heq] using h
    have hlast_eq : cs[cs.length - 1] = α := by
      rw [← List.getLast_eq_getElem hne, hlast]
    rwa [hlast_eq] at hle_last
  have hchain_iff : ∀ cs : List Ord, IsMaxRowTwoChain R cs α ↔ IsMaxRowTwoChain S2 cs α := by
    intro cs
    constructor
    · intro hcs
      have hle := hle_of_chain hcs
      obtain ⟨hne, hlast, hhead, hstep⟩ := hcs
      have hhead_le : cs.head hne ≤ Order.succ (coreBound * ω ^ ω) := by
        rw [List.head_eq_getElem]
        exact ((hle 0 (List.length_pos_of_ne_nil hne)).trans hα).trans (Order.le_succ _)
      refine ⟨hne, hlast, ?_, ?_⟩
      · intro x hx h2S
        exact hhead x hx ((agreement_through_coreBound_mul_omega_pow_omega hR _ hhead_le 2 le_rfl x).mpr h2S)
      · intro i hi
        have hci_le : cs[i + 1] ≤ Order.succ (coreBound * ω ^ ω) :=
          ((hle (i + 1) hi).trans hα).trans (Order.le_succ _)
        have hag := agreement_through_coreBound_mul_omega_pow_omega hR cs[i + 1] hci_le 2 le_rfl
        have hgt := hstep i hi
        exact ⟨⟨hgt.1.1, (hag cs[i]).mp hgt.1.2⟩,
          fun x hx => hgt.2 ⟨hx.1, (hag x).mpr hx.2⟩⟩
    · intro hcs
      have hle := hle_of_chain hcs
      obtain ⟨hne, hlast, hhead, hstep⟩ := hcs
      have hhead_le : cs.head hne ≤ Order.succ (coreBound * ω ^ ω) := by
        rw [List.head_eq_getElem]
        exact ((hle 0 (List.length_pos_of_ne_nil hne)).trans hα).trans (Order.le_succ _)
      refine ⟨hne, hlast, ?_, ?_⟩
      · intro x hx h2R
        exact hhead x hx ((agreement_through_coreBound_mul_omega_pow_omega hR _ hhead_le 2 le_rfl x).mp h2R)
      · intro i hi
        have hci_le : cs[i + 1] ≤ Order.succ (coreBound * ω ^ ω) :=
          ((hle (i + 1) hi).trans hα).trans (Order.le_succ _)
        have hag := agreement_through_coreBound_mul_omega_pow_omega hR cs[i + 1] hci_le 2 le_rfl
        have hgt := hstep i hi
        exact ⟨⟨hgt.1.1, (hag cs[i]).mpr hgt.1.2⟩,
          fun x hx => hgt.2 ⟨hx.1, (hag x).mp hx.2⟩⟩
  refine ⟨huniqR, fun ⟨α₀, cs⟩ => ?_⟩
  have hroot_eq : ∀ (hne : cs ≠ []), cs.head hne ≤ coreBound * ω ^ ω →
      root (R 1) (cs.head hne) = root (S2 1) (cs.head hne) := by
    intro hne hle
    have hle' : cs.head hne ≤ Order.succ (coreBound * ω ^ ω) := hle.trans (Order.le_succ _)
    have hset : {κ | R 1 κ (cs.head hne)} = {κ | S2 1 κ (cs.head hne)} := by
      ext κ
      exact agreement_through_coreBound_mul_omega_pow_omega hR (cs.head hne) hle' 1 (by decide) κ
    simp [root, hset]
  constructor
  · rintro ⟨hcs, hne, hmin, h1, hroot, hstrict⟩
    have hhead_le : cs.head hne ≤ coreBound * ω ^ ω := by
      rw [List.head_eq_getElem]
      exact (hle_of_chain hcs 0 (List.length_pos_of_ne_nil hne)).trans hα
    have hhead_le' : cs.head hne ≤ Order.succ (coreBound * ω ^ ω) := hhead_le.trans (Order.le_succ _)
    have hα₀_le : α₀ ≤ Order.succ (coreBound * ω ^ ω) :=
      (((hR.2 1 one_pos (by decide) α₀ (cs.head hne)).mp h1).1).trans hhead_le'
    refine ⟨(hchain_iff cs).mp hcs, hne, ?_, ?_, ?_, hstrict⟩
    · intro u hu h1S
      exact hmin u hu ((agreement_through_coreBound_mul_omega_pow_omega hR α₀ hα₀_le 1 (by decide) u).mpr h1S)
    · exact (agreement_through_coreBound_mul_omega_pow_omega hR _ hhead_le' 1 (by decide) α₀).mp h1
    · rw [hroot, hroot_eq hne hhead_le]
  · rintro ⟨hcs, hne, hmin, h1, hroot, hstrict⟩
    have hhead_le : cs.head hne ≤ coreBound * ω ^ ω := by
      rw [List.head_eq_getElem]
      exact (hle_of_chain hcs 0 (List.length_pos_of_ne_nil hne)).trans hα
    have hhead_le' : cs.head hne ≤ Order.succ (coreBound * ω ^ ω) := hhead_le.trans (Order.le_succ _)
    have hα₀_le : α₀ ≤ Order.succ (coreBound * ω ^ ω) :=
      (((S2_presents.2 1 one_pos (by decide) α₀ (cs.head hne)).mp h1).1).trans hhead_le'
    refine ⟨(hchain_iff cs).mpr hcs, hne, ?_, ?_, ?_, hstrict⟩
    · intro u hu h1R
      exact hmin u hu ((agreement_through_coreBound_mul_omega_pow_omega hR α₀ hα₀_le 1 (by decide) u).mp h1R)
    · exact (agreement_through_coreBound_mul_omega_pow_omega hR _ hhead_le' 1 (by decide) α₀).mpr h1
    · rw [hroot, ← hroot_eq hne hhead_le]

end PureR3Transfer

end LogicUnity.CrossRepo.RnCarlsonWilkenTracking

#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.rowTwo_source_cofinal_rowOne
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.exists_rowOne_chain_of_rowTwo
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.not_rowTwo_of_min1
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.rowOne_closed_left
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.rowTwo_closed_left
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.exists_greatest_rowTwo_pred
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.rowTwo_pred_trichotomy
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.pureR1_rowOne_succ_iff
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.r1calc_zero_not_succ
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.r1calc_one_not_succ
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.r1calc_omega_succ
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.r1calc_omega_plus_one_not_succ
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.r1calc_omega_sq_succ
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.r1calc_omega_sq_plus_3_not_succ
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.r1calc_omega_pow_omega_succ
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.pureR2_rowOne_succ_iff
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.not_rowOne_of_isolated_rowTwo_target
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.rowOne_succ_of_limit_no_rowTwo_pred
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.rowOne_succ_of_limit_min1
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.not_hardWall_of_limitOfWalls
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.hardWall_isLimit_iff_isolated_rowTwo_pred
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.exists_maxRowTwoChain
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.IsMaxRowTwoChain.unique
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.existsUnique_maxRowTwoChain
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.existsUnique_tracking_decomposition
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.pureR2_noCofinalRowTwo_through_omega_pow_omega
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.pureR2_existsUnique_tracking_decomposition_through_omega_pow_omega
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.pureR3_rowOne_succ_iff_below_omega_pow_omega
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.pureR3_noCofinalRowTwo_through_omega_pow_omega
#print axioms LogicUnity.CrossRepo.RnCarlsonWilkenTracking.pureR3_existsUnique_tracking_decomposition_through_omega_pow_omega
