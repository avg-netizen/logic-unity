-- Origin: logic-unity, module LogicUnity.CrossRepo.RnRowKComponents; 260 of 876 lines, cut by cut.py.
-- Author: Gemini Web (note A-R1136).
import LogicUnity.CrossRepo.R3FirstLaws
import LogicUnity.CrossRepo.RnCarlsonWilkenTracking

/-! # RnRowKComponents

23 of the 63 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnRowKComponents:
`rowK_preds_related`, `rowK_closed_right_of_chain`, `rowOne_closed_right`, `rowTwo_closed_right`, `MinK`,
`rootK`, `IsLhK`, `rootK_mem`, `rootK_le`, `rootK_le_self`, `rootK_minK`, `rootK_eq_self_iff`,
`rootK_eq_of_rowK`, `minK_of_minK_le`, `IsLhK.unique`, `exists_lh2_of_bddAbove_rowOne`,
`isLhK_two_self_of_min1`.
-/

namespace LogicUnity.CrossRepo.RnRowKComponents

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open LogicUnity.CrossRepo.R3FirstLaws (row_succ_respects rowTwo_closed)

open LogicUnity.CrossRepo.RnKappaIndex (Min1 IsLh root root_mem root_min)

open LogicUnity.CrossRepo.RnCarlsonWilkenTracking (not_rowTwo_of_min1)

open scoped Ordinal

section GeneralRowK

variable {R : Rows} {A : ℕ → Prop} {ad : Bool}

private lemma exists_mem_gt_of_sSup_not_mem {S : Set Ord} {b : Ord}
    (hS : S.Nonempty) (hb : b = sSup S) (hnot : b ∉ S) (hbdd : BddAbove S)
    {p : Ord} (hp : p < b) :
    ∃ x ∈ S, p < x ∧ x < b := by
  have hle_b : ∀ x ∈ S, x ≤ b := fun x hx => hb ▸ le_csSup hbdd hx
  by_contra hno
  push Not at hno
  have hle_p : ∀ x ∈ S, x ≤ p := by
    intro x hx
    have hlt : x < b := lt_of_le_of_ne (hle_b x hx) (fun h => hnot (h ▸ hx))
    by_contra hgt
    exact (hno x hx (lt_of_not_ge hgt)).not_gt hlt
  exact hp.not_ge (hb ▸ csSup_le hS hle_p)

private lemma push_lt {m n : ℕ} {bd : Ord} {w : Fin m → Ord} {v : ℕ → Ord}
    (hw : ∀ j, w j < bd) (hv : ∀ i < n, v i < bd) :
    ∀ i < m + n, push m w v i < bd := by
  intro i hi
  unfold push
  split
  · exact hw _
  · exact hv _ (by omega)

/-- **Predecessor linearity for every row `k ≥ 1`.**
If `x ≤ y`, `R k x c`, and `R k y c`, then `R k x y`. -/
theorem rowK_preds_related (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k)
    (hA : ∀ j, 1 ≤ j → j ≤ k → A j) {x y c : Ord}
    (hxy : x ≤ y) (hx : R k x c) (hy : R k y c) : R k x y := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · exact rowOne_between hR (hA 1 le_rfl le_rfl) hxy
      (presented_row_le hR (hA 1 le_rfl le_rfl) hy) hx
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hi : 0 < i := by omega
    have hAi : A i := hA i (by omega) (by omega)
    have hAs : A (i + 1) := hA (i + 1) (by omega) le_rfl
    exact row_succ_respects hR hi hAi hAs hxy hx
      (presented_row_down hR hAi hAs (Nat.le_succ i) hy)

/-- **Right-closure of `R k x ·` along `R (k - 1)`-chains for every `k ≥ 1`.**
If `S` is nonempty, bounded above, every `y ∈ S` satisfies `R k x y`, and (for `k ≥ 2`)
elements of `S` are `R (k - 1)`-related in order, then `R k x (sSup S)` (and for `k ≥ 2`,
every `y ∈ S` satisfies `R (k - 1) y (sSup S)`). -/
theorem rowK_closed_right_of_chain (hR : presents A ad R) :
    ∀ (k : ℕ), 1 ≤ k → (∀ j, 1 ≤ j → j ≤ k → A j) →
      ∀ {x : Ord} {S : Set Ord}, S.Nonempty → BddAbove S →
        (∀ y ∈ S, R k x y) →
        (2 ≤ k → ∀ y ∈ S, ∀ z ∈ S, y ≤ z → R (k - 1) y z) →
        R k x (sSup S) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hA x S hS hbdd hrel hchain
    by_cases hmem : sSup S ∈ S
    · exact hrel _ hmem
    · have hxa : x < sSup S := by
        obtain ⟨y, hy⟩ := hS
        have hxy : x ≤ y := presented_row_le hR (hA k hk le_rfl) (hrel y hy)
        have hya : y < sSup S :=
          lt_of_le_of_ne (le_csSup hbdd hy) (fun h => hmem (h ▸ hy))
        exact hxy.trans_lt hya
      have ha0 : 0 < sSup S := (zero_le : (0 : Ord) ≤ x).trans_lt hxa
      refine (hR.2 k hk (hA k hk le_rfl) x (sSup S)).mpr ⟨hxa.le, fun blocks hlen n p hs v hv => ?_⟩
      rcases blocks with _ | ⟨m, bs⟩
      · exact Iff.rfl
      · by_cases hbl : (m :: bs).length < k
        · have hj1 : 1 ≤ (m :: bs).length := by simp
          have hAj : ∀ j, 1 ≤ j → j ≤ (m :: bs).length → A j :=
            fun j hj1' hjk' => hA j hj1' (hjk'.trans hbl.le)
          have hrel_j : ∀ y ∈ S, R (m :: bs).length x y := fun y hy =>
            presented_row_down hR (hAj _ hj1 le_rfl) (hA k hk le_rfl) hbl.le (hrel y hy)
          have hchain_j : 2 ≤ (m :: bs).length → ∀ y ∈ S, ∀ z ∈ S, y ≤ z →
              R ((m :: bs).length - 1) y z := fun hj2 y hy z hz hyz =>
            presented_row_down hR (hA _ (by omega) (by omega)) (hA (k - 1) (by omega) (by omega))
              (by omega) (hchain (by omega) y hy z hz hyz)
          have hRj : R (m :: bs).length x (sSup S) :=
            ih (m :: bs).length hbl hj1 hAj hS hbdd hrel_j hchain_j
          exact ((hR.2 _ hj1 (hAj _ hj1 le_rfl) x (sSup S)).mp hRj).2 (m :: bs) le_rfl n p hs v hv
        · have hbl_eq : (m :: bs).length = k := by omega
          rcases Nat.eq_or_lt_of_le hk with rfl | hk2
          · have hbs : bs = [] := by
              cases bs with
              | nil => rfl
              | cons _ _ => simp at hbl_eq
            subst hbs
            constructor
            · rintro ⟨w, hw, hev⟩
              exact ⟨w, fun j => (hw j).trans hxa, hev⟩
            · rintro ⟨w, hw, hev⟩
              obtain ⟨z, hzS, hwz, _⟩ :=
                exists_mem_gt_of_sSup_not_mem hS rfl hmem hbdd (finite_sup_lt ha0 w hw)
              have hwz' : ∀ j, w j < z := fun j =>
                (Finset.le_sup (f := w) (Finset.mem_univ j)).trans_lt hwz
              have hz_sig : sigma R A ad z p [m] v := ⟨w, hwz', hev⟩
              exact (((hR.2 1 one_pos (hA 1 le_rfl le_rfl) x z).mp (hrel z hzS)).2
                [m] le_rfl n p hs v hv).mpr hz_sig
          · have hprev_rel : ∀ y ∈ S, R (k - 1) x y := fun y hy =>
              presented_row_down hR (hA (k - 1) (by omega) (by omega)) (hA k hk le_rfl)
                (by omega) (hrel y hy)
            have hprev_chain : 2 ≤ k - 1 → ∀ y ∈ S, ∀ z ∈ S, y ≤ z → R (k - 1 - 1) y z :=
              fun hk3 y hy z hz hyz =>
                presented_row_down hR (hA _ (by omega) (by omega))
                  (hA (k - 1) (by omega) (by omega)) (by omega) (hchain hk2 y hy z hz hyz)
            have hprev : R (k - 1) x (sSup S) :=
              ih (k - 1) (by omega) (by omega) (fun j hj1 hjk => hA j hj1 (by omega))
                hS hbdd hprev_rel hprev_chain
            have Hprev := (hR.2 (k - 1) (by omega) (hA (k - 1) (by omega) (by omega)) x (sSup S)).mp hprev
            have hs' : p.inScope (bs.sum + (m + n)) := by
              have : bs.sum + (m + n) = (m :: bs).sum + n := by simp; omega
              rw [this]; exact hs
            have hbs_len : bs.length ≤ k - 1 := by simp at hbl_eq; omega
            constructor
            · rintro ⟨w, hw, hnot⟩
              refine ⟨w, fun j => (hw j).trans hxa, fun ha_bs => hnot ?_⟩
              exact (Hprev.2 bs hbs_len (m + n) p hs' (push m w v) (push_lt hw hv)).mpr ha_bs
            · rintro ⟨w, hw, hnot⟩
              obtain ⟨z, hzS, hwz, hza⟩ :=
                exists_mem_gt_of_sSup_not_mem hS rfl hmem hbdd (finite_sup_lt ha0 w hw)
              have hwz' : ∀ j, w j < z := fun j =>
                (Finset.le_sup (f := w) (Finset.mem_univ j)).trans_lt hwz
              -- Show `R (k - 1) z (sSup S)` using the tail `S' := {u ∈ S | z ≤ u}`
              let S' : Set Ord := {u ∈ S | z ≤ u}
              have hS'_ne : S'.Nonempty := ⟨z, hzS, le_rfl⟩
              have hS'_bdd : BddAbove S' := hbdd.mono (fun _ hu => hu.1)
              have hS'_sup : sSup S' = sSup S := by
                apply le_antisymm
                · exact csSup_le hS'_ne (fun u hu => le_csSup hbdd hu.1)
                · refine csSup_le hS (fun u hu => ?_)
                  rcases le_or_gt z u with hzu | huz
                  · exact le_csSup hS'_bdd ⟨hu, hzu⟩
                  · exact huz.le.trans (le_csSup hS'_bdd ⟨hzS, le_rfl⟩)
              have hRz : R (k - 1) z (sSup S) := by
                rw [← hS'_sup]
                exact ih (k - 1) (by omega) (by omega) (fun j hj1 hjk => hA j hj1 (by omega))
                  hS'_ne hS'_bdd
                  (fun u hu => hchain hk2 z hzS u hu.1 hu.2)
                  (fun hk3 u hu u' hu' huu' =>
                    presented_row_down hR (hA _ (by omega) (by omega))
                      (hA (k - 1) (by omega) (by omega)) (by omega)
                      (hchain hk2 u hu.1 u' hu'.1 huu'))
              have Hza := (hR.2 (k - 1) (by omega) (hA (k - 1) (by omega) (by omega)) z (sSup S)).mp hRz
              have hvz : ∀ i < n, v i < z := fun i hi =>
                (hv i hi).trans_le (presented_row_le hR (hA k hk le_rfl) (hrel z hzS))
              have hz_sig : sigma R A ad z p (m :: bs) v :=
                ⟨w, hwz', fun hz_bs => hnot
                  ((Hza.2 bs hbs_len (m + n) p hs' (push m w v) (push_lt hwz' hvz)).mp hz_bs)⟩
              exact (((hR.2 k hk (hA k hk le_rfl) x z).mp (hrel z hzS)).2
                (m :: bs) hlen n p hs v hv).mpr hz_sig

private theorem rowK_refl (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k) (hAk : A k) (x : Ord) :
    R k x x :=
  (hR.2 k hk hAk x x).mpr ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

/-- **Unconditional right-closure of `R 1 x ·`** (no chain hypothesis needed). -/
theorem rowOne_closed_right (hR : presents A ad R) (h1 : A 1) {x : Ord} {S : Set Ord}
    (hS : S.Nonempty) (hbdd : BddAbove S) (hrel : ∀ y ∈ S, R 1 x y) :
    R 1 x (sSup S) :=
  rowK_closed_right_of_chain hR 1 le_rfl
    (fun j hj1 hj2 => by
      have hj : j = 1 := by omega
      rw [hj]; exact h1)
    hS hbdd hrel (fun h => by omega)

/-- **Unconditional right-closure of `R 2 x ·`** (no chain hypothesis needed; wraps `rowTwo_closed`). -/
theorem rowTwo_closed_right (hR : presents A ad R) (h1 : A 1) (h2 : A 2) {x : Ord} {S : Set Ord}
    (hS : S.Nonempty) (hbdd : BddAbove S) (hrel : ∀ y ∈ S, R 2 x y) :
    R 2 x (sSup S) := by
  by_cases hmem : sSup S ∈ S
  · exact hrel _ hmem
  · have hxa : x < sSup S := by
      obtain ⟨y, hy⟩ := hS
      exact (presented_row_le hR h2 (hrel y hy)).trans_lt
        (lt_of_le_of_ne (le_csSup hbdd hy) (fun h => hmem (h ▸ hy)))
    have hlim : Order.IsSuccLimit (sSup S) := by
      refine ⟨not_isMin_iff.2 ⟨0, (zero_le : (0 : Ord) ≤ x).trans_lt hxa⟩, ?_⟩
      intro b hb
      obtain ⟨z, hzS, hbz, hza⟩ := exists_mem_gt_of_sSup_not_mem hS rfl hmem hbdd hb.lt
      exact hb.2 hbz hza
    exact rowTwo_closed hR h1 h2 hxa hlim fun y hy => by
      obtain ⟨z, hzS, hyz, hza⟩ := exists_mem_gt_of_sSup_not_mem hS rfl hmem hbdd hy
      exact ⟨z, hyz, hza, hrel z hzS⟩

end GeneralRowK

section ComponentsAndLhK

variable {R : Rows} {A : ℕ → Prop} {ad : Bool}

private theorem rowK_trans (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k) (hAk : A k)
    {a b c : Ord} (hab : R k a b) (hbc : R k b c) : R k a c := by
  have hab' := (hR.2 k hk hAk a b).mp hab
  have hbc' := (hR.2 k hk hAk b c).mp hbc
  exact (hR.2 k hk hAk a c).mpr ⟨hab'.1.trans hbc'.1, fun blocks hlen n p hs v hv =>
    (hab'.2 blocks hlen n p hs v hv).trans
      (hbc'.2 blocks hlen n p hs v (fun i hi => (hv i hi).trans_le hab'.1))⟩

/-- `α` is `≤_k`-minimal (`α ∈ M_k` / has no proper `<_k`-predecessor). -/
def MinK (R : Rows) (k : ℕ) (α : Ord) : Prop :=
  ∀ β < α, ¬ R k β α

/-- The `≤_k`-component root of `α`: the least `κ` with `R k κ α`. -/
noncomputable def rootK (R : Rows) (k : ℕ) (α : Ord) : Ord :=
  sInf {κ : Ord | R k κ α}

/-- `u` is the `≤_k`-reach (`lh_k`) of `x`: `R k x u` and `u` is the maximum such ordinal. -/
def IsLhK (R : Rows) (k : ℕ) (x u : Ord) : Prop :=
  R k x u ∧ ∀ y, R k x y → y ≤ u

theorem rootK_mem (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k) (hAk : A k) (α : Ord) :
    R k (rootK R k α) α :=
  csInf_mem (⟨α, rowK_refl hR hk hAk α⟩ : {κ : Ord | R k κ α}.Nonempty)

theorem rootK_le (α : Ord) {κ : Ord} (h : R k κ α) : rootK R k α ≤ κ :=
  csInf_le (OrderBot.bddBelow _) h

theorem rootK_le_self (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k) (hAk : A k) (α : Ord) :
    rootK R k α ≤ α :=
  rootK_le α (rowK_refl hR hk hAk α)

theorem rootK_minK (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k) (hAk : A k) (α : Ord) :
    MinK R k (rootK R k α) := by
  intro β hβ hRβ
  have hβα : R k β α := rowK_trans hR hk hAk hRβ (rootK_mem hR hk hAk α)
  exact hβ.not_ge (rootK_le α hβα)

theorem rootK_eq_self_iff (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k) (hAk : A k) (α : Ord) :
    rootK R k α = α ↔ MinK R k α := by
  constructor
  · intro h; rw [← h]; exact rootK_minK hR hk hAk α
  · intro hmin
    apply le_antisymm (rootK_le_self hR hk hAk α)
    by_contra hlt
    exact hmin (rootK R k α) (lt_of_not_ge hlt) (rootK_mem hR hk hAk α)

/-- Every `≤_k`-related pair shares the same `≤_k`-root. -/
theorem rootK_eq_of_rowK (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k)
    (hA : ∀ j, 1 ≤ j → j ≤ k → A j) {α β : Ord} (h : R k α β) :
    rootK R k α = rootK R k β := by
  have hAk : A k := hA k hk le_rfl
  apply le_antisymm
  · have hrb : R k (rootK R k β) β := rootK_mem hR hk hAk β
    have hra : R k (rootK R k α) β := rowK_trans hR hk hAk (rootK_mem hR hk hAk α) h
    rcases le_or_gt (rootK R k α) (rootK R k β) with hle | hgt
    · exact hle
    · exfalso
      have hrel : R k (rootK R k β) (rootK R k α) :=
        rowK_preds_related hR hk hA hgt.le hrb hra
      exact rootK_minK hR hk hAk α (rootK R k β) hgt hrel
  · exact rootK_le β (rowK_trans hR hk hAk (rootK_mem hR hk hAk α) h)

/-- **Monotonicity of `MinK` in `k`**: if `1 ≤ j ≤ k`, every `≤_j`-minimal ordinal is `≤_k`-minimal. -/
theorem minK_of_minK_le (hR : presents A ad R) {j k : ℕ} (hjk : j ≤ k)
    (hAj : A j) (hAk : A k) {α : Ord} (h : MinK R j α) : MinK R k α :=
  fun β hβα hRk => h β hβα (presented_row_down hR hAj hAk hjk hRk)

/-- Uniqueness of `lh_k`. -/
theorem IsLhK.unique {k : ℕ} {x u₁ u₂ : Ord}
    (h₁ : IsLhK R k x u₁) (h₂ : IsLhK R k x u₂) : u₁ = u₂ :=
  le_antisymm (h₂.2 u₁ h₁.1) (h₁.2 u₂ h₂.1)

/-- If `x` has no proper `<_k`-successor, then `IsLhK R k x x`. -/
theorem isLhK_self_of_no_gt (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k) (hAk : A k) {x : Ord}
    (hno : ∀ y, x < y → ¬ R k x y) :
    IsLhK R k x x :=
  ⟨rowK_refl hR hk hAk x, fun y hy =>
    le_of_not_gt fun hxy => hno y hxy hy⟩

/-- **Unconditional existence of `lh₂`** whenever `{y | R 2 x y}` is bounded above. -/
theorem exists_lh2_of_bddAbove (hR : presents A ad R) (h1 : A 1) (h2 : A 2) {x : Ord}
    (hbdd : BddAbove {y : Ord | R 2 x y}) :
    ∃ u, IsLhK R 2 x u := by
  let S : Set Ord := {y : Ord | R 2 x y}
  have hS : S.Nonempty := ⟨x, rowK_refl hR (by decide) h2 x⟩
  exact ⟨sSup S, rowTwo_closed_right hR h1 h2 hS hbdd (fun _ hy => hy),
    fun y hy => le_csSup hbdd hy⟩

/-- If `{y | R 1 x y}` is bounded above, then `lh₂(x)` exists and `lh₂(x) ≤ lh₁(x)`. -/
theorem exists_lh2_of_bddAbove_rowOne (hR : presents A ad R) (h1 : A 1) (h2 : A 2) {x : Ord}
    (hbdd : BddAbove {y : Ord | R 1 x y}) :
    ∃ u, IsLhK R 2 x u :=
  exists_lh2_of_bddAbove hR h1 h2
    (hbdd.mono fun _ hy => presented_row_down hR h1 h2 (by decide) hy)

end ComponentsAndLhK

section PureR2Calibration

open LogicUnity.CrossRepo.RnSerialCalibration

open LogicUnity.CrossRepo.RnFirstPairWitness

open LogicUnity.CrossRepo.RnEpsilonLowerBound

open R1Calculator

variable {rows : Rows}

/-- In any presentation with `A 1` and `A 2`, every `≤₁`-minimal ordinal `α` satisfies
`IsLhK R 2 α α` (since `not_rowTwo_of_min1` forbids any proper `<₂`-successor). -/
theorem isLhK_two_self_of_min1 {R : Rows} {A : ℕ → Prop} {ad : Bool}
    (hR : presents A ad R) (h1 : A 1) (h2 : A 2) {α : Ord} (hmin : Min1 (R 1) α) :
    IsLhK R 2 α α :=
  isLhK_self_of_no_gt hR (by decide) h2 fun _ hlt h2' => not_rowTwo_of_min1 hR h1 h2 hmin hlt h2'

end PureR2Calibration

end LogicUnity.CrossRepo.RnRowKComponents
