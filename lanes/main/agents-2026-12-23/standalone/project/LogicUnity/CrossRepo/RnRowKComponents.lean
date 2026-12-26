-- Origin: logic-unity, module LogicUnity.CrossRepo.RnRowKComponents; 144 of 876 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-16.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.Tactic
import LogicUnity.CrossRepo.R3FirstLaws

/-! (Text of the whole file in the library; not everything it names is kept here.)

# RnRowKComponents: General `R_n` (`k ≥ 1`) `≤_k`-Components, Right/Left Closure, `lh_k`, Pure-`R₂` `lh₂` Calibration, and Pure-`R₃` Transfer Through `coreBound · ω^(ω·2)`

Advances Carlson (2009) and Wilken (2018, 2020, 2021) structural theory unconditionally in
`OriginalProblems.Patterns.presents`:

1. **General `R_n` (`k ≥ 1`) Predecessor Linearity, Right-Closure, Left-Closure, and Trichotomy**:
   - `rowK_preds_related`: `x ≤ y → R k x c → R k y c → R k x y` for every `k ≥ 1`.
   - `rowK_closed_right_of_chain`: right-closure of `{y | R k x y}` along any `R (k - 1)`-chain
     for every `k ≥ 1`.
   - `rowOne_closed_right` and `rowTwo_closed_right`: unconditional right-closure of `{y | R 1 x y}`
     and `{y | R 2 x y}` (no chain hypothesis required).
   - `rowK_closed_left`: unconditional left-closedness of `{β < α | R k β α}` for every `k ≥ 1`.
   - `exists_greatest_rowK_pred` and `rowK_pred_trichotomy`: greatest proper `<_k`-predecessor
     and 3-way predecessor trichotomy for every `k ≥ 1`.

2. **General `R_n` (`k ≥ 1`) `≤_k`-Component Partition (`MinK`, `rootK`, `CompK`) and `lh_k` (`IsLhK`)**:
   - Exact partition of `Ord` into disjoint `≤_k`-components `CompK R k κ` (`κ ∈ MinK R k`),
     with nested hierarchy `CompK R k (rootK R k α) ⊆ CompK R j (rootK R j α)` and
     `rootK R j (rootK R k α) = rootK R j α` for `1 ≤ j ≤ k`.
   - Unconditional existence and uniqueness of `lh₁` and `lh₂` whenever bounded above
     (`exists_lh1_of_bddAbove`, `exists_lh2_of_bddAbove`, `exists_lh2_of_bddAbove_rowOne`,
     `exists_lh2_of_lt_coreBound`, `lh2_le_lh1`, `lh2_mono_of_rowTwo`).

3. **Pure-`R₂` `lh₂` & `≤₂`-Component Calibration**:
   - `lh2_eq_self_of_min1`, `min2_of_lt_eps0`, `lh2_eq_self_of_lt_eps0`, plus `R1Calculator`
     `< ε₀` checks (`by decide`) verifying exact `≤₁`-endpoints where `lh₂ = id`.
   - Exact 2-element `≤₂`-components at the first pair `(ε₀·ω, ε₀·(ω+1))` and every serial pair
     `(ε₀·(ω·k), ε₀·(ω·k+1))` (`k ≥ 1`), and explicit proof `min2_not_closed_at_limit` that
     `MinK rows 2` is not closed at limits (`ε₀·(ω+1)` is a limit of `MinK rows 2` ordinals).
   - Beyond-core `lh₂` calibration at `Lw = coreBound · ω^ω` (`lh₂(Lw) = Mw`) and every
     `Lω n = coreBound · ω^(ω+n)` (`n ≥ 1`, `lh₂(Lω n) = Tω n`).

4. **Pure-`R₃` Transfer Through `coreBound · ω^(ω·2)`**:
   - `pureR3_min3_and_lh3_through_omega_mul_two`: every `α ≤ coreBound · ω^(ω·2)` is
     `≤₃`-minimal (`MinK R 3 α`) with `IsLhK R 3 α α` (`lh₃(α) = α`).
   - `pureR3_rowOne_succ_iff_below_omega_mul_two` and
     `pureR3_existsUnique_tracking_decomposition_below_omega_mul_two`: upgrades
     `RnCarlsonWilkenTracking`'s pure-`R₃` transfer of Wilken Lemma 3.2(2) and eq. (1) from
     `coreBound · ω^ω` to `coreBound · ω^(ω·2)`.
-/

namespace LogicUnity.CrossRepo.RnRowKComponents

open Classical Ordinal OriginalProblems.Patterns Proofs.N61

open LogicUnity.CrossRepo.R3FirstLaws (row_succ_respects rowTwo_closed)

open scoped Ordinal

/-! ### 1. General `R_n` (`k ≥ 1`) Predecessor Linearity, Right-Closure, and Left-Closure -/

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

end GeneralRowK

end LogicUnity.CrossRepo.RnRowKComponents
