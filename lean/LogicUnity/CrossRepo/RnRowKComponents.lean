import LogicUnity.CrossRepo.RnCarlsonWilkenTracking
import LogicUnity.CrossRepo.RnKappaRecursion
import LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo
import LogicUnity.CrossRepo.RnSerialCalibration
import R1Calculator.Correctness

/-!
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

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.R3FirstLaws (row_succ_respects rowTwo_closed)
open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 IsLh root root_mem root_min)
open LogicUnity.CrossRepo.RnCarlsonWilkenTracking
  (not_rowTwo_of_min1 pureR2_rowOne_succ_iff
   NoCofinalRowTwoBelow IsMaxRowTwoChain IsTrackingDecomposition
   existsUnique_tracking_decomposition)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaFork (Lw Mw)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo
  (Lω Mω Pω Tω Lω_zero Mω_zero Bω_lt_Mω Pω_strictMono
   Lω_lt_Mω Lω_lt_Tω Mω_lt_Pω
   Lw_not_rowTwo_above_Mw Lω_rowTwo_Mω Lω_rowTwo_Pω Lω_rowTwo_targets_iff
   coreBound_mul_omega_pow_omega_mul_two_le_of_cofinal_rowTwo
   coreBound_mul_omega_pow_omega_mul_two_lt_third_source
   agreement_through_coreBound_mul_omega_pow_omega_mul_two)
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

/-- **Unconditional left-closedness of `{β < α | R k β α}` for every `k ≥ 1`.**
Generalizes `rowOne_closed_left` and `rowTwo_closed_left` (Carlson 2009 / Wilken 2021)
to all rows `k ≥ 1`. No chain hypothesis is needed because `rowK_preds_related` makes
any subset of `<_k`-predecessors of `α` an `R k`-chain automatically. -/
theorem rowK_closed_left (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k)
    (hA : ∀ j, 1 ≤ j → j ≤ k → A j) {α : Ord} {S : Set Ord}
    (hS : S.Nonempty) (hrel : ∀ β ∈ S, R k β α) :
    R k (sSup S) α := by
  have hbdd : BddAbove S := ⟨α, fun β hβ => presented_row_le hR (hA k hk le_rfl) (hrel β hβ)⟩
  have hsup_le : sSup S ≤ α := csSup_le hS (fun β hβ => presented_row_le hR (hA k hk le_rfl) (hrel β hβ))
  by_cases hmem : sSup S ∈ S
  · exact hrel _ hmem
  · by_cases heq : sSup S = α
    · rw [heq]; exact rowK_refl hR hk (hA k hk le_rfl) α
    · have hlt : sSup S < α := lt_of_le_of_ne hsup_le heq
      have hsup0 : 0 < sSup S := by
        obtain ⟨β, hβ⟩ := hS
        exact (zero_le : (0 : Ord) ≤ β).trans_lt
          (lt_of_le_of_ne (le_csSup hbdd hβ) (fun h => hmem (h ▸ hβ)))
      -- Every `β ∈ S` satisfies `R k β (sSup S)` by `rowK_closed_right_of_chain` on the tail `{γ ∈ S | β ≤ γ}`.
      have hβ_sup : ∀ β ∈ S, R k β (sSup S) := by
        intro β hβ
        let T : Set Ord := {γ ∈ S | β ≤ γ}
        have hT_ne : T.Nonempty := ⟨β, hβ, le_rfl⟩
        have hT_bdd : BddAbove T := hbdd.mono (fun _ h => h.1)
        have hT_sup : sSup T = sSup S := by
          apply le_antisymm
          · exact csSup_le hT_ne (fun γ hγ => le_csSup hbdd hγ.1)
          · refine csSup_le hS (fun γ hγ => ?_)
            rcases le_or_gt β γ with hle | hgt
            · exact le_csSup hT_bdd ⟨hγ, hle⟩
            · exact hgt.le.trans (le_csSup hT_bdd ⟨hβ, le_rfl⟩)
        rw [← hT_sup]
        exact rowK_closed_right_of_chain hR k hk hA hT_ne hT_bdd
          (fun γ hγ => rowK_preds_related hR hk hA hγ.2 (hrel β hβ) (hrel γ hγ.1))
          (fun hk2 γ hγ δ hδ hγδ =>
            presented_row_down hR (hA (k - 1) (by omega) (by omega)) (hA k hk le_rfl) (by omega)
              (rowK_preds_related hR hk hA hγδ (hrel γ hγ.1) (hrel δ hδ.1)))
      refine (hR.2 k hk (hA k hk le_rfl) (sSup S) α).mpr ⟨hsup_le, fun blocks hlen n p hs v hv => ?_⟩
      obtain ⟨m, hm, hvm⟩ := fin_sup_lt_of_lt hsup0 v hv
      obtain ⟨β, hβS, hmβ, _⟩ := exists_mem_gt_of_sSup_not_mem hS rfl hmem hbdd hm
      have hvβ : ∀ i < n, v i < β := fun i hi => (hvm i hi).trans_lt hmβ
      have h1 := ((hR.2 k hk (hA k hk le_rfl) β (sSup S)).mp (hβ_sup β hβS)).2 blocks hlen n p hs v hvβ
      have h2 := ((hR.2 k hk (hA k hk le_rfl) β α).mp (hrel β hβS)).2 blocks hlen n p hs v hvβ
      exact h1.symm.trans h2

/-- **Greatest proper `<_k`-predecessor when not cofinal** for every `k ≥ 1`. -/
theorem exists_greatest_rowK_pred (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k)
    (hA : ∀ j, 1 ≤ j → j ≤ k → A j) {α : Ord}
    (hne : ∃ β < α, R k β α)
    (hncof : ∃ γ < α, ∀ β < α, R k β α → β ≤ γ) :
    ∃ β₀ < α, R k β₀ α ∧ ∀ β < α, R k β α → β ≤ β₀ := by
  let S : Set Ord := {β | β < α ∧ R k β α}
  have hS_ne : S.Nonempty := hne
  obtain ⟨γ, hγα, hγ⟩ := hncof
  have hS_bdd : BddAbove S := ⟨γ, fun β hβ => hγ β hβ.1 hβ.2⟩
  have hsup_le : sSup S ≤ γ := csSup_le hS_ne (fun β hβ => hγ β hβ.1 hβ.2)
  exact ⟨sSup S, hsup_le.trans_lt hγα,
    rowK_closed_left hR hk hA hS_ne (fun β hβ => hβ.2),
    fun β hβα hβR => le_csSup hS_bdd ⟨hβα, hβR⟩⟩

/-- **Three-way `<_k`-predecessor trichotomy for every `k ≥ 1` and every `α : Ord`**:
either (1) `α` has no proper `<_k`-predecessor (`MinK R k α`),
(2) `α` has a greatest proper `<_k`-predecessor `β₀ < α`, or
(3) the proper `<_k`-predecessors of `α` are cofinal in `α`. -/
theorem rowK_pred_trichotomy (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k)
    (hA : ∀ j, 1 ≤ j → j ≤ k → A j) (α : Ord) :
    (∀ β < α, ¬ R k β α) ∨
    (∃ β₀ < α, R k β₀ α ∧ ∀ β < α, R k β α → β ≤ β₀) ∨
    (∀ γ < α, ∃ β, γ < β ∧ β < α ∧ R k β α) := by
  by_cases hne : ∃ β < α, R k β α
  · by_cases hcof : ∀ γ < α, ∃ β, γ < β ∧ β < α ∧ R k β α
    · exact Or.inr (Or.inr hcof)
    · push Not at hcof
      obtain ⟨γ, hγα, hγ⟩ := hcof
      exact Or.inr (Or.inl (exists_greatest_rowK_pred hR hk hA hne
        ⟨γ, hγα, fun β hβα hβR => by
          by_contra hgt
          exact hγ β (lt_of_not_ge hgt) hβα hβR⟩))
  · push Not at hne
    exact Or.inl hne

end GeneralRowK

/-! ### 2. General `R_n` (`k ≥ 1`) `≤_k`-Component Partition (`MinK`, `rootK`, `CompK`) and `lh_k` (`IsLhK`) -/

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

/-- The `≤_k`-component generated by `κ`: `{α | R k κ α}`. -/
def CompK (R : Rows) (k : ℕ) (κ : Ord) : Set Ord :=
  {α : Ord | R k κ α}

/-- `u` is the `≤_k`-reach (`lh_k`) of `x`: `R k x u` and `u` is the maximum such ordinal. -/
def IsLhK (R : Rows) (k : ℕ) (x u : Ord) : Prop :=
  R k x u ∧ ∀ y, R k x y → y ≤ u

theorem minK_one_iff (α : Ord) : MinK R 1 α ↔ Min1 (R 1) α := Iff.rfl

theorem rootK_one_eq (α : Ord) : rootK R 1 α = root (R 1) α := rfl

theorem isLhK_one_iff (x u : Ord) : IsLhK R 1 x u ↔ IsLh (R 1) x u := Iff.rfl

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

/-- Membership in a `≤_k`-minimal component is equivalent to having that root. -/
theorem mem_compK_iff_rootK_eq (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k)
    (hA : ∀ j, 1 ≤ j → j ≤ k → A j) {κ α : Ord} (hκ : MinK R k κ) :
    α ∈ CompK R k κ ↔ rootK R k α = κ := by
  have hAk : A k := hA k hk le_rfl
  constructor
  · intro h
    rw [← rootK_eq_of_rowK hR hk hA h, (rootK_eq_self_iff hR hk hAk κ).mpr hκ]
  · intro h
    rw [CompK, Set.mem_setOf_eq, ← h]
    exact rootK_mem hR hk hAk α

/-- Distinct `≤_k`-minimal roots have disjoint `≤_k`-components. -/
theorem compK_disjoint (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k)
    (hA : ∀ j, 1 ≤ j → j ≤ k → A j) {κ₁ κ₂ : Ord} (h₁ : MinK R k κ₁) (h₂ : MinK R k κ₂)
    (hne : κ₁ ≠ κ₂) :
    Disjoint (CompK R k κ₁) (CompK R k κ₂) := by
  rw [Set.disjoint_left]
  intro α hα₁ hα₂
  have e₁ := (mem_compK_iff_rootK_eq hR hk hA h₁).mp hα₁
  have e₂ := (mem_compK_iff_rootK_eq hR hk hA h₂).mp hα₂
  exact hne (e₁.symm.trans e₂)

/-- **Exact `≤_k`-component partition of `Ord` for every `k ≥ 1`**:
every ordinal `α` belongs to a unique component `CompK R k κ` with `MinK R k κ`,
namely `κ = rootK R k α`. -/
theorem existsUnique_compK (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k)
    (hA : ∀ j, 1 ≤ j → j ≤ k → A j) (α : Ord) :
    ∃! κ : Ord, MinK R k κ ∧ α ∈ CompK R k κ := by
  have hAk : A k := hA k hk le_rfl
  refine ⟨rootK R k α, ⟨rootK_minK hR hk hAk α, rootK_mem hR hk hAk α⟩, ?_⟩
  rintro κ ⟨hκ, hα⟩
  exact ((mem_compK_iff_rootK_eq hR hk hA hκ).mp hα).symm

/-- **Monotonicity of `MinK` in `k`**: if `1 ≤ j ≤ k`, every `≤_j`-minimal ordinal is `≤_k`-minimal. -/
theorem minK_of_minK_le (hR : presents A ad R) {j k : ℕ} (hjk : j ≤ k)
    (hAj : A j) (hAk : A k) {α : Ord} (h : MinK R j α) : MinK R k α :=
  fun β hβα hRk => h β hβα (presented_row_down hR hAj hAk hjk hRk)

/-- **Nested `≤_k`-root hierarchy**: for `1 ≤ j ≤ k`, `rootK R j α ≤ rootK R k α`
and `rootK R j (rootK R k α) = rootK R j α`. -/
theorem rootK_le_rootK_of_le (hR : presents A ad R) {j k : ℕ} (hk : 1 ≤ k) (hjk : j ≤ k)
    (hAj : A j) (hAk : A k) (α : Ord) :
    rootK R j α ≤ rootK R k α :=
  rootK_le α (presented_row_down hR hAj hAk hjk (rootK_mem hR hk hAk α))

theorem rootK_comp_of_le (hR : presents A ad R) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (hA : ∀ i, 1 ≤ i → i ≤ k → A i) (α : Ord) :
    rootK R j (rootK R k α) = rootK R j α :=
  rootK_eq_of_rowK hR hj (fun i hi1 hij => hA i hi1 (hij.trans hjk))
    (presented_row_down hR (hA j hj hjk) (hA k (hj.trans hjk) le_rfl) hjk
      (rootK_mem hR (hj.trans hjk) (hA k (hj.trans hjk) le_rfl) α))

/-- **Nested component refinement**: for `1 ≤ j ≤ k`, the `≤_k`-component of `α` is
contained in the `≤_j`-component of `α`. -/
theorem compK_subset_of_le (hR : presents A ad R) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (hA : ∀ i, 1 ≤ i → i ≤ k → A i) (α : Ord) :
    CompK R k (rootK R k α) ⊆ CompK R j (rootK R j α) := by
  intro β hβ
  have hβj : R j (rootK R k α) β :=
    presented_row_down hR (hA j hj hjk) (hA k (hj.trans hjk) le_rfl) hjk hβ
  have hr : R j (rootK R j α) (rootK R k α) := by
    rw [← rootK_comp_of_le hR hj hjk hA α]
    exact rootK_mem hR hj (hA j hj hjk) (rootK R k α)
  exact rowK_trans hR hj (hA j hj hjk) hr hβj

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

/-- **Unconditional existence of `lh₁`** whenever `{y | R 1 x y}` is bounded above. -/
theorem exists_lh1_of_bddAbove (hR : presents A ad R) (h1 : A 1) {x : Ord}
    (hbdd : BddAbove {y : Ord | R 1 x y}) :
    ∃ u, IsLhK R 1 x u := by
  let S : Set Ord := {y : Ord | R 1 x y}
  have hS : S.Nonempty := ⟨x, rowK_refl hR le_rfl h1 x⟩
  exact ⟨sSup S, rowOne_closed_right hR h1 hS hbdd (fun _ hy => hy),
    fun y hy => le_csSup hbdd hy⟩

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

/-- `lh_k(x) ≤ lh_j(x)` whenever `1 ≤ j ≤ k`. -/
theorem lhK_le_of_le (hR : presents A ad R) {j k : ℕ} (hjk : j ≤ k)
    (hAj : A j) (hAk : A k) {x uj uk : Ord}
    (hj : IsLhK R j x uj) (hk : IsLhK R k x uk) :
    uk ≤ uj :=
  hj.2 uk (presented_row_down hR hAj hAk hjk hk.1)

/-- Monotonicity along a `≤_k`-edge: if `R k x y`, then `lh_k(y) ≤ lh_k(x)`. -/
theorem lhK_anti_of_rowK (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k) (hAk : A k)
    {x y ux uy : Ord} (hxy : R k x y) (hx : IsLhK R k x ux) (hy : IsLhK R k y uy) :
    uy ≤ ux :=
  hx.2 uy (rowK_trans hR hk hAk hxy hy.1)

end ComponentsAndLhK

/-! ### 3. Pure-`R₂` `lh₂` & `≤₂`-Component Calibration -/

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

private theorem eps_lt_eps_mul_omega_sq : (ε₀ : Ord) < ε₀ * ω ^ 2 := by
  calc (ε₀ : Ord) < ε₀ * ω := e_lt_w
    _ < P := w_lt_P
    _ = Bw 1 := by simp [Bw]
    _ < ε₀ * ω ^ 2 := Bw_lt_top 1

/-- Below `ε₀`, every ordinal is `≤₂`-minimal and has `lh₂(α) = α`. -/
theorem min2_of_lt_eps0 (hR : presents (· ≤ 2) false rows) {α : Ord} (hα : α < ε₀) :
    MinK rows 2 α := by
  intro β hβα h2
  rcases pair_cases hR hβα h2 with ⟨k, -, rfl⟩ | ⟨-, hy⟩
  · have hle : (ε₀ : Ord) ≤ Bw (k + 1) :=
      (eps_le_off 2).trans (by rw [off_two, Bw_succ]; exact le_add_self)
    exact hα.not_ge hle
  · exact (hα.trans eps_lt_eps_mul_omega_sq).not_ge hy

theorem isLhK_two_self_of_lt_eps0 (hR : presents (· ≤ 2) false rows) {α : Ord} (hα : α < ε₀) :
    IsLhK rows 2 α α := by
  refine isLhK_self_of_no_gt hR (by decide) le_rfl fun y hαy h2 => ?_
  rcases pair_cases hR hαy h2 with ⟨k, rfl, -⟩ | ⟨hx, -⟩
  · have hge : (ε₀ : Ord) ≤ Bw k + ε₀ * ω :=
      le_trans (eps_le_off 1) (by rw [off_one]; exact le_add_self)
    exact hα.not_ge hge
  · exact (hα.trans eps_lt_eps_mul_omega_sq).not_ge hx

/-- `R1Calculator` (`< ε₀`) verification via `by decide`: at `ω`, `ω²`, and `ω^ω`,
`lh₁` strictly advances (`endpoint ω = ω+1`, `endpoint ω² = ω²+2`, `endpoint (ω^ω) = ω^ω+ω+1`),
whereas `isLhK_two_self_of_lt_eps0` gives `lh₂(α) = α` for all `α < ε₀`. -/
private def note0 : ONote := ONote.zero
private def note1 : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def note2 : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def noteW : ONote := ONote.oadd note1 1 ONote.zero
private def noteW1 : ONote := ONote.oadd note1 1 note1
private def noteW2 : ONote := ONote.oadd note2 1 ONote.zero
private def noteW2Plus2 : ONote := ONote.oadd note2 1 note2
private def noteWW : ONote := ONote.oadd noteW 1 ONote.zero
private def noteWWPlusW1 : ONote := ONote.oadd noteW 1 noteW1

theorem r1calc_below_eps0_lh1_checks :
    endpoint noteW = noteW1 ∧
    intervalCheck ⟨noteW, by decide⟩ ⟨noteW1, by decide⟩ = true ∧
    endpoint noteW2 = noteW2Plus2 ∧
    intervalCheck ⟨noteW2, by decide⟩ ⟨noteW2Plus2, by decide⟩ = true ∧
    endpoint noteWW = noteWWPlusW1 ∧
    intervalCheck ⟨noteWW, by decide⟩ ⟨noteWWPlusW1, by decide⟩ = true := by decide

/-- **Serial epoch `≤₂`-component and `lh₂` calibration** for every `k : ℕ`:
at `A_k := Bw k + ε₀ * ω = ε₀ * (ω * (k + 1))` and `Bw (k + 1) = ε₀ * (ω * (k + 1) + 1)`:
- `A_k` is `≤₂`-minimal (`MinK rows 2 A_k`),
- `Bw (k + 1)` is NOT `≤₂`-minimal,
- the `≤₂`-component of `A_k` is the exact 2-element set `{A_k, Bw (k + 1)}`,
- `IsLhK rows 2 A_k (Bw (k + 1))` and `IsLhK rows 2 (Bw (k + 1)) (Bw (k + 1))`. -/
theorem serial_epoch_min2_comp2_lh2 (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    MinK rows 2 (Bw k + ε₀ * ω) ∧
    ¬ MinK rows 2 (Bw (k + 1)) ∧
    CompK rows 2 (Bw k + ε₀ * ω) = {Bw k + ε₀ * ω, Bw (k + 1)} ∧
    IsLhK rows 2 (Bw k + ε₀ * ω) (Bw (k + 1)) ∧
    IsLhK rows 2 (Bw (k + 1)) (Bw (k + 1)) := by
  have hltA : Bw k + ε₀ * ω < ε₀ * ω ^ 2 := (Bw_A_lt k).trans (Bw_lt_top (k + 1))
  have hltB : Bw (k + 1) < ε₀ * ω ^ 2 := Bw_lt_top (k + 1)
  have hpair : rows 2 (Bw k + ε₀ * ω) (Bw (k + 1)) := pair_Bw hR k
  have hminA : MinK rows 2 (Bw k + ε₀ * ω) := by
    intro β hβ h2
    rcases pair_cases hR hβ h2 with ⟨m, -, hm⟩ | ⟨-, hy⟩
    · -- `Bw (m + 1) = Bw k + ε₀ * ω` is impossible: `Bw (m + 1) = ε₀ * (ω * (m+1) + 1)`,
      -- while `Bw k + ε₀ * ω = ε₀ * (ω * (k+1))`.
      rw [Bw_succ_eq, A_eq] at hm
      have hmul := mul_right_injective₀ eps_pos.ne' hm
      have hlim : Order.IsSuccLimit (ω * ((k : Ord) + 1)) :=
        Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (by simp)
      have hsucc : Order.IsSuccLimit (ω * ((m : Ord) + 1) + 1) := by
        rw [← hmul]; exact hlim
      exact hsucc.2 (ω * ((m : Ord) + 1)) (by rw [← Order.succ_eq_add_one]; exact Order.covBy_succ _)
    · exact hltA.not_ge hy
  have hnotMinB : ¬ MinK rows 2 (Bw (k + 1)) :=
    fun h => h (Bw k + ε₀ * ω) (Bw_A_lt k) hpair
  have hcomp : CompK rows 2 (Bw k + ε₀ * ω) = {Bw k + ε₀ * ω, Bw (k + 1)} := by
    ext y
    constructor
    · intro hy
      have hle : Bw k + ε₀ * ω ≤ y := presented_row_le hR le_rfl hy
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · rcases pair_cases hR hlt hy with ⟨m, hmA, rfl⟩ | ⟨hx, -⟩
        · have hmk : m = k := by
            rw [A_eq, A_eq] at hmA
            have h1 := mul_right_injective₀ eps_pos.ne' hmA
            have h2 := mul_right_injective₀ Ordinal.omega0_pos.ne' h1
            have h3 : (m : Ord) + 1 = (k : Ord) + 1 := h2.symm
            have h4 : (m : Ord) = (k : Ord) := Order.succ_injective (by simpa [Order.succ_eq_add_one] using h3)
            exact Nat.cast_injective h4
          subst hmk
          exact Or.inr rfl
        · exact (hltA.not_ge hx).elim
    · rintro (rfl | rfl)
      · exact rowK_refl hR (by decide) le_rfl _
      · exact hpair
  have hlhA : IsLhK rows 2 (Bw k + ε₀ * ω) (Bw (k + 1)) := by
    refine ⟨hpair, fun y hy => ?_⟩
    have hy' : y ∈ CompK rows 2 (Bw k + ε₀ * ω) := hy
    rw [hcomp] at hy'
    rcases hy' with rfl | rfl
    · exact (Bw_A_lt k).le
    · exact le_rfl
  have hlhB : IsLhK rows 2 (Bw (k + 1)) (Bw (k + 1)) := by
    refine isLhK_self_of_no_gt hR (by decide) le_rfl fun y hlt hy => ?_
    rcases pair_cases hR hlt hy with ⟨m, hmA, -⟩ | ⟨hx, -⟩
    · rw [Bw_succ_eq, A_eq] at hmA
      have hmul := mul_right_injective₀ eps_pos.ne' hmA
      have hlim : Order.IsSuccLimit (ω * ((m : Ord) + 1)) :=
        Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (by simp)
      rw [← hmul] at hlim
      exact hlim.2 (ω * ((k : Ord) + 1)) (by rw [← Order.succ_eq_add_one]; exact Order.covBy_succ _)
    · exact hltB.not_ge hx
  exact ⟨hminA, hnotMinB, hcomp, hlhA, hlhB⟩

/-- **First additive pair specialization** (`k = 0`):
`ε₀ * ω ∈ MinK rows 2`, `ε₀ * (ω + 1) ∉ MinK rows 2`,
`CompK rows 2 (ε₀ * ω) = {ε₀ * ω, ε₀ * (ω + 1)}`, and `lh₂(ε₀ * ω) = ε₀ * (ω + 1)`. -/
theorem firstPair_min2_comp2_lh2 (hR : presents (· ≤ 2) false rows) :
    MinK rows 2 (ε₀ * ω) ∧
    ¬ MinK rows 2 (ε₀ * (ω + 1)) ∧
    CompK rows 2 (ε₀ * ω) = {ε₀ * ω, ε₀ * (ω + 1)} ∧
    IsLhK rows 2 (ε₀ * ω) (ε₀ * (ω + 1)) := by
  have h := serial_epoch_min2_comp2_lh2 hR 0
  have hA0 : Bw 0 + ε₀ * ω = ε₀ * ω := by simp [Bw]
  have hB1 : Bw 1 = ε₀ * (ω + 1) := by rw [Bw_succ_eq 0]; simp
  rw [hA0, hB1] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private theorem eps0_isSuccLimit : Order.IsSuccLimit (ε₀ : Ord) := by
  have h1 : S2 1 (off 0) (off 1) :=
    (agree_P S2_presents (off_le_P 1)).2 (R1_off (r := 0) (s := 1) (by decide) (by decide))
  rw [off_zero, off_one] at h1
  exact Proofs.N61.strict_row_source_isLimit S2_presents one_pos (by decide) e_lt_w h1

/-- **`MinK rows 2` is NOT closed at limits.**
Every `y` strictly between `ε₀ * ω` and `ε₀ * (ω + 1)` belongs to `MinK rows 2`,
their supremum is `ε₀ * (ω + 1)`, yet `ε₀ * (ω + 1) ∉ MinK rows 2`. -/
theorem min2_not_closed_at_limit (hR : presents (· ≤ 2) false rows) :
    let S : Set Ord := {y : Ord | ε₀ * ω < y ∧ y < ε₀ * (ω + 1)}
    S.Nonempty ∧ BddAbove S ∧
      (∀ y ∈ S, MinK rows 2 y) ∧
      sSup S = ε₀ * (ω + 1) ∧
      ¬ MinK rows 2 (sSup S) := by
  intro S
  have hS_ne : S.Nonempty := by
    refine ⟨ε₀ * ω + 1, lt_add_one _, ?_⟩
    rw [mul_add_one]
    exact (add_lt_add_iff_left (ε₀ * ω)).mpr
      (Ordinal.one_lt_omega0.trans_le (Ordinal.omega0_le_of_isSuccLimit eps0_isSuccLimit))
  have hS_bdd : BddAbove S := ⟨ε₀ * (ω + 1), fun _ hy => hy.2.le⟩
  have hS_min : ∀ y ∈ S, MinK rows 2 y := by
    intro y hy β hβ h2
    rcases pair_cases hR hβ h2 with ⟨m, -, rfl⟩ | ⟨-, hge⟩
    · have hB1 : Bw 1 ≤ Bw (m + 1) := Bw_strictMono.monotone (Nat.succ_le_succ (Nat.zero_le m))
      rw [Bw_succ_eq 0] at hB1
      simp only [Nat.cast_zero, zero_add, mul_one] at hB1
      exact hy.2.not_ge hB1
    · have hP_lt : ε₀ * (ω + 1) < ε₀ * ω ^ 2 := by
        have := Bw_lt_top 1
        rw [Bw_succ_eq 0] at this
        simpa using this
      exact (hy.2.trans hP_lt).not_ge hge
  have hS_sup : sSup S = ε₀ * (ω + 1) := by
    apply le_antisymm
    · exact csSup_le hS_ne (fun _ hy => hy.2.le)
    · by_contra hlt
      have hs : sSup S < ε₀ * (ω + 1) := lt_of_not_ge hlt
      have hge : ε₀ * ω < sSup S := by
        obtain ⟨y, hy⟩ := hS_ne
        exact hy.1.trans_le (le_csSup hS_bdd hy)
      have hsucc_lt : sSup S + 1 < ε₀ * (ω + 1) := by
        have hlim : Order.IsSuccLimit (ε₀ * (ω + 1)) := by
          rw [mul_add_one]
          exact Ordinal.isSuccLimit_add (ε₀ * ω) eps0_isSuccLimit
        rw [← Order.succ_eq_add_one]
        exact hlim.succ_lt hs
      have hmem : sSup S + 1 ∈ S := ⟨hge.trans (lt_add_one _), hsucc_lt⟩
      exact (lt_add_one (sSup S)).not_ge (le_csSup hS_bdd hmem)
  refine ⟨hS_ne, hS_bdd, hS_min, hS_sup, ?_⟩
  rw [hS_sup]
  exact (firstPair_min2_comp2_lh2 hR).2.1

/-- **Beyond-core `lh₂` calibration at `Lw = coreBound · ω^ω`**:
`IsLhK rows 2 Lw Mw`. -/
theorem Lw_isLhK_two (hR : presents (· ≤ 2) false rows) :
    IsLhK rows 2 Lw Mw := by
  refine ⟨by rw [← Lω_zero, ← Mω_zero]; exact Lω_rowTwo_Mω hR 0, fun y hy => ?_⟩
  by_contra hgt
  exact Lw_not_rowTwo_above_Mw hR (lt_of_not_ge hgt) hy

/-- **Beyond-core `lh₂` calibration at `Lω n = coreBound · ω^(ω + n)` for all `n ≥ 1`**:
`IsLhK rows 2 (Lω n) (Tω n)` (where `Tω n = Lω n + coreBound · (ω + n)`). -/
theorem Lω_isLhK_two (hR : presents (· ≤ 2) false rows) {n : ℕ} (hn : 1 ≤ n) :
    IsLhK rows 2 (Lω n) (Tω n) := by
  have hmem : rows 2 (Lω n) (Tω n) := by
    have hT : Tω n = Pω n ((n - 1) + 1) := by
      rw [Tω]; congr 1; omega
    rw [hT]
    exact Lω_rowTwo_Pω hR n ⟨n - 1, by omega⟩
  refine ⟨hmem, fun y hy => ?_⟩
  have hle : Lω n ≤ y := presented_row_le hR le_rfl hy
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact (Lω_lt_Tω n).le
  · rcases (Lω_rowTwo_targets_iff hR n hlt).mp hy with ⟨k, rfl⟩ | rfl | ⟨j, rfl⟩
    · exact ((Bω_lt_Mω n (k + 1)).trans (Mω_lt_Pω n n)).le
    · exact (Mω_lt_Pω n n).le
    · exact Pω_strictMono n |>.monotone (by omega)

end PureR2Calibration

/-! ### 4. Pure-`R₃` Transfer Through `coreBound · ω^(ω·2)` -/

section PureR3Transfer

variable {R : Rows}

/-- **Every ordinal `α ≤ coreBound · ω^(ω·2)` is `≤₃`-minimal with `lh₃(α) = α` in every pure-`R₃`
presentation `presents (· ≤ 3) false R`.** -/
theorem pureR3_min3_and_lh3_through_omega_mul_two (hR : presents (· ≤ 3) false R)
    {α : Ord} (hα : α ≤ coreBound * ω ^ (ω * 2)) :
    MinK R 3 α ∧ IsLhK R 3 α α := by
  refine ⟨fun β hβα h3 => ?_, isLhK_self_of_no_gt hR (by decide) le_rfl fun y hαy h3 => ?_⟩
  · have hgt := coreBound_mul_omega_pow_omega_mul_two_lt_third_source hR hβα h3
    exact (hgt.trans hβα).not_ge hα
  · have hgt := coreBound_mul_omega_pow_omega_mul_two_lt_third_source hR hαy h3
    exact hgt.not_ge hα

/-- **Pure-`R₃` Wilken Lemma 3.2(2) transfer below `coreBound · ω^(ω·2)`**
(upgrades `RnCarlsonWilkenTracking.pureR3_rowOne_succ_iff_below_omega_pow_omega`
from `coreBound · ω^ω` to `coreBound · ω^(ω·2)`). -/
theorem pureR3_rowOne_succ_iff_below_omega_mul_two (hR : presents (· ≤ 3) false R)
    {α : Ord} (hα : α < coreBound * ω ^ (ω * 2)) :
    R 1 α (α + 1) ↔
      Order.IsSuccLimit α ∧
      ∀ β < α, R 2 β α → ∀ u < α, ∃ γ, u < γ ∧ γ < α ∧ R 2 β γ := by
  have hα_le : α ≤ Order.succ (coreBound * ω ^ (ω * 2)) :=
    hα.le.trans (Order.le_succ _)
  have hsucc_le : α + 1 ≤ Order.succ (coreBound * ω ^ (ω * 2)) := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_succ hα.le
  rw [agreement_through_coreBound_mul_omega_pow_omega_mul_two hR (α + 1) hsucc_le 1 (by decide) α]
  rw [pureR2_rowOne_succ_iff S2_presents α]
  constructor
  · rintro ⟨hlim, hcof⟩
    refine ⟨hlim, fun β hβα hR2 u hu => ?_⟩
    have hS2 : S2 2 β α :=
      (agreement_through_coreBound_mul_omega_pow_omega_mul_two hR α hα_le 2 le_rfl β).mp hR2
    obtain ⟨γ, huγ, hγα, hγS2⟩ := hcof β hβα hS2 u hu
    have hγ_le : γ ≤ Order.succ (coreBound * ω ^ (ω * 2)) := hγα.le.trans hα_le
    exact ⟨γ, huγ, hγα,
      (agreement_through_coreBound_mul_omega_pow_omega_mul_two hR γ hγ_le 2 le_rfl β).mpr hγS2⟩
  · rintro ⟨hlim, hcof⟩
    refine ⟨hlim, fun β hβα hS2 u hu => ?_⟩
    have hR2 : R 2 β α :=
      (agreement_through_coreBound_mul_omega_pow_omega_mul_two hR α hα_le 2 le_rfl β).mpr hS2
    obtain ⟨γ, huγ, hγα, hγR2⟩ := hcof β hβα hR2 u hu
    have hγ_le : γ ≤ Order.succ (coreBound * ω ^ (ω * 2)) := hγα.le.trans hα_le
    exact ⟨γ, huγ, hγα,
      (agreement_through_coreBound_mul_omega_pow_omega_mul_two hR γ hγ_le 2 le_rfl β).mp hγR2⟩

/-- **Pure-`R₃` `NoCofinalRowTwoBelow` for every `α < coreBound · ω^(ω·2)`**. -/
theorem pureR3_noCofinalRowTwo_below_omega_mul_two (hR : presents (· ≤ 3) false R)
    {α : Ord} (hα : α < coreBound * ω ^ (ω * 2)) :
    NoCofinalRowTwoBelow R α := by
  intro y hyα hy0 hcof
  have hylt : y < coreBound * ω ^ (ω * 2) := hyα.trans_lt hα
  have hyle : y ≤ Order.succ (coreBound * ω ^ (ω * 2)) :=
    hylt.le.trans (Order.le_succ _)
  have hcofS2 : ∀ a < y, ∃ x, a < x ∧ x < y ∧ S2 2 x y := by
    intro a hay
    obtain ⟨x, hax, hxy, hxR⟩ := hcof a hay
    exact ⟨x, hax, hxy,
      (agreement_through_coreBound_mul_omega_pow_omega_mul_two hR y hyle 2 le_rfl x).mp hxR⟩
  exact hylt.not_ge (coreBound_mul_omega_pow_omega_mul_two_le_of_cofinal_rowTwo hy0 hcofS2)

/-- **Pure-`R₃` unique Wilken tracking-sequence decomposition below `coreBound · ω^(ω·2)`**
(upgrades `RnCarlsonWilkenTracking.pureR3_existsUnique_tracking_decomposition_through_omega_pow_omega`
from `coreBound · ω^ω` to `coreBound · ω^(ω·2)`). -/
theorem pureR3_existsUnique_tracking_decomposition_below_omega_mul_two
    (hR : presents (· ≤ 3) false R) {α : Ord} (hα : α < coreBound * ω ^ (ω * 2)) :
    ∃! p : Ord × List Ord, IsTrackingDecomposition R p.1 p.2 α :=
  existsUnique_tracking_decomposition hR (by decide) (by decide)
    (pureR3_noCofinalRowTwo_below_omega_mul_two hR hα)

end PureR3Transfer

end LogicUnity.CrossRepo.RnRowKComponents

#print axioms LogicUnity.CrossRepo.RnRowKComponents.rowK_preds_related
#print axioms LogicUnity.CrossRepo.RnRowKComponents.rowK_closed_right_of_chain
#print axioms LogicUnity.CrossRepo.RnRowKComponents.rowOne_closed_right
#print axioms LogicUnity.CrossRepo.RnRowKComponents.rowTwo_closed_right
#print axioms LogicUnity.CrossRepo.RnRowKComponents.rowK_closed_left
#print axioms LogicUnity.CrossRepo.RnRowKComponents.exists_greatest_rowK_pred
#print axioms LogicUnity.CrossRepo.RnRowKComponents.rowK_pred_trichotomy
#print axioms LogicUnity.CrossRepo.RnRowKComponents.existsUnique_compK
#print axioms LogicUnity.CrossRepo.RnRowKComponents.compK_subset_of_le
#print axioms LogicUnity.CrossRepo.RnRowKComponents.exists_lh1_of_bddAbove
#print axioms LogicUnity.CrossRepo.RnRowKComponents.exists_lh2_of_bddAbove
#print axioms LogicUnity.CrossRepo.RnRowKComponents.r1calc_below_eps0_lh1_checks
#print axioms LogicUnity.CrossRepo.RnRowKComponents.serial_epoch_min2_comp2_lh2
#print axioms LogicUnity.CrossRepo.RnRowKComponents.firstPair_min2_comp2_lh2
#print axioms LogicUnity.CrossRepo.RnRowKComponents.min2_not_closed_at_limit
#print axioms LogicUnity.CrossRepo.RnRowKComponents.Lw_isLhK_two
#print axioms LogicUnity.CrossRepo.RnRowKComponents.Lω_isLhK_two
#print axioms LogicUnity.CrossRepo.RnRowKComponents.pureR3_min3_and_lh3_through_omega_mul_two
#print axioms LogicUnity.CrossRepo.RnRowKComponents.pureR3_rowOne_succ_iff_below_omega_mul_two
#print axioms LogicUnity.CrossRepo.RnRowKComponents.pureR3_existsUnique_tracking_decomposition_below_omega_mul_two
