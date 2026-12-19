import LogicUnity.CrossRepo.ConeDownQIndexedStrength
import R1Calculator

/-!
# CONE Down (Level 2): Unrestricted `nextRef` / `GoodU'` / `GoodC'` Above `Ω₁`, Exact `psiN 2 1`–`floorJoin` Commutation, and the `Ω₂`-Ceiling Barrier

This module advances the `CONE` Down level-2 programme (`ROADMAP.md` Active #3, Steps 3–6 of the
`e0c361e` hand-off) unconditionally in ZFC:

1. **Unrestricted `nextRef` (`β : O`, `α < ΩN 2`):** `ConeDownQIndexedStrength.nextRef β α` is
   defined as `genPsi [baseN 2] (fsN 2 1) β α`, but its specification, monotonicity, successor
   (`nfp`), and limit (`iSup`) laws in `ConeDownQIndexedStrength` were gated by `β < ΩN 1`.
   Using `ConeBuchholzNCardinal.genPsi_spec` directly (which holds for every `β : O`), we remove
   the `β < ΩN 1` ceiling across all of these laws, including a unified cofinal-limit law
   `nextRef_limit_le_iSup_any` valid for any nonempty linear order `ι` of cardinality `< ℵ₂`.

2. **Exact fixed-point structure of `psiN 2 1` on `[0, ΩN 2]` and strict jump at `ΩN 2 + 1`:**
   Setting `psi1Lfp := Ordinal.nfp (psiN 2 1) (ΩN 1) < ΩN 2`, we prove:
   - `psiN 2 1 psi1Lfp = psi1Lfp`,
   - `∀ β, psi1Lfp ≤ β → β ≤ ΩN 2 → psiN 2 1 β = psi1Lfp` (in particular `psiN 2 1 (ΩN 2) = psi1Lfp`),
   - `∀ x < psi1Lfp, x < psiN 2 1 x`,
   - `psiN 2 1 (ΩN 2) < psiN 2 1 (ΩN 2 + 1) ≤ psiN 2 1 (capN 2)`.

3. **Exact `psiN 2 1`–`floorJoin 2 0` commutation and the sharp `ΩN 2`-ceiling barrier:**
   Using the hull floor-join operator `floorJoin` (`J` of `e0c361e` Step 1):
   - `psiN_floorJoin_le_floorJoin_psiN`: for every monotone `f : O → O` and every floor `p : O`,
     `psiN 2 1 (floorJoin 2 0 p f) ≤ floorJoin 2 0 p (fun q => psiN 2 1 (f q))`.
   - `psiN_floorJoin_lt_psiN_capN` (**sharp `ΩN 2`-ceiling barrier**): for every `p : O` and
     every `f : O → O`,
     `psiN 2 1 (floorJoin 2 0 p f) ≤ psi1Lfp = psiN 2 1 (ΩN 2) < psiN 2 1 (ΩN 2 + 1) ≤ psiN 2 1 (capN 2)`.
     Thus `floorJoin 2 0` alone cannot push `psiN 2 1` past `psi1Lfp`; reaching `psiN 2 1 (capN 2)`
     requires the index profile to cross `ΩN 2 = baseN 2`.

4. **Unrestricted `GoodU'` / `GoodC'` above `ΩN 1` and `ΩN 2`:**
   Dropping `β < ΩN 1` and `δ < ΩN 1` from `GoodU` / `GoodC`, we prove `goodU'_pendingK_zero`,
   `goodC'_muK_one`, `goodC'_nodeB_zero`, and `goodC'_aboveB` for all `i < ΩN 1`, all `β : O`,
   and all `δ > 0` — ready to lift any `GoodU'` witness past `ΩN 1` and `ΩN 2`.

5. **Honest scope:** This module does **not** prove `SStart`, `Transfer2`, or `O ≤ Bheight`.
-/

namespace LogicUnity.CrossRepo.ConeDownUnrestrictedRefFloorJoin

open Ordinal
open Cardinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownStrMVeblen
open LogicUnity.CrossRepo.ConeDownQIndexedStrength

private abbrev O := Ordinal.{0}

private theorem lt_nfp_exists_u {f : O → O} {a x : O} (hx : x < Ordinal.nfp f a) :
    ∃ n : ℕ, x < f^[n] a := by
  by_contra h
  push Not at h
  exact hx.not_ge (Ordinal.nfp_le h)

private theorem iterate_le_nfp_u (f : O → O) (a : O) (n : ℕ) :
    f^[n] a ≤ Ordinal.nfp f a :=
  Ordinal.nfp_le_iff.mp le_rfl n

/-! ### Section 1: Unrestricted `nextRef` (`β : O`, `α < ΩN 2`) -/

section UnrestrictedNextRef

/-- Full specification of `nextRef β α = genPsi [baseN 2] (fsN 2 1) β α` for **arbitrary**
`β : O` and `α < ΩN 2` (removing the `β < ΩN 1` restriction of `ConeDownQIndexedStrength`). -/
theorem nextRef_spec_any (β : O) {α : O} (hα : α < ΩN 2) :
    α < nextRef β α ∧ nextRef β α < ΩN 2 ∧ GenReflect [baseN 2] (fsN 2 1) (nextRef β α) β :=
  genPsi_spec 1 [baseN 2] (fsN 2 1) β hα

theorem nextRef_E_any (β : O) {α : O} (hα : α < ΩN 2) : E (nextRef β α) :=
  (nextRef_spec_any β hα).2.2.e

theorem nextRef_mono_right_any (β : O) {α₁ α₂ : O} (hα₂ : α₂ < ΩN 2) (h12 : α₁ ≤ α₂) :
    nextRef β α₁ ≤ nextRef β α₂ :=
  nextRef_le (h12.trans_lt (nextRef_spec_any β hα₂).1) (nextRef_spec_any β hα₂).2.2

theorem nextRef_mono_left_any {β₁ β₂ α : O} (hα : α < ΩN 2) (h12 : β₁ ≤ β₂) :
    nextRef β₁ α ≤ nextRef β₂ α :=
  nextRef_le (nextRef_spec_any β₂ hα).1 ((nextRef_spec_any β₂ hα).2.2.down h12)

/-- Unrestricted agreement `nextRef β (ΩN 1) = psiN 2 1 β` for all `β : O`. -/
theorem nextRef_eq_psiN_any (β : O) : nextRef β (ΩN 1) = psiN 2 1 β := rfl

/-- Unrestricted successor bound: for every `β : O` and `α < ΩN 2`,
`nextRef (β + 1) α ≤ Ordinal.nfp (nextRef β) (α + 1)`. -/
theorem nextRef_succ_le_nfp_any (β : O) {α : O} (hα : α < ΩN 2) :
    nextRef (β + 1) α ≤ Ordinal.nfp (nextRef β) (α + 1) := by
  let γ : O := Ordinal.nfp (nextRef β) (α + 1)
  have hiter_lt : ∀ n : ℕ, (nextRef β)^[n] (α + 1) < ΩN 2 := by
    intro n
    induction n with
    | zero => exact omegaN_succ_succ hα
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (nextRef_spec_any β ih).2.1
  have hαγ : α < γ := (lt_add_one α).trans_le (iterate_le_nfp_u (nextRef β) (α + 1) 0)
  have hγ_lim : Order.IsSuccLimit γ := by
    rw [Order.isSuccLimit_iff]
    refine ⟨not_isMin_of_lt ((zero_le (a := α)).trans_lt hαγ), fun b hb => ?_⟩
    obtain ⟨m, hm⟩ := lt_nfp_exists_u hb.lt
    have hstep : (nextRef β)^[m] (α + 1) < (nextRef β)^[m + 1] (α + 1) := by
      rw [Function.iterate_succ_apply']
      exact (nextRef_spec_any β (hiter_lt m)).1
    exact hb.2 hm (hstep.trans_le (iterate_le_nfp_u (nextRef β) (α + 1) (m + 1)))
  have hγE : E γ := by
    rw [O6Gain2.E]
    apply le_antisymm
    · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hγ_lim]
      apply Ordinal.iSup_le
      intro ⟨x, hx⟩
      obtain ⟨m, hm⟩ := lt_nfp_exists_u hx
      have hstep : (nextRef β)^[m] (α + 1) < (nextRef β)^[m + 1] (α + 1) := by
        rw [Function.iterate_succ_apply']
        exact (nextRef_spec_any β (hiter_lt m)).1
      have hEm1 : E ((nextRef β)^[m + 1] (α + 1)) := by
        rw [Function.iterate_succ_apply']
        exact nextRef_E_any β (hiter_lt m)
      exact (pow hEm1 (hm.trans hstep)).le.trans (iterate_le_nfp_u (nextRef β) (α + 1) (m + 1))
    · exact right_le_opow _ one_lt_omega0
  refine nextRef_le hαγ ?_
  rw [GenReflect]
  refine ⟨hγE, fun u hu _ x hx => ?_⟩
  have hu_le : u ≤ β := Order.le_of_lt_add_one hu
  obtain ⟨m, hm⟩ := lt_nfp_exists_u hx
  let c := (nextRef β)^[m + 1] (α + 1)
  have hxc : x < c := hm.trans (by
    dsimp only [c]; rw [Function.iterate_succ_apply']; exact (nextRef_spec_any β (hiter_lt m)).1)
  have hc_lt : c < γ := by
    have h1 : c < (nextRef β)^[m + 2] (α + 1) := by
      rw [Function.iterate_succ_apply']; exact (nextRef_spec_any β (hiter_lt (m + 1))).1
    exact h1.trans_le (iterate_le_nfp_u (nextRef β) (α + 1) (m + 2))
  have href_c : GenReflect [baseN 2] (fsN 2 1) c β := by
    change GenReflect [baseN 2] (fsN 2 1) ((nextRef β)^[m + 1] (α + 1)) β
    rw [Function.iterate_succ_apply']
    exact (nextRef_spec_any β (hiter_lt m)).2.2
  exact ⟨c, hxc, hc_lt, href_c.down hu_le⟩

/-- Any supremum of a monotone family of epsilon numbers over a nonempty linear order is an
epsilon number (whether or not the supremum is attained). -/
theorem E_iSup_of_E_monotone {ι : Type u} [Nonempty ι] [Small.{0} ι]
    {g : ι → O} (hE : ∀ i, E (g i)) :
    E (⨆ i, g i) := by
  by_cases hmax : ∃ i, g i = ⨆ j, g j
  · obtain ⟨i, hi⟩ := hmax
    exact hi ▸ hE i
  · push Not at hmax
    have hlt_sup : ∀ i, g i < ⨆ j, g j := fun i =>
      lt_of_le_of_ne (Ordinal.le_iSup g i) (hmax i)
    have hlim : Order.IsSuccLimit (⨆ j, g j) := by
      rw [Order.isSuccLimit_iff]
      refine ⟨?_, fun b hb => ?_⟩
      · obtain ⟨i₀⟩ := ‹Nonempty ι›
        exact not_isMin_of_lt ((ep (hE i₀)).trans_le (Ordinal.le_iSup g i₀))
      · obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hb.lt
        exact hb.2 hi (hlt_sup i)
    rw [O6Gain2.E]
    apply le_antisymm
    · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
      apply Ordinal.iSup_le
      intro ⟨x, hx⟩
      obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hx
      exact (pow (hE i) hi).le.trans (Ordinal.le_iSup g i)
    · exact right_le_opow _ one_lt_omega0

/-- Finite support of `GenHull` along a monotone family over any nonempty linear order. -/
theorem finiteSupport_gen_linearOrder {ι : Type u} [Nonempty ι] [LinearOrder ι] [Small.{0} ι]
    {const : List O} {fs : List (O → O)} {g : ι → O} (hmono : Monotone g)
    {z : O} (hz : GenHull const fs (⨆ i, g i) z) :
    ∃ i : ι, GenHull const fs (g i) z := by
  induction hz with
  | old h =>
    obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp h
    exact ⟨i, .old hi⟩
  | c hc =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨i₀, .c hc⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨i, hi⟩ := ih₁
    obtain ⟨j, hj⟩ := ih₂
    exact ⟨max i j, .add (hi.up (hmono (le_max_left i j))) (hj.up (hmono (le_max_right i j)))⟩
  | exp _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i, .exp hi⟩
  | app hf _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i, .app hf hi⟩

/-- **Unified unrestricted cofinal-limit law for `nextRef`:**
For any nonempty linear order `ι` (`Small.{0} ι`), any monotone cofinal sequence `f : ι → O`
below `lam`, and any `α < ΩN 2` (with **no** upper bound on `lam` or `f`),
`nextRef lam α ≤ ⨆ i, nextRef (f i) α`. -/
theorem nextRef_limit_le_iSup_any {ι : Type u} [Nonempty ι] [LinearOrder ι] [Small.{0} ι]
    {lam α : O} (hα : α < ΩN 2)
    {f : ι → O} (hmono : Monotone f) (hcof : ∀ u < lam, ∃ i, u < f i) :
    nextRef lam α ≤ ⨆ i, nextRef (f i) α := by
  let g : ι → O := fun i => nextRef (f i) α
  let γ : O := ⨆ i, g i
  have hg_mono : Monotone g := fun i j hij => nextRef_mono_left_any hα (hmono hij)
  have hγE : E γ := E_iSup_of_E_monotone (fun i => nextRef_E_any (f i) hα)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hαγ : α < γ := (nextRef_spec_any (f i₀) hα).1.trans_le (Ordinal.le_iSup g i₀)
  refine nextRef_le hαγ ?_
  rw [GenReflect]
  refine ⟨hγE, fun u hu hu_hull x hx => ?_⟩
  obtain ⟨i₁, hi₁⟩ := hcof u hu
  obtain ⟨i₂, hi₂⟩ := Ordinal.lt_iSup_iff.mp hx
  obtain ⟨i₃, hi₃⟩ := finiteSupport_gen_linearOrder hg_mono hu_hull
  let i := max (max i₁ i₂) i₃
  have hui : u < f i := hi₁.trans_le (hmono ((le_max_left i₁ i₂).trans (le_max_left _ i₃)))
  have hxi : x < g i := hi₂.trans_le (hg_mono ((le_max_right i₁ i₂).trans (le_max_left _ i₃)))
  have hhi : GenHull [baseN 2] (fsN 2 1) (g i) u :=
    hi₃.up (hg_mono (le_max_right (max i₁ i₂) i₃))
  obtain ⟨c, hxc, hci, hrc⟩ := (nextRef_spec_any (f i) hα).2.2.sub hui hhi hxi
  exact ⟨c, hxc, hci.trans_le (Ordinal.le_iSup g i), hrc⟩

end UnrestrictedNextRef

/-! ### Section 2: Exact Fixed-Point Structure of `psiN 2 1` on `[0, ΩN 2]` and Strict Jump at `ΩN 2 + 1` -/

section PsiTwoOneFixedPoint

/-- Monotonicity of `psiN 2 1` for all ordinals. -/
theorem psiN_two_one_mono {a b : O} (hab : a ≤ b) : psiN 2 1 a ≤ psiN 2 1 b :=
  genPsi_le (psiN_spec 2 1 b).1 ((psiN_spec 2 1 b).2.2.down hab)

/-- For any epsilon number `b < ΩN 2`, the `fsN 2 1 = []` hull `GenHull [baseN 2] (fsN 2 1) b`
contains no ordinals in `[b, ΩN 2)`. -/
theorem genHull_two_one_lt_omegaN_two {b u : O} (hb : E b)
    (hu_hull : GenHull [baseN 2] (fsN 2 1) b u) (hu_lt : u < ΩN 2) : u < b := by
  induction hu_hull with
  | old h => exact h
  | c hc =>
    simp only [List.mem_singleton] at hc
    subst hc
    exact False.elim (lt_irrefl _ hu_lt)
  | add _ _ ih₁ ih₂ =>
    exact plus hb (ih₁ (le_self_add.trans_lt hu_lt)) (ih₂ (le_add_self.trans_lt hu_lt))
  | exp _ ih =>
    exact pow hb (ih ((right_le_opow _ one_lt_omega0).trans_lt hu_lt))
  | app hf _ _ =>
    have hfs : fsN 2 1 = [] := rfl
    rw [hfs] at hf
    exact False.elim (List.not_mem_nil hf)

/-- The least fixed point of `psiN 2 1` above `ΩN 1`: `psi1Lfp := Ordinal.nfp (psiN 2 1) (ΩN 1)`. -/
noncomputable def psi1Lfp : O := Ordinal.nfp (psiN 2 1) (ΩN 1)

theorem psiN_two_one_iter_strictMono :
    StrictMono (fun n : ℕ => (psiN 2 1)^[n] (ΩN 1)) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  induction n with
  | zero =>
    exact show ΩN 1 < psiN 2 1 (ΩN 1) from (psiN_spec 2 1 (ΩN 1)).1
  | succ n ih =>
    have hle : (psiN 2 1)^[n + 1] (ΩN 1) ≤ psiN 2 1 ((psiN 2 1)^[n + 1] (ΩN 1)) := by
      have h1 : (psiN 2 1)^[n + 1] (ΩN 1) = psiN 2 1 ((psiN 2 1)^[n] (ΩN 1)) :=
        Function.iterate_succ_apply' (psiN 2 1) n (ΩN 1)
      rw [h1]
      exact psiN_two_one_mono (h1 ▸ ih.le)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact psiN_lt_of_hull ih (GenHull.old (ih.trans_le hle))

theorem omegaN_one_lt_psi1Lfp : ΩN 1 < psi1Lfp :=
  (psiN_two_one_iter_strictMono (Nat.zero_lt_one)).trans_le
    (iterate_le_nfp_u (psiN 2 1) (ΩN 1) 1)

theorem psi1Lfp_lt_omegaN_two : psi1Lfp < ΩN 2 := by
  have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((2 : ℕ) : Ordinal.{0})) := by
    rw [Cardinal.lift_id, Cardinal.mk_nat]
    exact aleph0_lt_aleph_succ 1
  refine (Ordinal.nfp_le fun n => Ordinal.le_iSup (fun j : ℕ => (psiN 2 1)^[j] (ΩN 1)) n).trans_lt ?_
  refine iSup_lt_omegaN_succ hnat fun n => ?_
  cases n with
  | zero => exact omegaN_strictMono (Nat.lt_succ_self 1)
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact (psiN_spec 2 1 _).2.1

theorem psi1Lfp_E : E psi1Lfp := by
  have heq : psi1Lfp = ⨆ n : ℕ, (psiN 2 1)^[n + 1] (ΩN 1) := by
    apply le_antisymm
    · refine Ordinal.nfp_le fun n => ?_
      exact (psiN_two_one_iter_strictMono (Nat.lt_succ_self n)).le.trans
        (Ordinal.le_iSup (fun m : ℕ => (psiN 2 1)^[m + 1] (ΩN 1)) n)
    · refine Ordinal.iSup_le fun n => iterate_le_nfp_u (psiN 2 1) (ΩN 1) (n + 1)
  rw [heq]
  exact E_iSup_of_E_monotone
    (fun n => by rw [Function.iterate_succ_apply']; exact psiN_E 2 1 _)

theorem genReflect_psi1Lfp_omegaN_two :
    GenReflect [baseN 2] (fsN 2 1) psi1Lfp (ΩN 2) := by
  rw [GenReflect]
  refine ⟨psi1Lfp_E, fun u hu hu_hull x hx => ?_⟩
  have hu_lt : u < psi1Lfp := genHull_two_one_lt_omegaN_two psi1Lfp_E hu_hull hu
  obtain ⟨n₁, hn₁⟩ := lt_nfp_exists_u hu_lt
  obtain ⟨n₂, hn₂⟩ := lt_nfp_exists_u hx
  let n := max n₁ n₂
  let c := (psiN 2 1)^[n + 1] (ΩN 1)
  have hxn : x < (psiN 2 1)^[n] (ΩN 1) :=
    hn₂.trans_le (psiN_two_one_iter_strictMono.monotone (le_max_right n₁ n₂))
  have hun : u < (psiN 2 1)^[n] (ΩN 1) :=
    hn₁.trans_le (psiN_two_one_iter_strictMono.monotone (le_max_left n₁ n₂))
  have hxc : x < c := hxn.trans (psiN_two_one_iter_strictMono (Nat.lt_succ_self n))
  have hc_lt : c < psi1Lfp :=
    (psiN_two_one_iter_strictMono (Nat.lt_succ_self (n + 1))).trans_le
      (iterate_le_nfp_u (psiN 2 1) (ΩN 1) (n + 2))
  have href : GenReflect [baseN 2] (fsN 2 1) c ((psiN 2 1)^[n] (ΩN 1)) := by
    dsimp only [c]; rw [Function.iterate_succ_apply']
    exact (psiN_spec 2 1 _).2.2
  exact ⟨c, hxc, hc_lt, href.down hun.le⟩

/-- **Exact fixed-point evaluation at `ΩN 2`:** `psiN 2 1 (ΩN 2) = psi1Lfp`. -/
theorem psiN_two_one_omegaN_two_eq : psiN 2 1 (ΩN 2) = psi1Lfp := by
  apply le_antisymm
  · exact genPsi_le omegaN_one_lt_psi1Lfp genReflect_psi1Lfp_omegaN_two
  · refine Ordinal.nfp_le fun n => ?_
    induction n with
    | zero => exact (psiN_spec 2 1 (ΩN 2)).1.le
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact psiN_two_one_mono (ih.trans (psiN_spec 2 1 (ΩN 2)).2.1.le)

/-- `psi1Lfp` is a fixed point of `psiN 2 1`. -/
theorem psiN_two_one_psi1Lfp_eq : psiN 2 1 psi1Lfp = psi1Lfp := by
  apply le_antisymm
  · exact (psiN_two_one_mono psi1Lfp_lt_omegaN_two.le).trans_eq psiN_two_one_omegaN_two_eq
  · refine Ordinal.nfp_le fun n => ?_
    cases n with
    | zero => exact (psiN_spec 2 1 psi1Lfp).1.le
    | succ n =>
      rw [Function.iterate_succ_apply']
      exact psiN_two_one_mono (iterate_le_nfp_u (psiN 2 1) (ΩN 1) n)

/-- `psiN 2 1` is constant on `[psi1Lfp, ΩN 2]`. -/
theorem psiN_two_one_const_on_lfp_omegaN_two {β : O} (h1 : psi1Lfp ≤ β) (h2 : β ≤ ΩN 2) :
    psiN 2 1 β = psi1Lfp :=
  le_antisymm
    ((psiN_two_one_mono h2).trans_eq psiN_two_one_omegaN_two_eq)
    (psiN_two_one_psi1Lfp_eq.symm.trans_le (psiN_two_one_mono h1))

/-- Below `psi1Lfp`, `psiN 2 1` is strictly inflationary: `∀ x < psi1Lfp, x < psiN 2 1 x`. -/
theorem lt_psiN_two_one_of_lt_lfp {x : O} (hx : x < psi1Lfp) : x < psiN 2 1 x := by
  by_contra hle
  push Not at hle
  have hge : ∀ n : ℕ, (psiN 2 1)^[n] (ΩN 1) ≤ x := by
    intro n
    induction n with
    | zero => exact (psiN_spec 2 1 x).1.le.trans hle
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (psiN_two_one_mono ih).trans hle
  exact hx.not_ge (Ordinal.nfp_le hge)

theorem le_psiN_two_one_of_le_lfp {x : O} (hx : x ≤ psi1Lfp) : x ≤ psiN 2 1 x := by
  rcases hx.lt_or_eq with hlt | rfl
  · exact (lt_psiN_two_one_of_lt_lfp hlt).le
  · exact psiN_two_one_psi1Lfp_eq.ge

/-- **Strict jump across `ΩN 2 = baseN 2`:** `psiN 2 1 (ΩN 2) < psiN 2 1 (ΩN 2 + 1) ≤ psiN 2 1 (capN 2)`. -/
theorem psiN_two_one_omegaN_two_lt_succ :
    psiN 2 1 (ΩN 2) < psiN 2 1 (ΩN 2 + 1) :=
  psiN_lt_of_hull (lt_add_one (ΩN 2)) (GenHull.c (List.mem_singleton_self (baseN 2)))

theorem psiN_two_one_succ_le_capN :
    psiN 2 1 (ΩN 2 + 1) ≤ psiN 2 1 (capN 2) :=
  psiN_two_one_mono (plus (capN_E 2) (baseN_lt_capN 2) (big (capN_E 2))).le

end PsiTwoOneFixedPoint

/-! ### Section 3: Exact `psiN 2 1`–`floorJoin 2 0` Commutation and Sharp `ΩN 2`-Ceiling Barrier -/

section FloorJoinCommutationAndBarrier

/-- Hull floor-join predicate matching `ConeDownFamilyUnionJoin.FloorJoinPred` verbatim. -/
def FloorJoinPred (N k : ℕ) (p : O) (f : O → O) (t : O) : Prop :=
  t < ΩN (k + 2) ∧
  ∀ a, E a → p < a → a < ΩN (k + 1) → ∀ z < t, GenHull [baseN N] (fsN N k) a z →
    ∃ q < a, z < f q

/-- Hull floor-join operator `J` matching `ConeDownFamilyUnionJoin.floorJoin` verbatim. -/
noncomputable def floorJoin (N k : ℕ) (p : O) (f : O → O) : O :=
  sSup {t : O | FloorJoinPred N k p f t}

theorem floorJoinPred_zero (N k : ℕ) (p : O) (f : O → O) :
    FloorJoinPred N k p f 0 :=
  ⟨omegaN_pos (k + 2), fun _ _ _ _ z hz _ => False.elim ((not_lt_of_ge (zero_le (a := z))) hz)⟩

theorem floorJoin_le_omegaN (N k : ℕ) (p : O) (f : O → O) :
    floorJoin N k p f ≤ ΩN (k + 2) :=
  csSup_le' fun _ ht => ht.1.le

theorem le_floorJoin {N k : ℕ} {p t : O} {f : O → O} (ht : FloorJoinPred N k p f t) :
    t ≤ floorJoin N k p f :=
  le_csSup ⟨ΩN (k + 2), fun _ h => h.1.le⟩ ht

theorem floorJoin_spec {N k : ℕ} {p : O} {f : O → O}
    {a : O} (ea : E a) (pa : p < a) (ha_lt : a < ΩN (k + 1))
    {z : O} (hz : z < floorJoin N k p f) (hc : GenHull [baseN N] (fsN N k) a z) :
    ∃ q < a, z < f q := by
  have hne : {t : O | FloorJoinPred N k p f t}.Nonempty := ⟨0, floorJoinPred_zero N k p f⟩
  obtain ⟨t, ht, hzt⟩ := (lt_csSup_iff ⟨ΩN (k + 2), fun _ h => h.1.le⟩ hne).mp hz
  exact ht.2 a ea pa ha_lt z hzt hc

/-- **Unconditional `psiN 2 1`–`floorJoin 2 0` commutation for every monotone floor profile:**
`psiN 2 1 (floorJoin 2 0 p f) ≤ floorJoin 2 0 p (fun q => psiN 2 1 (f q))`. -/
theorem psiN_floorJoin_le_floorJoin_psiN {p : O} {f : O → O} (hf : Monotone f) :
    psiN 2 1 (floorJoin 2 0 p f) ≤ floorJoin 2 0 p (fun q => psiN 2 1 (f q)) := by
  set J : O := floorJoin 2 0 p f
  have hJ_le : J ≤ ΩN 2 := floorJoin_le_omegaN 2 0 p f
  have hpsiJ_lt : psiN 2 1 J < ΩN 2 := (psiN_spec 2 1 J).2.1
  have hpsiJ_le_lfp : psiN 2 1 J ≤ psi1Lfp :=
    (psiN_two_one_mono hJ_le).trans_eq psiN_two_one_omegaN_two_eq
  refine le_floorJoin ⟨hpsiJ_lt, fun a ea pa ha_lt z hz hc => ?_⟩
  induction hc with
  | @old z hz_a =>
    refine ⟨0, ep ea, ?_⟩
    exact (hz_a.trans ha_lt).trans (psiN_spec 2 1 (f 0)).1
  | @c z hc_mem =>
    simp only [List.mem_singleton] at hc_mem
    subst hc_mem
    exact False.elim (hz.not_ge hpsiJ_lt.le)
  | @add u v _ _ ihu ihv =>
    obtain ⟨q₁, hq₁, hu⟩ := ihu (le_self_add.trans_lt hz)
    obtain ⟨q₂, hq₂, hv⟩ := ihv (le_add_self.trans_lt hz)
    refine ⟨max q₁ q₂, max_lt hq₁ hq₂, ?_⟩
    exact plus (psiN_E 2 1 (f (max q₁ q₂)))
      (hu.trans_le (psiN_two_one_mono (hf (le_max_left q₁ q₂))))
      (hv.trans_le (psiN_two_one_mono (hf (le_max_right q₁ q₂))))
  | @exp u _ ihu =>
    obtain ⟨q, hq, hu⟩ := ihu ((right_le_opow u one_lt_omega0).trans_lt hz)
    exact ⟨q, hq, pow (psiN_E 2 1 (f q)) hu⟩
  | @app g u hg hu_hull _ =>
    have hg_eq : g = psiN 2 1 := by
      have hfs : fsN 2 0 = [psiN 2 1] := rfl
      rw [hfs, List.mem_singleton] at hg
      exact hg
    subst hg_eq
    have hu_lt_J : u < J := by
      by_contra hle
      push Not at hle
      exact hz.not_ge (psiN_two_one_mono hle)
    have hu_lt_lfp : u < psi1Lfp := by
      by_contra hle
      push Not at hle
      have h1 : psi1Lfp ≤ psiN 2 1 u :=
        psiN_two_one_psi1Lfp_eq.symm.trans_le (psiN_two_one_mono hle)
      exact hz.not_ge (hpsiJ_le_lfp.trans h1)
    obtain ⟨q, hq, hu_fq⟩ := floorJoin_spec ea pa ha_lt hu_lt_J hu_hull
    have hu_lt_psifq : u < psiN 2 1 (f q) := by
      rcases le_or_gt (f q) psi1Lfp with hle | hgt
      · exact hu_fq.trans_le (le_psiN_two_one_of_le_lfp hle)
      · exact hu_lt_lfp.trans_le
          (psiN_two_one_psi1Lfp_eq.symm.trans_le (psiN_two_one_mono hgt.le))
    exact ⟨q, hq, psiN_lt_of_hull hu_fq (GenHull.old hu_lt_psifq)⟩

/-- **Sharp `ΩN 2`-ceiling barrier for `floorJoin 2 0`:**
Because `floorJoin 2 0 p f ≤ ΩN 2` unconditionally, `psiN 2 1 (floorJoin 2 0 p f)` is capped at
`psi1Lfp = psiN 2 1 (ΩN 2)` and lies strictly below `psiN 2 1 (ΩN 2 + 1) ≤ psiN 2 1 (capN 2)`.
Thus `floorJoin 2 0` alone cannot reach `psiN 2 1 (capN 2)` without the index profile crossing
`ΩN 2 = baseN 2`. -/
theorem psiN_floorJoin_le_lfp (p : O) (f : O → O) :
    psiN 2 1 (floorJoin 2 0 p f) ≤ psi1Lfp :=
  (psiN_two_one_mono (floorJoin_le_omegaN 2 0 p f)).trans_eq psiN_two_one_omegaN_two_eq

theorem psiN_floorJoin_lt_psiN_succ (p : O) (f : O → O) :
    psiN 2 1 (floorJoin 2 0 p f) < psiN 2 1 (ΩN 2 + 1) :=
  (psiN_floorJoin_le_lfp p f).trans_lt
    (psiN_two_one_omegaN_two_eq ▸ psiN_two_one_omegaN_two_lt_succ)

theorem psiN_floorJoin_lt_psiN_capN (p : O) (f : O → O) :
    psiN 2 1 (floorJoin 2 0 p f) < psiN 2 1 (capN 2) :=
  (psiN_floorJoin_lt_psiN_succ p f).trans_le psiN_two_one_succ_le_capN

end FloorJoinCommutationAndBarrier

/-! ### Section 4: Unrestricted `GoodU'` and `GoodC'` Above `ΩN 1` and `ΩN 2` -/

section UnrestrictedGoodUC

/-- Unrestricted family-level `U (sig 1)` reflection strength for **arbitrary** `β : O`. -/
def GoodU' (q β : O) (G : Fam (U (sig 1))) : Prop :=
  (∀ u, G u → IncStage 0 u) ∧
  ∀ ⦃p α : O⦄ ⦃P : Fam (Tree (sig 1))⦄, q ≤ p → ΩN 1 ≤ α → α < ΩN 2 →
    MultiStrongKF 2 0 (by omega) p α P →
    MultiStrongKF 2 0 (by omega) p (nextRef β α) (pair (fun v u => u v) P G)

/-- Unrestricted family-level `C (sig 1)` reflection-shift strength: `K` shifts `GoodU' p β G`
to `GoodU' p (β + δ)` for **arbitrary** `β : O` (no `β < ΩN 1` or `δ < ΩN 1` ceiling). -/
def GoodC' (q δ : O) (K : Fam (C (sig 1))) : Prop :=
  (∀ c, K c → ExtStage0 c) ∧
  ∀ ⦃p β : O⦄ ⦃G : Fam (U (sig 1))⦄, q ≤ p →
    GoodU' p β G → GoodU' p (β + δ) (pair (fun u c => c u) G K)

theorem goodU'_of_goodU {q β : O} {G : Fam (U (sig 1))} (h : GoodU q β G) : GoodU' q β G := h

theorem goodU'_weaken {p q β₁ β₂ : O} {G : Fam (U (sig 1))}
    (hG : GoodU' p β₂ G) (hpq : p ≤ q) (h12 : β₁ ≤ β₂) :
    GoodU' q β₁ G := by
  refine ⟨hG.1, fun p' α P hqp' hα_ge hα_lt hP => ?_⟩
  exact multiStrongKF_weaken (hG.2 (hpq.trans hqp') hα_ge hα_lt hP) le_rfl
    (nextRef_mono_left_any hα_lt h12)

theorem goodU'_pendingK_zero : GoodU' 0 0 (one (pendingK 1 0)) :=
  goodU'_of_goodU goodU_pendingK_zero

/-- Unrestricted `muK 1` shift: `GoodC' 0 1 (one (muK 1))` holds for **every** `β : O`. -/
theorem goodC'_muK_one : GoodC' 0 1 (one (muK 1)) := by
  refine ⟨by rintro _ rfl; exact extStage0_muK_one, ?_⟩
  intro p β G _ hG
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, hu, _, rfl, rfl⟩
    exact incStage_muK (hG.1 u hu)
  · intro p' α P hpp' hα_ge hα_lt hP
    let Q := pair (fun v u => u v) P (pair (fun u c => c u) G (one (muK 1)))
    have hiter : ∀ j : ℕ, ∃ H : Fam (Tree (sig 1)),
        (nextRef β)^[j] α < ΩN 2 ∧
        ΩN 1 ≤ (nextRef β)^[j] α ∧
        MultiStrongKF 2 0 (by omega) p' ((nextRef β)^[j] α) H ∧
        (∀ v, P v → ∀ u, G u → H (u^[j] v)) := by
      intro j
      induction j with
      | zero =>
        exact ⟨P, hα_lt, hα_ge, hP, fun _ hv _ _ => hv⟩
      | succ j ih =>
        obtain ⟨H, hlt, hge, hH, hmem⟩ := ih
        refine ⟨pair (fun v u => u v) H G, ?_, ?_, ?_, ?_⟩
        · rw [Function.iterate_succ_apply']; exact (nextRef_spec_any β hlt).2.1
        · rw [Function.iterate_succ_apply']; exact hge.trans (nextRef_spec_any β hlt).1.le
        · rw [Function.iterate_succ_apply']; exact hG.2 hpp' hge hlt hH
        · intro v hv u hu
          rw [Function.iterate_succ_apply']
          exact ⟨u^[j] v, hmem v hv u hu, u, hu, rfl⟩
    have hsub : ∀ n : ℕ, PartK 0 (MTest 2 0 (by omega)).r (MTest 2 0 (by omega)).R Q p'
        ((nextRef β)^[2 ^ (n + 1)] α) := by
      intro n
      obtain ⟨H, _, _, hH, hmem⟩ := hiter (2 ^ (n + 1))
      refine ⟨H, hH, ?_⟩
      rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
      refine ⟨dy u v (n + 1), hmem v hv u hu, ?_⟩
      intro ds c₀ q₀ hx hc₀ u₀ hu₀
      have h1 : evalM 0 (evalStage 0 ds c₀ u₀ (dy u v (n + 1)) x) ≤
          evalM 0 (evalStage 0 ds c₀ u₀ (nodeF u .z v) x) := by
        rw [nodeF, evalStage_lim, evalM_lim_tree]
        exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy u v (j + 1)) x)) n
      exact h1.trans (stageRel_nodeF_zero_le_muK (hG.1 u hu) x v ds c₀ q₀ hx hc₀ u₀ hu₀)
    have hjoin : MultiStrongKF 2 0 (by omega) p' (Ordinal.nfp (nextRef β) (α + 1)) Q := by
      refine (MTest 2 0 (by omega)).join ⟨p', le_rfl, _, hsub 0⟩ ?_
      intro a _ pa _ z hz _
      obtain ⟨m, hm⟩ := lt_nfp_exists_u hz
      have hstep : (nextRef β)^[m] (α + 1) ≤ (nextRef β)^[m + 1] α := by
        rw [Function.iterate_succ_apply]
        have h1 : α + 1 ≤ nextRef β α := Order.add_one_le_of_lt (nextRef_spec_any β hα_lt).1
        have hmono : ∀ k a b, a < ΩN 2 → b < ΩN 2 → a ≤ b →
            (nextRef β)^[k] a ≤ (nextRef β)^[k] b ∧ (nextRef β)^[k] b < ΩN 2 := by
          intro k
          induction k with
          | zero => intro a b _ hb hab; exact ⟨hab, hb⟩
          | succ k ihk =>
            intro a b ha hb hab
            obtain ⟨h1', h2'⟩ := ihk a b ha hb hab
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            exact ⟨nextRef_mono_right_any β h2' h1', (nextRef_spec_any β h2').2.1⟩
        exact (hmono m (α + 1) (nextRef β α) (omegaN_succ_succ hα_lt)
          (nextRef_spec_any β hα_lt).2.1 h1).1
      have hinc : ∀ k₁ k₂, k₁ ≤ k₂ → (nextRef β)^[k₁] α ≤ (nextRef β)^[k₂] α := by
        intro k₁ k₂ h12
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
        clear h12
        induction d with
        | zero => simp
        | succ d ihd =>
          have hlt_d : (nextRef β)^[k₁ + d] α < ΩN 2 := (hiter (k₁ + d)).choose_spec.1
          rw [← Nat.add_assoc, Function.iterate_succ_apply']
          exact ihd.trans (nextRef_spec_any β hlt_d).1.le
      have hpow : m + 1 ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self (n := m + 1)).le
      exact ⟨p', pa, _, hm.trans_le (hstep.trans (hinc (m + 1) (2 ^ (m + 1)) hpow)), hsub m⟩
    exact multiStrongKF_weaken hjoin le_rfl (nextRef_succ_le_nfp_any β hα_lt)

/-- Unrestricted `nodeB c .z` ω-amplification: holds for **every** `β : O` and **every** `δ > 0`. -/
theorem goodC'_nodeB_zero {q δ : O} {K : Fam (C (sig 1))}
    (hδ_pos : 0 < δ) (hK : GoodC' q δ K) :
    GoodC' q (δ * ω) (fun d => ∃ c, K c ∧ d = nodeB c .z) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact extStage0_nodeB (hK.1 c hc) .z
  · intro p β G hqp hG
    refine ⟨?_, ?_⟩
    · rintro _ ⟨u, hu, _, ⟨c, hc, rfl⟩, rfl⟩
      exact incStage_of_extStage0 (extStage0_nodeB (hK.1 c hc) .z) (hG.1 u hu)
    · intro p' α P hpp' hα_ge hα_lt hP
      let Q := pair (fun v u => u v) P (pair (fun u c => c u) G (fun d => ∃ c, K c ∧ d = nodeB c .z))
      have hiter : ∀ j : ℕ, ∃ G' : Fam (U (sig 1)),
          GoodU' p (β + δ * (j : O)) G' ∧
          (∀ u, G u → ∀ c, K c → G' (c^[j] u)) := by
        intro j
        induction j with
        | zero =>
          simp only [Nat.cast_zero, mul_zero, add_zero]
          exact ⟨G, hG, fun _ hu _ _ => hu⟩
        | succ j ih =>
          obtain ⟨G', hG', hmem⟩ := ih
          rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
          refine ⟨pair (fun u c => c u) G' K, hK.2 hqp hG', ?_⟩
          intro u hu c hc
          rw [Function.iterate_succ_apply']
          exact ⟨c^[j] u, hmem u hu c hc, c, hc, rfl⟩
      have hsub : ∀ n : ℕ, PartK 0 (MTest 2 0 (by omega)).r (MTest 2 0 (by omega)).R Q p'
          (nextRef (β + δ * ((2 ^ (n + 1) : ℕ) : O)) α) := by
        intro n
        obtain ⟨G', hG', hmem⟩ := hiter (2 ^ (n + 1))
        refine ⟨pair (fun v u => u v) P G', ?_, ?_⟩
        · exact hG'.2 hpp' hα_ge hα_lt hP
        · rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
          refine ⟨dy c u (n + 1) v, ⟨v, hv, dy c u (n + 1), hmem u hu c hc, rfl⟩, ?_⟩
          intro ds c₀ q₀ hx hc₀ u₀ hu₀
          rw [nodeB, evalStage_lim, evalM_lim_tree]
          exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy c u (j + 1) v) x)) n
      have hjoin : MultiStrongKF 2 0 (by omega) p'
          (⨆ n : ℕ, nextRef (β + δ * ((2 ^ (n + 1) : ℕ) : O)) α) Q := by
        refine (MTest 2 0 (by omega)).join ⟨p', le_rfl, _, hsub 0⟩ ?_
        intro a _ pa _ z hz _
        obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hz
        exact ⟨p', pa, _, hn, hsub n⟩
      have hle : nextRef (β + δ * ω) α ≤ ⨆ n : ℕ, nextRef (β + δ * ((2 ^ (n + 1) : ℕ) : O)) α := by
        refine nextRef_limit_le_iSup_any hα_lt ?_ ?_
        · intro n₁ n₂ h12
          exact ((isNormal_add_right β).comp (isNormal_mul_right hδ_pos)).monotone
            (Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.add_le_add_right h12 1)))
        · intro u hu
          have hnorm := (isNormal_add_right β).comp (isNormal_mul_right hδ_pos)
          obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hu
          exact ⟨j, hj.trans (hnorm.strictMono
            (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))⟩
      exact multiStrongKF_weaken hjoin le_rfl hle

/-- **Unrestricted transfinite `nodeB` reflection-shift hierarchy:**
For every `i < ΩN 1`, every `δ > 0`, and every `GoodC' q δ K`,
`aboveB K i := pair (fun c t => nodeB c (weaken t)) K (aboveK 0 i)` satisfies
`GoodC' q (δ * ω ^ (1 + i))` — acting on **every** `GoodU' p β G` with **arbitrary** `β : O`
(including `β ≥ ΩN 1` and `β ≥ ΩN 2`). -/
theorem goodC'_aboveB (i : O) (hi : i < ΩN 1) :
    ∀ {q δ : O} {K : Fam (C (sig 1))}, 0 < δ → GoodC' q δ K →
      GoodC' q (δ * ω ^ (1 + i)) (pair (fun c t => nodeB c (weaken t)) K (aboveK 0 i)) := by
  induction i using Ordinal.limitRecOn with
  | zero =>
    intro q δ K hδ_pos hK
    rw [add_zero, opow_one]
    have h0 := goodC'_nodeB_zero hδ_pos hK
    refine ⟨?_, ?_⟩
    · rintro _ ⟨c, hc, y, _, rfl⟩
      exact extStage0_nodeB (hK.1 c hc) (weaken y)
    · intro p β G hqp hG
      refine ⟨?_, ?_⟩
      · rintro _ ⟨u, hu, _, ⟨c, hc, y, _, rfl⟩, rfl⟩
        exact incStage_of_extStage0 (extStage0_nodeB (hK.1 c hc) (weaken y)) (hG.1 u hu)
      · intro p' α P hpp' hα_ge hα_lt hP
        have hbase := (h0.2 hqp hG).2 hpp' hα_ge hα_lt hP
        apply (MTest 2 0 (by omega)).project hbase
        rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, y, _, rfl⟩, rfl⟩, rfl⟩
        refine ⟨nodeB c .z u v, ⟨v, hv, nodeB c .z u, ⟨u, hu, nodeB c .z, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        exact stageRel_nodeB_zero_le_weaken (hK.1 c hc) (hG.1 u hu) y x v
  | add_one j ih =>
    intro q δ K hδ_pos hK
    have hj_lt : j < ΩN 1 := (lt_add_one j).trans hi
    have hK1 : GoodC' q (δ * ω ^ (1 + j)) (pair (fun c t => nodeB c (weaken t)) K (aboveK 0 j)) :=
      ih hj_lt hδ_pos hK
    have hδ1_pos : 0 < δ * ω ^ (1 + j) := mul_pos hδ_pos (opow_pos _ omega0_pos)
    have hK2 : GoodC' q ((δ * ω ^ (1 + j)) * ω ^ (1 + j))
        (pair (fun c t => nodeB c (weaken t))
          (pair (fun c t => nodeB c (weaken t)) K (aboveK 0 j)) (aboveK 0 j)) :=
      ih hj_lt hδ1_pos hK1
    refine ⟨?_, ?_⟩
    · rintro _ ⟨c, hc, y, _, rfl⟩
      exact extStage0_nodeB (hK.1 c hc) (weaken y)
    · intro p β G hqp hG
      refine ⟨?_, ?_⟩
      · rintro _ ⟨u, hu, _, ⟨c, hc, y, _, rfl⟩, rfl⟩
        exact incStage_of_extStage0 (extStage0_nodeB (hK.1 c hc) (weaken y)) (hG.1 u hu)
      · intro p' α P hpp' hα_ge hα_lt hP
        have hstep2 := (hK2.2 hqp hG).2 hpp' hα_ge hα_lt hP
        have hproj : MultiStrongKF 2 0 (by omega) p' (nextRef (β + (δ * ω ^ (1 + j)) * ω ^ (1 + j)) α)
            (pair (fun v u => u v) P (pair (fun u c => c u) G
              (pair (fun c t => nodeB c (weaken t)) K (aboveK 0 (j + 1))))) := by
          apply (MTest 2 0 (by omega)).project hstep2
          rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, y, hy, rfl⟩, rfl⟩, rfl⟩
          have hsub : ∃ y' : Tree (sig 0), j ≤ evalM 0 y' ∧
              stageRel 0 x (nodeB (nodeB c (weaken y')) (weaken y') u v) (nodeB c (weaken y) u v) := by
            have hk : j < evalM 0 y := lt_of_lt_of_le (lt_add_one j) hy
            clear hy
            induction y with
            | z =>
              rw [evalM_zero_tree] at hk
              exact False.elim ((not_lt_of_ge (zero_le (a := j))) hk)
            | s y =>
              rw [evalM_succ_tree] at hk
              refine ⟨y, Order.lt_add_one_iff.mp hk, ?_⟩
              intro ds c₀ q₀ hx hc₀ u₀ hu₀
              change evalM 0 (evalStage 0 ds c₀ u₀ (nodeB (nodeB c (weaken y)) (weaken y) u v) x) ≤
                evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (.s (weaken y)) u v) x)
              have hdy : dy (fun e => nodeB e (weaken y)) c 1 = nodeB (nodeB c (weaken y)) (weaken y) := rfl
              rw [nodeB, evalStage_lim, evalM_lim_tree]
              exact hdy ▸ Ordinal.le_iSup
                (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => nodeB e (weaken y)) c (n + 1) u v) x)) 0
            | lim f ihf =>
              rw [evalM_lim_tree] at hk
              obtain ⟨b, bh⟩ := Ordinal.lt_iSup_iff.mp hk
              obtain ⟨y', hy', hrel⟩ := ihf (b + 1) bh
              refine ⟨y', hy', fun ds c₀ q₀ hx hc₀ u₀ hu₀ => ?_⟩
              change evalM 0 (evalStage 0 ds c₀ u₀ (nodeB (nodeB c (weaken y')) (weaken y') u v) x) ≤
                evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (.lim fun n => weaken (f n)) u v) x)
              rw [nodeB, evalStage_lim, evalM_lim_tree]
              exact (hrel ds c₀ q₀ hx hc₀ u₀ hu₀).trans
                (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (weaken (f (n + 1))) u v) x)) b)
            | ask r _ => exact absurd r.isLt (by simp [sig])
          obtain ⟨y', hy', hrel⟩ := hsub
          exact ⟨nodeB (nodeB c (weaken y')) (weaken y') u v,
            ⟨v, hv, nodeB (nodeB c (weaken y')) (weaken y') u,
              ⟨u, hu, nodeB (nodeB c (weaken y')) (weaken y'),
                ⟨nodeB c (weaken y'), ⟨c, hc, y', hy', rfl⟩, y', hy', rfl⟩, rfl⟩, rfl⟩,
            hrel⟩
        have hle_exp : δ * ω ^ (1 + (j + 1)) ≤ (δ * ω ^ (1 + j)) * ω ^ (1 + j) := by
          rw [← add_assoc, opow_add_one, ← mul_assoc]
          exact mul_le_mul_right
            (by simpa [opow_one] using opow_le_opow_right omega0_pos (le_self_add (a := 1) (b := j))) _
        exact multiStrongKF_weaken hproj le_rfl
          (nextRef_mono_left_any hα_lt (add_le_add le_rfl hle_exp))
  | limit lam hlim ih =>
    intro q δ K hδ_pos hK
    refine ⟨?_, ?_⟩
    · rintro _ ⟨c, hc, y, _, rfl⟩
      exact extStage0_nodeB (hK.1 c hc) (weaken y)
    · intro p β G hqp hG
      refine ⟨?_, ?_⟩
      · rintro _ ⟨u, hu, _, ⟨c, hc, y, _, rfl⟩, rfl⟩
        exact incStage_of_extStage0 (extStage0_nodeB (hK.1 c hc) (weaken y)) (hG.1 u hu)
      · intro p' α P hpp' hα_ge hα_lt hP
        let Q := pair (fun v u => u v) P (pair (fun u c => c u) G
          (pair (fun c t => nodeB c (weaken t)) K (aboveK 0 lam)))
        haveI : Nonempty (Set.Iio lam) := ⟨⟨0, hlim.pos⟩⟩
        have hsub : ∀ j : Set.Iio lam,
            PartK 0 (MTest 2 0 (by omega)).r (MTest 2 0 (by omega)).R Q p'
              (nextRef (β + δ * ω ^ (1 + j.val)) α) := by
          intro j
          have hKj := ih j.val j.2 (j.2.trans hi) hδ_pos hK
          refine ⟨_, (hKj.2 hqp hG).2 hpp' hα_ge hα_lt hP, ?_⟩
          rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, y, hy, rfl⟩, rfl⟩, rfl⟩
          exact ⟨nodeB c (weaken y) u v,
            ⟨v, hv, nodeB c (weaken y) u,
              ⟨u, hu, nodeB c (weaken y), ⟨c, hc, y, j.2.le.trans hy, rfl⟩, rfl⟩, rfl⟩,
            fun _ _ _ _ _ _ _ => le_rfl⟩
        have hjoin : MultiStrongKF 2 0 (by omega) p'
            (⨆ j : Set.Iio lam, nextRef (β + δ * ω ^ (1 + j.val)) α) Q := by
          refine (MTest 2 0 (by omega)).join ⟨p', le_rfl, _, hsub ⟨0, hlim.pos⟩⟩ ?_
          intro a _ pa _ z hz _
          obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp hz
          exact ⟨p', pa, _, hj, hsub j⟩
        have hnorm : Order.IsNormal (fun x : O => β + δ * ω ^ (1 + x)) :=
          (isNormal_add_right β).comp
            ((isNormal_mul_right hδ_pos).comp
              ((isNormal_opow one_lt_omega0).comp (isNormal_add_right 1)))
        have hle : nextRef (β + δ * ω ^ (1 + lam)) α ≤
            ⨆ j : Set.Iio lam, nextRef (β + δ * ω ^ (1 + j.val)) α := by
          refine nextRef_limit_le_iSup_any hα_lt
            (fun j₁ j₂ h12 => hnorm.monotone h12) ?_
          intro u hu
          rw [hnorm.apply_of_isSuccLimit hlim] at hu
          exact Ordinal.lt_iSup_iff.mp hu
        exact multiStrongKF_weaken hjoin le_rfl hle

/-- Corollary: any unrestricted `GoodU' q β G` (including at `β ≥ ΩN 1` or `β ≥ ΩN 2`) is
lifted by `nodeB (muK 1) (weaken ·)` to `GoodU' q (β + ω ^ (1 + i))` for every `i < ΩN 1`. -/
theorem goodU'_aboveB_muK_one_lift {q β i : O} {G : Fam (U (sig 1))}
    (hi : i < ΩN 1) (hG : GoodU' q β G) :
    GoodU' q (β + ω ^ (1 + i))
      (pair (fun u c => c u) G
        (pair (fun c t => nodeB c (weaken t)) (one (muK 1)) (aboveK 0 i))) := by
  have hB := goodC'_aboveB i hi zero_lt_one goodC'_muK_one
  have h := hB.2 (zero_le (a := q)) hG
  rwa [one_mul] at h

end UnrestrictedGoodUC

/-! ### Section 5: `R1Calculator` `< ε₀` Verification and Axiom Audit -/

section R1CalcCheck

open R1Calculator

private def rOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def rTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def rThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩

/-- `< ε₀` kernel check on `R1Calculator`: `endpoint (ω ^ 2) = ω ^ 2 + 2` (`by decide`). -/
theorem r1calc_omega_sq_endpoint :
    endpoint (.oadd rTwo.val 1 .zero) = .oadd rTwo.val 1 rTwo.val := by
  decide

/-- `< ε₀` kernel check on `R1Calculator`: `ω ^ 2 ≤₁ ω ^ 2 + 2` (`by decide`). -/
theorem r1calc_omega_sq_interval_true :
    intervalCheck ⟨.oadd rTwo.val 1 .zero, by decide⟩
      ⟨.oadd rTwo.val 1 rTwo.val, by decide⟩ = true := by
  decide

/-- `< ε₀` kernel check on `R1Calculator`: `¬ (ω ^ 2 ≤₁ ω ^ 2 + 3)` (`by decide`). -/
theorem r1calc_omega_sq_interval_false :
    intervalCheck ⟨.oadd rTwo.val 1 .zero, by decide⟩
      ⟨.oadd rTwo.val 1 rThree.val, by decide⟩ = false := by
  decide

end R1CalcCheck

#print axioms nextRef_spec_any
#print axioms nextRef_eq_psiN_any
#print axioms nextRef_succ_le_nfp_any
#print axioms E_iSup_of_E_monotone
#print axioms finiteSupport_gen_linearOrder
#print axioms nextRef_limit_le_iSup_any
#print axioms genHull_two_one_lt_omegaN_two
#print axioms psi1Lfp_lt_omegaN_two
#print axioms psiN_two_one_omegaN_two_eq
#print axioms psiN_two_one_psi1Lfp_eq
#print axioms psiN_two_one_const_on_lfp_omegaN_two
#print axioms lt_psiN_two_one_of_lt_lfp
#print axioms psiN_two_one_omegaN_two_lt_succ
#print axioms psiN_two_one_succ_le_capN
#print axioms psiN_floorJoin_le_floorJoin_psiN
#print axioms psiN_floorJoin_le_lfp
#print axioms psiN_floorJoin_lt_psiN_succ
#print axioms psiN_floorJoin_lt_psiN_capN
#print axioms goodU'_pendingK_zero
#print axioms goodC'_muK_one
#print axioms goodC'_nodeB_zero
#print axioms goodC'_aboveB
#print axioms goodU'_aboveB_muK_one_lift
#print axioms r1calc_omega_sq_endpoint
#print axioms r1calc_omega_sq_interval_true
#print axioms r1calc_omega_sq_interval_false

end LogicUnity.CrossRepo.ConeDownUnrestrictedRefFloorJoin
