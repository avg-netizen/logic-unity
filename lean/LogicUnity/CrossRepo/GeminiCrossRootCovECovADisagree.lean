import LogicUnity.CrossRepo.RoadCrossRootWqoEComp

/-!
# CROSS-ROOT: `covE` and `covA` disagree on `OrdA`

Row 18 (`lanes/main/agents-2026-12-23/cove-computable/NOTE.md` §Missing #1, §2) asks
whether `RoadCrossRoot.WqoE.covE` and `GeminiCrossRootRowOrderMonotone.covA` agree on
all pairs of tapes in `OrdA`.

This file settles that question in the negative with an explicit counterexample pair
`(P1, P3)` in `OrdA` (7 rows and 9 rows):

* `P0 := stem ++ U1` (6 rows) is a unary predecessor (`Compose.childOf P0 = some Q0`) of a
  `BlkA` block `Q0` over `stem`, parsed by `parseA` at budget 2.
* `P1 := omStep P0`, `P2 := omStep P1`, `P3 := omStep P2` apply `omegaPointer` 1, 2, 3 times.
  Because `parseA` peels off `omegaPointer` one step per budget unit, `parseA` first parses
  `P1` at budget 3 (`times u0`) and `P3` at budget 5 (`times³ u0`). Hence `covA P1 P3 = true`.
* Meanwhile `prsE` reads `P3` at budget 5 as a non-leaf `.app` term (via `overE` / `rdCut`
  splitting `P3.drop 3` into `U1` and the 3-step `omegaPointer` suffix, which is a shifted
  `BlkA` block), beating `prsE_of` (which would only produce `.leaf (treeA P3)` at budget 6).
  Since `treeE P1 = .leaf (treeA P1)` cannot embed into that `.app` term, `covE P1 P3 = false`.

Main theorems:
* `covA_p1_p3`, `covE_p1_p3`
* `covE_ne_covA_on_ordA`
* `not_covE_eq_covA_on_ordA`
* `not_covA_imp_covE_on_ordA`
* `treeE_p3_not_leaf`
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.GeminiCrossRootCovECovADisagree

open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.BOPath.Above.Product (stem)
open LogicUnity.CrossRepo.RawBLPWellFormed (Valid valid_iff_syntax)
open LogicUnity.CrossRepo.RawIsolatedProduct (omegaPointer)
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open OutsideFour (OrdE)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide (OrdA blkA_iff)
open LogicUnity.CrossRepo.RoadCrossRoot.WqoE
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone
  (ATree parseA treeA covA treeA_good ATree.le_refl)

/-! ## Explicit counterexample tapes in `OrdA` -/

/-- The 3-row tail over `stem` whose unary child is a 3-row `BlkA` block. -/
def U1 : Pat :=
  [([0, 1, 2, 3, 4, 5], 3), ([0, 1, 2, 3, 5, 6], 3), ([4, 5, 6, 7], 1)]

/-- Base 6-row tape in `OrdA`. -/
def P0 : Pat := stem ++ U1

/-- The unary child of `P0`: a `BlkA` block over `stem`. -/
def Q0 : Pat :=
  stem ++ [([0, 1, 2, 3, 4, 5], 3), ([0, 1, 2, 3, 5, 6], 3), ([0, 1, 2, 3, 6, 7], 3)]

/-- One `omegaPointer` step on a tape extending `base`. -/
def omStep (P : Pat) : Pat := omegaPointer (P.drop 2)

/-- 7-row tape: `omegaPointer` applied once to `P0`. -/
def P1 : Pat := omStep P0

/-- 8-row tape: `omegaPointer` applied twice to `P0`. -/
def P2 : Pat := omStep P1

/-- 9-row tape: `omegaPointer` applied three times to `P0`. -/
def P3 : Pat := omStep P2

theorem p1_length : P1.length = 7 := rfl
theorem p2_length : P2.length = 8 := rfl
theorem p3_length : P3.length = 9 := rfl

theorem q0_ordA : OrdA Q0 :=
  .extra (valid_iff_syntax.mpr (by decide))
    (.inr ⟨[([0, 1, 2, 3, 4, 5], 3), ([0, 1, 2, 3, 5, 6], 3), ([0, 1, 2, 3, 6, 7], 3)],
      rfl, blkA_iff.mp (by decide)⟩)

private theorem childOf_p0 : Compose.childOf P0 = some Q0 := by
  decide

theorem p0_ordA : OrdA P0 :=
  .back q0_ordA (valid_iff_syntax.mpr (by decide)) (Compose.childOf_iff.mp childOf_p0)

private theorem omStep_ordA {P : Pat} (hP : OrdA P)
    (hbase : base ++ P.drop 2 = P)
    (hV : Valid P)
    (hS : stableOK P = true)
    (hI : isolatedOK (P.drop 2) = true)
    (hL : 0 < (P.drop 2).length) : OrdA (omStep P) := by
  have hP' : OrdA (base ++ P.drop 2) := hbase.symm ▸ hP
  have hS' : LogicUnity.Lanes.AstraA2.Stable (base ++ P.drop 2) :=
    hbase.symm ▸ (stableOK_iff hV).mp hS
  have hI' : LogicUnity.CrossRepo.RawFrozenSuffixCopy.Isolated (P.drop 2) :=
    isolatedOK_iff.mp hI
  exact .times hP' hS' hI' hL

theorem p1_ordA : OrdA P1 :=
  omStep_ordA p0_ordA rfl (valid_iff_syntax.mpr (by decide))
    (by decide) (by decide) (by decide)

theorem p2_ordA : OrdA P2 :=
  omStep_ordA p1_ordA rfl (valid_iff_syntax.mpr (by decide))
    (by decide) (by decide) (by decide)

theorem p3_ordA : OrdA P3 :=
  omStep_ordA p2_ordA rfl (valid_iff_syntax.mpr (by decide))
    (by decide) (by decide) (by decide)

/-! ## `covA` value on `(P1, P3)` -/

private theorem atree_le_times_right {a b : ATree} (h : ATree.le a b = true) :
    ATree.le a (.times b) = true := by
  simp [ATree.le, h]

private theorem parG_p0_some : (CE.parG 2 P0).isSome = true := by decide

private theorem parG_p1_eq :
    CE.parG 3 P1 = (CE.parG 2 P0).map (fun u => G.nd 4 u CE.z) := rfl

private theorem parG_p3_eq :
    CE.parG 5 P3 =
      (CE.parG 2 P0).map (fun u => G.nd 4 (G.nd 4 (G.nd 4 u CE.z) CE.z) CE.z) := rfl

private theorem parG_p1_low : ∀ i, i < 3 → CE.parG i P1 = none := by
  intro i hi; interval_cases i <;> decide

private theorem parG_p3_low : ∀ i, i < 5 → CE.parG i P3 = none := by
  intro i hi; interval_cases i <;> decide

private theorem parseA_p0_exists : ∃ a0, parseA 2 P0 = some a0 := by
  obtain ⟨u0, hu0⟩ := Option.isSome_iff_exists.mp parG_p0_some
  rw [← CE.parG_eq] at hu0
  obtain ⟨a0, ha0, _⟩ := Option.map_eq_some_iff.mp hu0
  exact ⟨a0, ha0⟩

private theorem covA_of_run_parG {P Q : Pat} (p : OrdA P) (q : OrdA Q)
    {k1 k2 : ℕ} {a b : ATree}
    (h1 : CE.parG k1 P = some (CE.encA a))
    (m1 : ∀ i, i < k1 → CE.parG i P = none)
    (h2 : CE.parG k2 Q = some (CE.encA b))
    (m2 : ∀ i, i < k2 → CE.parG i Q = none)
    (hle : ATree.le a b = true) :
    covA P Q p q = true := by
  have r1 := run_first h1 m1
  have r2 := run_first h2 m2
  have hpr : prA (P, Q) = Part.some (ATree.le a b) := by
    unfold prA Comp.two
    simp only [r1, r2, Part.bind_some, Part.map_some, CE.cp_A _ _ _ le_rfl]
  have hcov := covA_partrec.2.1 P Q p q
  rw [hpr, hle] at hcov
  exact (Part.some_inj.mp hcov).symm

private theorem a0_good {a0 : ATree} (ha0 : parseA 2 P0 = some a0) : a0.Good := by
  have hlow : ∀ i, i < 2 → parseA i P0 = none := by
    intro i hi
    have hnone : CE.parG i P0 = none := by interval_cases i <;> decide
    rw [← CE.parG_eq] at hnone
    exact Option.map_eq_none_iff.mp hnone
  have hparL : parL 3 P0 = some a0 := low_eq ha0 hlow (by omega)
  have heq : a0 = treeA P0 p0_ordA := parL_only p0_ordA hparL
  rw [heq]
  exact treeA_good p0_ordA

theorem covA_p1_p3 : covA P1 P3 p1_ordA p3_ordA = true := by
  obtain ⟨a0, ha0⟩ := parseA_p0_exists
  have hg0 : CE.parG 2 P0 = some (CE.encA a0) := by
    rw [← CE.parG_eq, ha0]; rfl
  have hg1 : CE.parG 3 P1 = some (CE.encA (.times a0)) := by
    rw [parG_p1_eq, hg0]; rfl
  have hg3 : CE.parG 5 P3 = some (CE.encA (.times (.times (.times a0)))) := by
    rw [parG_p3_eq, hg0]; rfl
  have hgood0 : a0.Good := a0_good ha0
  have hgood1 : (ATree.times a0).Good := hgood0
  have hle : ATree.le (.times a0) (.times (.times (.times a0))) = true :=
    atree_le_times_right (atree_le_times_right (ATree.le_refl hgood1))
  exact covA_of_run_parG p1_ordA p3_ordA hg1 parG_p1_low hg3 parG_p3_low hle

/-! ## `covE` value on `(P1, P3)` -/

private def checkE (k1 k2 : ℕ) (P Q : Pat) : Option Bool :=
  (CE.prsG k1 P).bind fun s => (CE.prsG k2 Q).map fun t => cp (tsz t) 1 s t

private theorem prsG_p1_low : ∀ i, i < 4 → CE.prsG i P1 = none := by
  intro i hi; interval_cases i <;> decide

private theorem prsG_p3_low : ∀ i, i < 5 → CE.prsG i P3 = none := by
  intro i hi; interval_cases i <;> decide

private theorem checkE_p1_p3 : checkE 4 5 P1 P3 = some false := rfl

private theorem covE_of_checkE {P Q : Pat} (p : OrdE P) (q : OrdE Q)
    {k1 k2 : ℕ} {b : Bool}
    (hchk : checkE k1 k2 P Q = some b)
    (m1 : ∀ i, i < k1 → CE.prsG i P = none)
    (m2 : ∀ i, i < k2 → CE.prsG i Q = none) :
    covE P Q p q = b := by
  obtain ⟨s, hs, hchk⟩ := Option.bind_eq_some_iff.mp hchk
  obtain ⟨t, ht, hcp⟩ := Option.map_eq_some_iff.mp hchk
  have r1 := run_first hs m1
  have r2 := run_first ht m2
  have hpr : prE (P, Q) = Part.some b := by
    unfold prE Comp.two
    simp only [r1, r2, Part.bind_some, Part.map_some, hcp]
  have hcov := covE_partrec.2.1 P Q p q
  rw [hpr] at hcov
  exact (Part.some_inj.mp hcov).symm

theorem covE_p1_p3 : covE P1 P3 (ordA_ordE p1_ordA) (ordA_ordE p3_ordA) = false :=
  covE_of_checkE (ordA_ordE p1_ordA) (ordA_ordE p3_ordA) checkE_p1_p3 prsG_p1_low prsG_p3_low

/-! ## Why `prsE` diverges on `P3`: `treeE P3` is not a leaf -/

private def isLeafCode : Option G → Bool
  | some (.nd 10 _ _) => true
  | _ => false

private theorem prsG_p3_not_leaf : isLeafCode (CE.prsG 5 P3) = false := rfl

theorem treeE_p3_not_leaf : ∀ a, treeE P3 (ordA_ordE p3_ordA) ≠ .leaf a := by
  intro a ha
  have h5_some : (CE.prsG 5 P3).isSome = true := by
    obtain ⟨_, _, hchk⟩ := Option.bind_eq_some_iff.mp checkE_p1_p3
    obtain ⟨t, ht, _⟩ := Option.map_eq_some_iff.mp hchk
    rw [ht]; rfl
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp h5_some
  rw [← CE.prsG_eq] at hg
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hg
  have hlow : ∀ i, i < 5 → prsE i P3 = none := fun i hi => by
    have hnone := prsG_p3_low i hi
    rw [← CE.prsG_eq] at hnone
    exact Option.map_eq_none_iff.mp hnone
  have hprsL : prsL 6 P3 = some t := low_eq ht hlow (by omega)
  have ht_eq : t = treeE P3 (ordA_ordE p3_ordA) := prsL_only (ordA_ordE p3_ordA) hprsL
  rw [ht_eq, ha] at ht
  have hcode : CE.prsG 5 P3 = some (CE.encT (.leaf a)) := by
    rw [← CE.prsG_eq, ht]; rfl
  have hleaf : isLeafCode (CE.prsG 5 P3) = true := by
    rw [hcode]; rfl
  rw [prsG_p3_not_leaf] at hleaf
  cases hleaf

/-! ## Main negative theorems for Row 18 -/

/-- Explicit witness in `OrdA` where `covA` returns `true` and `covE` returns `false`. -/
theorem covE_ne_covA_on_ordA :
    ∃ (P Q : Pat) (p : OrdA P) (q : OrdA Q),
      covA P Q p q = true ∧ covE P Q (ordA_ordE p) (ordA_ordE q) = false :=
  ⟨P1, P3, p1_ordA, p3_ordA, covA_p1_p3, covE_p1_p3⟩

/-- `covE` and `covA` do not agree on all pairs of tapes in `OrdA`. -/
theorem not_covE_eq_covA_on_ordA :
    ¬ ∀ (P Q : Pat) (p : OrdA P) (q : OrdA Q),
        covE P Q (ordA_ordE p) (ordA_ordE q) = covA P Q p q := by
  intro h
  have h13 := h P1 P3 p1_ordA p3_ordA
  rw [covE_p1_p3, covA_p1_p3] at h13
  cases h13

/-- Even the one-way implication `covA → covE` fails on `OrdA`. -/
theorem not_covA_imp_covE_on_ordA :
    ¬ ∀ (P Q : Pat) (p : OrdA P) (q : OrdA Q),
        covA P Q p q = true → covE P Q (ordA_ordE p) (ordA_ordE q) = true := by
  intro h
  have h13 := h P1 P3 p1_ordA p3_ordA covA_p1_p3
  rw [covE_p1_p3] at h13
  cases h13

#print axioms covA_p1_p3
#print axioms covE_p1_p3
#print axioms treeE_p3_not_leaf
#print axioms covE_ne_covA_on_ordA
#print axioms not_covE_eq_covA_on_ordA
#print axioms not_covA_imp_covE_on_ordA

end LogicUnity.CrossRepo.GeminiCrossRootCovECovADisagree
