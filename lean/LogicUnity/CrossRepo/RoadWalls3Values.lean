import LogicUnity.CrossRepo.RoadWalls3CoverExact
import LogicUnity.CrossRepo.RoadWalls3SecondLimit

/-!
# Consequences of `minimal_exact` and `walls3` for the pure order R₃

`Exact R n`: a minimal covering of a finite set of ordinals is an isomorphism (`exact_three` for `n = 3`). From this alone, for any `n`:
* `Exact.hardWall_iff`: the hard walls are exactly the values; no bound by the core is needed;
* `Exact.core_isLeast`: the core bound is the least ordinal that is `≤₁` every ordinal above it;
* `Exact.exists_copy`: below every covering of a finite set there is an isomorphic one, inside the core;
* `Exact.rowOne_iff`: at a limit `δ` of values, `δ ≤₁ b` iff all finite sets reflect below `δ` by coverings, for every `b`;
* `Exact.lhB_eq`, `Exact.thetaB_eq`: the wall number `i` below the core is the value number `i`.
For `n = 3` the laws for the walls hold without the condition that all earlier walls are values (section `Laws`).
-/
namespace LogicUnity.CrossRepo.RoadWalls3Values
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion RnGeneralCarlsonRecurrence DotWallsPositiveCode
open Walls3GlobalBoundBarrier Walls3IsominimalCore Walls3IsoCoreDownwardCofinal Walls3CoverRepair Walls3OpusCoveringReflection
open Walls3LocalizedIsoReflection
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open scoped Ordinal

abbrev O := Ordinal.{0}
variable {R : Rows} {n : ℕ}

/-- Minimal coverings of finite sets of ordinals add no relation. -/
def Exact (R : Rows) (n : ℕ) : Prop := ∀ (U : Finset O) (f : O → O), Minimal R n U f → IsIsoOnN R n U f

theorem exact_three (hR : presents (· ≤ 3) false R) : Exact R 3 := fun _ _ m => RoadWalls3CoverExact.minimal_exact hR m

namespace Exact

theorem hardWall_posMin (E : Exact R n) (hR : presents (· ≤ n) false R) (hn : 1 ≤ n) {H : O} (h : HardWall R H) :
    H ∈ PosMinSet R n := by
  obtain ⟨m, T, ⟨w, w_mono, w_real, w_last⟩, least⟩ := hardWall_subset_signedMinSet hR hn h
  let S : Finset O := (Finset.univ : Finset (Fin (m + 1))).image w
  have mem : ∀ i, w i ∈ S := fun i => Finset.mem_image_of_mem w (Finset.mem_univ i)
  refine posMin_of_topMinimal (U := S) ⟨w_last ▸ mem _, fun x hx => ?_, fun g hg => ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact w_last ▸ w_mono.monotone (Fin.le_last i)
  obtain ⟨e, me, le⟩ := exists_minimal_below hg
  have he := E S e me
  let u : Fin (m + 1) → O := fun i => e (w i)
  have u_mono : StrictMono u := fun i j ij => he.1 (mem i) (mem j) (w_mono ij)
  have u_real : RealizesTbl R n m T u := by
    rw [← w_real]
    funext i j
    refine Prod.ext ?_ ?_
    · simp only [RnGeneralWallShiftKappa.tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (u_mono.le_iff_le.trans w_mono.le_iff_le.symm)
    · funext r
      simp only [RnGeneralWallShiftKappa.tblN, RnSignedWallLemma.ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (by
        simpa only [i.isLt, j.isLt, ↓reduceDIte] using he.2 (w i) (mem i) (w j) (mem j) (r.val + 1) (by omega) r.isLt)
  have := least u u_real
  rw [show u (Fin.last m) = e H from congrArg e w_last] at this
  exact this.trans (le H (w_last ▸ mem _))

/-- **The hard walls are exactly the values.** -/
theorem hardWall_iff (E : Exact R n) (hR : presents (· ≤ n) false R) (hn : 1 ≤ n) {H : O} :
    HardWall R H ↔ H ∈ canonicalRange n := by
  rw [← posMinSet_eq_canonicalRange hn hR]
  exact ⟨E.hardWall_posMin hR hn, posMin_hardWall hR hn⟩

theorem signedMin_eq (E : Exact R n) (hR : presents (· ≤ n) false R) (hn : 1 ≤ n) : SignedMinSet R n = canonicalRange n := by
  rw [signedMinSet_eq_hardWall hR hn]; ext H; exact E.hardWall_iff hR hn

theorem hardWall_lt_core (E : Exact R n) (hR : presents (· ≤ n) false R) (hn : 1 ≤ n) {H : O} (h : HardWall R H) :
    H < coreBoundN n := by
  obtain ⟨c, hc, rfl⟩ := (E.hardWall_iff hR hn).1 h
  exact canonicalValue_lt_coreBoundN hc

theorem core_reaches (E : Exact R n) (hR : presents (· ≤ n) false R) (hn : 1 ≤ n) {y : O} (hy : coreBoundN n ≤ y) :
    R 1 (coreBoundN n) y :=
  (wallSup_eq_coreBoundN_iff_rowOne_all hR hn).1 ((wallSup_eq_coreBoundN_iff hR hn).2 fun _ => E.hardWall_lt_core hR hn) y hy

/-- **The core bound is the least ordinal that is `≤₁` every ordinal above it.** -/
theorem core_isLeast (E : Exact R n) (hR : presents (· ≤ n) false R) (hn : 1 ≤ n) :
    IsLeast {κ : O | ∀ y, κ ≤ y → R 1 κ y} (coreBoundN n) := by
  refine ⟨fun y => E.core_reaches hR hn, fun κ hκ => ?_⟩
  by_contra! lt
  obtain ⟨⟨c, hc⟩, h⟩ := Ordinal.lt_iSup_iff.1 (show κ < ⨆ c : {c : ℕ // pattern n c}, canonicalValue n c.1 from lt)
  exact canonical_hardWall_N hn hR ⟨_, c, hc, rfl⟩ κ h.le _ (lt_add_one _) (hκ _ (h.le.trans le_self_add))

/-- **Below every covering of a finite set there is an isomorphic one that is minimal, and it lies inside the core.** -/
theorem exists_copy (E : Exact R n) (hR : presents (· ≤ n) false R) (hn : 1 ≤ n) {U : Finset O} {g : O → O} (hg : IsCoveringN R n U g) :
    ∃ f, Minimal R n U f ∧ IsIsoOnN R n U f ∧ (∀ x ∈ U, f x ≤ g x) ∧ ∀ x ∈ U, f x < coreBoundN n := by
  obtain ⟨f, m, le⟩ := exists_minimal_below hg
  refine ⟨f, m, E U f m, le, fun x hx => ?_⟩
  classical
  let V := U.image f
  let X := V.filter (· < coreBoundN n)
  let Y := V.filter (coreBoundN n ≤ ·)
  have XY : X ∪ Y = V := by
    ext v; simp only [X, Y, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim (·.1) (·.1), fun h => (lt_or_ge v (coreBoundN n)).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ y ∈ V, y < b := ⟨V.sup id + 1, fun y hy => Order.lt_add_one_iff.2 (Finset.le_sup (f := id) hy)⟩
  obtain ⟨h, hh, fix, low⟩ := (rows1_iff_isoReflects hR hn (le_max_left (coreBoundN n) b)).1 (E.core_reaches hR hn (le_max_left _ b)) X Y
    (fun x hx => (Finset.mem_filter.1 hx).2)
    (fun y hy => ⟨(Finset.mem_filter.1 hy).2, (hb y (Finset.mem_filter.1 hy).1).trans_le (le_max_right _ _)⟩)
  rw [XY] at hh
  by_contra! no
  have hle : ∀ v ∈ V, h v ≤ v := fun v hv => by
    rcases lt_or_ge v (coreBoundN n) with l | l
    · exact (fix v (Finset.mem_filter.2 ⟨hv, l⟩)).le
    · exact (low v (Finset.mem_filter.2 ⟨hv, l⟩)).le.trans l
  have hx' := Finset.mem_image_of_mem f hx
  have := m.2 (h ∘ f) (covering_comp m.1 hh.toCoveringN) (fun i hi => hle _ (Finset.mem_image_of_mem f hi)) x hx
  exact (low _ (Finset.mem_filter.2 ⟨hx', no⟩)).not_ge (no.trans this)

/-- At a limit `δ` of values, `δ ≤₁ b` is the reflection of finite sets below `δ` by coverings; `b` is any ordinal. -/
theorem rowOne_iff (E : Exact R n) (hR : presents (· ≤ n) false R) (hn : 1 ≤ n) {δ b : O} (h0 : 0 < δ) (hb : δ ≤ b)
    (cof : ∀ β < δ, ∃ W ∈ canonicalRange n, β < W ∧ W < δ) : R 1 δ b ↔ CoverReflects R n δ b := by
  rw [← posMinSet_eq_canonicalRange hn hR] at cof
  exact ⟨coverReflects_of_rowOne hR hn h0 cof, rowOne_of_coverReflects hR hn h0 hb (fun _ _ => E.hardWall_posMin hR hn) cof⟩

end Exact

private theorem iio_iso {a b : O} (e : Set.Iio a ≃o Set.Iio b) : ∀ x : Set.Iio a, (e x).1 = x.1 := by
  rintro ⟨x, hx⟩
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    refine le_antisymm ?_ ?_ <;> by_contra! lt
    · have hz := (e.symm ⟨x, lt.trans (e ⟨x, hx⟩).2⟩)
      have l : e.symm ⟨x, lt.trans (e ⟨x, hx⟩).2⟩ < ⟨x, hx⟩ := by rw [← e.lt_iff_lt, e.apply_symm_apply]; exact lt
      have := ih _ l (e.symm ⟨x, lt.trans (e ⟨x, hx⟩).2⟩).2
      rw [Subtype.coe_eta, e.apply_symm_apply] at this
      exact l.ne (Subtype.ext this.symm)
    · have := ih _ lt (lt.trans hx)
      have := e.injective (Subtype.ext this)
      exact lt.ne (congrArg Subtype.val this)

private theorem iio_eq {a b : O} (e : Set.Iio a ≃o Set.Iio b) : a = b := by
  refine le_antisymm ?_ ?_ <;> by_contra! lt
  · exact ((e ⟨b, lt⟩).2.ne) (iio_iso e ⟨b, lt⟩)
  · exact ((e.symm ⟨a, lt⟩).2.ne) (iio_iso e.symm ⟨a, lt⟩)

section Index
variable (E : Exact R n) (hR : presents (· ≤ n) false R) (hn : 1 ≤ n)
include E hR hn

theorem walls_eq : WallsBelow R (coreBoundN n) = canonicalRange n := by
  ext H; exact ⟨fun h => (E.hardWall_iff hR hn).1 h.2, fun h => ⟨E.hardWall_lt_core hR hn ((E.hardWall_iff hR hn).2 h), (E.hardWall_iff hR hn).2 h⟩⟩

private noncomputable def e : Set.Iio (thetaB R (coreBoundN n)) ≃o Set.Iio (canonicalAnswer n) :=
  ((wallsBelowIso R (coreBoundN n)).symm.trans (OrderIso.setCongr _ _ (walls_eq E hR hn))).trans (canonicalAnswer_iso n)

/-- The order type of the hard walls below the core is the order type of the values. -/
theorem thetaB_eq : thetaB R (coreBoundN n) = canonicalAnswer n := iio_eq (e E hR hn)

/-- The wall number `i` is the value number `i`. -/
theorem lhB_eq {i : O} (hi : i < thetaB R (coreBoundN n)) : lhB R (coreBoundN n) i = lhValN n i := by
  have h := iio_iso (e E hR hn) ⟨i, hi⟩
  have hi' : i < canonicalAnswer n := thetaB_eq E hR hn ▸ hi
  have : canonicalAnswer_iso n ⟨lhB R (coreBoundN n) i, walls_eq E hR hn ▸ lhB_mem hi⟩ = ⟨i, hi'⟩ := by
    refine Subtype.ext (Eq.trans ?_ h)
    simp only [e, OrderIso.trans_apply]
    congr 2
    refine Subtype.ext ?_
    simp only [lhB, hi, dite_true]; rfl
  have := congrArg (fun z => ((canonicalAnswer_iso n).symm z).1) this
  simp only [OrderIso.symm_apply_apply] at this
  rw [this]; simp only [lhValN, hi', dite_true]

end Index

/-! ### Order three, without hypotheses -/
section Three
variable {R : Rows} (hR : presents (· ≤ 3) false R)
include hR

/-- **In pure R₃ the hard walls are exactly the values of the patterns.** -/
theorem hardWall_iff_three {H : O} : HardWall R H ↔ H ∈ canonicalRange 3 := (exact_three hR).hardWall_iff hR (by decide)

/-- **The core bound of order three is the least ordinal that is `≤₁` every ordinal above it.** -/
theorem core_isLeast_three : IsLeast {κ : O | ∀ y, κ ≤ y → R 1 κ y} (coreBoundN 3) := (exact_three hR).core_isLeast hR (by decide)

/-- **Every finite set of ordinals has an isomorphic copy inside the core of order three**, below any given covering. -/
theorem exists_copy_three {U : Finset O} {g : O → O} (hg : IsCoveringN R 3 U g) :
    ∃ f, Minimal R 3 U f ∧ IsIsoOnN R 3 U f ∧ (∀ x ∈ U, f x ≤ g x) ∧ ∀ x ∈ U, f x < coreBoundN 3 :=
  (exact_three hR).exists_copy hR (by decide) hg

theorem rowOne_iff_three {δ b : O} (h0 : 0 < δ) (hb : δ ≤ b) (cof : ∀ β < δ, ∃ W ∈ canonicalRange 3, β < W ∧ W < δ) :
    R 1 δ b ↔ CoverReflects R 3 δ b := (exact_three hR).rowOne_iff hR (by decide) h0 hb cof

theorem isKappaIndex_core_three : RnKappaIndex.IsKappaIndex (R 1) (coreBoundN 3) (canonicalAnswer 3) :=
  isKappaIndex_coreBoundN (by decide) hR RoadWalls3CoverExact.walls3

/-- The enumeration of the least points `κ` of the components is continuous. -/
theorem kappa_limit_three {l : O} (h : Order.IsSuccLimit l) (hl : l < canonicalAnswer 3) :
    kappaValN 3 R l = ⨆ ξ : Set.Iio l, kappaValN 3 R ξ.1 := kappaValN_limit (by decide) hR RoadWalls3CoverExact.walls3 h hl

end Three

theorem coverRowOneN_three : CoverRowOneN 3 := walls3_iff_coverRowOne_three.1 RoadWalls3CoverExact.walls3

theorem wallSup_three : wallSup (canon (· ≤ 3) false) = coreBoundN 3 ∧
    SignedMinSet (canon (· ≤ 3) false) 3 = PosMinSet (canon (· ≤ 3) false) 3 := by
  have hR := presents_canon (· ≤ 3) false
  refine ⟨(wallSup_eq_coreBoundN_iff hR (by decide)).2 fun _ => (exact_three hR).hardWall_lt_core hR (by decide), ?_⟩
  rw [(exact_three hR).signedMin_eq hR (by decide), posMinSet_eq_canonicalRange (by decide) hR]

section Laws
open DotWalls3EpsilonRoof
local notation "S" => canon (· ≤ 3) false
local notation "C" => coreBoundN 3
local notation "w" => lhB S C
local notation "k" => kappaB S C
variable {i d : O}

private theorem ix (hi : i < canonicalAnswer 3) : i < thetaB S C := by
  have hR := presents_canon (· ≤ 3) false
  rwa [thetaB_eq (exact_three hR) hR (by decide)]

/-- The condition of the laws, for order three. -/
theorem earlier_three (hi : i < canonicalAnswer 3) : ∀ j < i, w j ∈ canonicalRange 3 := fun _ ji =>
  (hardWall_iff_three (presents_canon _ _)).1 (lhB_wall (ix (ji.trans hi)))

/-- The walls are the values, in the same enumeration: `w i` below is the value number `i`. -/
theorem w_eq (hi : i < canonicalAnswer 3) : w i = lhValN 3 i :=
  lhB_eq (exact_three (presents_canon _ _)) (presents_canon _ _) (by decide) (ix hi)

theorem epsilon_law (di : d < i) (hi : i < canonicalAnswer 3) (H : TransDepth d i) (N : ¬ TransDepth (d + 1) i) :
    w i = k i * ω + k i + w d := (transDepth_roof_exact (by decide) d di (ix hi) (earlier_three hi) H N).1

theorem finite_law (r : ℕ) (di : d < i) (hi : i < canonicalAnswer 3) (H : MarkDepth (FiniteMarker r) d i)
    (N : ¬ MarkDepth (FiniteMarker r) (d + 1) i) : w i = finitePeriod (k i) (r + 1) + w d :=
  (finite_stage_depth_exact (by decide) r d di (ix hi) (earlier_three hi) H N).1

theorem omega_law (di : d < i) (hi : i < canonicalAnswer 3) (H : MarkDepth CommonMarker d i)
    (N : ¬ MarkDepth CommonMarker (d + 1) i) : w i = limitCap (k i) + w d :=
  (common_depth_exact (by decide) d di (ix hi) (earlier_three hi) H N).1

theorem post_law (r : ℕ) (di : d < i) (hi : i < canonicalAnswer 3) (H : MarkDepth (PostMarker r) d i)
    (N : ¬ MarkDepth (PostMarker r) (d + 1) i) : w i = postPeriodCap (k i) (r + 1) + w d :=
  (post_stage_depth_exact (by decide) r d di (ix hi) (earlier_three hi) H N).1

end Laws
#print axioms Exact.hardWall_iff
#print axioms Exact.core_isLeast
#print axioms Exact.exists_copy
#print axioms lhB_eq
#print axioms core_isLeast_three
#print axioms wallSup_three
#print axioms epsilon_law
#print axioms post_law
end LogicUnity.CrossRepo.RoadWalls3Values
