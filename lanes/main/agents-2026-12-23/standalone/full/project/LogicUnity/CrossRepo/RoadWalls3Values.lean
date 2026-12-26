-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadWalls3Values; 174 of 357 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import Mathlib.SetTheory.Ordinal.CantorNormalForm
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofBase
import LogicUnity.CrossRepo.RoadWalls3CoverExact
import LogicUnity.CrossRepo.Walls3LocalizedIsoReflection
import Proofs.N61.CoreExtraction

/-! # RoadWalls3Values

24 of the 42 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadWalls3Values:
`O`, `exact_three`, `Exact.value_tight`, `thetaB_eq`, `hardWall_iff_three`, `core_isLeast_three`,
`core_three`, `earlier_three`, `sum_law`.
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

/-- Every value is the last point of a finite set that no covering makes smaller at any point. -/
theorem value_tight (hR : presents (· ≤ n) false R) (hn : 1 ≤ n) {H : O} (h : H ∈ canonicalRange n) :
    ∃ U : Finset O, H ∈ U ∧ (∀ x ∈ U, x ≤ H) ∧ Minimal R n U id := by
  obtain ⟨V, HV, top, min⟩ := (mem_canonicalRange_iff_witnessed hR hn).1 h
  obtain ⟨f, m, le⟩ := exists_minimal_below (isCoveringN_id (rows := R) (n := n) V)
  have fH : f H = H := le_antisymm (le H HV) (min f m.1)
  refine ⟨V.image f, Finset.mem_image.2 ⟨H, HV, fH⟩, fun y hy => ?_, isCoveringN_id _, fun g hg gle y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact (le x hx).trans (top x hx)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact m.2 (g ∘ f) (covering_comp m.1 hg) (fun i hi => gle _ (Finset.mem_image_of_mem f hi)) x hx

/-- The core of the catalogue (points of finite sets of which no *isomorphic* copy is pointwise smaller) is the set of the points of
finite sets of which no *covering* is pointwise smaller: the relations that fail play no part. -/
theorem mem_sourceCore_iff (E : Exact R n) (hR : presents (· ≤ n) false R) {a : O} :
    a ∈ sourceCore n false R ↔ ∃ U : Finset O, a ∈ U ∧ Minimal R n U id := by
  constructor
  · rintro ⟨m, d, f, ⟨⟨mono, -, hd⟩, least⟩, i, rfl⟩
    have mem : ∀ i, f i ∈ Finset.univ.image f := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
    refine ⟨Finset.univ.image f, mem i, isCoveringN_id _, fun g hg gle x hx => ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨e, me, le⟩ := exists_minimal_below hg
    have he := E _ e me
    have r : RealizesSigned R n false d (e ∘ f) := by
      refine ⟨fun i j ij => he.1 (mem i) (mem j) (mono ij), fun h => by simp at h, ?_⟩
      rw [← hd, signedDiagram_exact]
      refine ⟨fun k i j => ?_, fun h => by simp at h⟩
      rcases Nat.eq_zero_or_pos k.val with k0 | k0
      · have : ∀ u v : O, R k.val u v ↔ R 0 u v := fun u v => by rw [k0]
        rw [this, this, hR.1, hR.1]; exact he.1.le_iff_le (mem i) (mem j)
      · exact he.2 _ (mem i) _ (mem j) k k0 (Nat.lt_succ_iff.1 k.isLt)
    have := congrFun (least (e ∘ f) r fun i => (le _ (mem i)).trans (gle _ (mem i))) j
    exact this.symm.trans_le (le _ (mem j))
  · rintro ⟨U, ha, m⟩
    let f : Fin U.card → O := U.orderEmbOfFin rfl
    have fi : StrictMono f := (U.orderEmbOfFin rfl).strictMono
    have rng : ∀ x ∈ U, ∃ i, f i = x := fun x hx => by
      have : x ∈ Set.range (U.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
      exact this
    refine ⟨_, signedDiagram R n false f, f, ⟨⟨fi, fun h => by simp at h, rfl⟩, fun g hg gle => ?_⟩, rng a ha⟩
    have ext : ∀ i, Function.extend f g id (f i) = g i := fun i => fi.injective.extend_apply _ _ i
    have cov : IsCoveringN R n U (Function.extend f g id) := by
      refine ⟨fun x hx y hy xy => ?_, fun x hx y hy k k1 kn r => ?_⟩ <;>
      obtain ⟨i, rfl⟩ := rng x hx <;> obtain ⟨j, rfl⟩ := rng y hy <;> rw [ext, ext]
      · exact hg.1 (fi.lt_iff_lt.1 xy)
      · exact ((signedDiagram_exact.1 hg.2.2).1 ⟨k, Nat.lt_succ_of_le kn⟩ i j).2 r
    funext i
    refine le_antisymm (gle i) ?_
    have := m.2 _ cov (fun x hx => by obtain ⟨j, rfl⟩ := rng x hx; rw [ext]; exact gle j) (f i) (U.orderEmbOfFin_mem rfl i)
    rwa [ext] at this

/-- The core bound is the supremum of the core. -/
theorem core_isLUB (E : Exact R n) (hR : presents (· ≤ n) false R) (hn : 1 ≤ n) :
    (∀ a ∈ sourceCore n false R, a < coreBoundN n) ∧ ∀ b < coreBoundN n, ∃ a ∈ sourceCore n false R, b < a := by
  constructor
  · intro a ha
    obtain ⟨U, aU, m⟩ := (E.mem_sourceCore_iff hR).1 ha
    obtain ⟨f, mf, -, le, low⟩ := E.exists_copy hR hn m.1
    exact (m.2 f mf.1 le a aU).trans_lt (low a aU)
  · intro b hb
    obtain ⟨⟨c, hc⟩, h⟩ := Ordinal.lt_iSup_iff.1 (show b < ⨆ c : {c : ℕ // pattern n c}, canonicalValue n c.1 from hb)
    obtain ⟨U, HU, -, m⟩ := value_tight hR hn ⟨c, hc, rfl⟩
    exact ⟨_, (E.mem_sourceCore_iff hR).2 ⟨U, HU, m⟩, h⟩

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

end Index

section Three

variable {R : Rows} (hR : presents (· ≤ 3) false R)

include hR

/-- **In pure R₃ the hard walls are exactly the values of the patterns.** -/
theorem hardWall_iff_three {H : O} : HardWall R H ↔ H ∈ canonicalRange 3 := (exact_three hR).hardWall_iff hR (by decide)

/-- **The core bound of order three is the least ordinal that is `≤₁` every ordinal above it.** -/
theorem core_isLeast_three : IsLeast {κ : O | ∀ y, κ ≤ y → R 1 κ y} (coreBoundN 3) := (exact_three hR).core_isLeast hR (by decide)

/-- The core of order three of the catalogue, by coverings, and its supremum. -/
theorem core_three : (∀ a, a ∈ sourceCore 3 false R ↔ ∃ U : Finset O, a ∈ U ∧ Minimal R 3 U id) ∧
    (∀ a ∈ sourceCore 3 false R, a < coreBoundN 3) ∧ ∀ b < coreBoundN 3, ∃ a ∈ sourceCore 3 false R, b < a :=
  ⟨fun _ => (exact_three hR).mem_sourceCore_iff hR, (exact_three hR).core_isLUB hR (by decide)⟩

end Three

theorem wallBound_three : WallBoundEqCanonical 3 := RoadWalls3CoverExact.walls3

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

/-- The value number `γ + ω^β` from the value number `β`. -/
theorem sum_law {c b : O} (h : c + ω ^ b < canonicalAnswer 3) : w (c + ω ^ b) = k (c + ω ^ b) + w b :=
  lhB_add_opow_of_wallEqCanonical (by decide) wallBound_three h

end Laws

end LogicUnity.CrossRepo.RoadWalls3Values
