import LogicUnity.CrossRepo.RealizeObserverMap

/-!
# Naturality under compiler actions

The same word acts on actual points, expressions, and idempotent
witnesses. At every point the new precision projects to exactly the
old one. At a marked cut the transported idempotent is the edge at the
image of that cut.
-/

namespace LogicUnity.CrossRepo.RealizeObservers

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

open Proofs.III25 RealizeLaverLimit

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} (j : E.A) (L : Laver E C)
  {a b : Code} {i k n m : ℕ}

local notation "s" => seed (M:=U)
local notation "κ" => kappa E j
open MixedIter (uniform prefixIso prefix_shift)

variable (H : Leveled)
local notation "W" => eval C j
open RealizeRestriction (old seen)


local notation "im" => RealizeQiLeast.image H

theorem adjunction (c : Code) (n m : ℕ) :
    m ≤ im c n ↔ width (codePoint c) m ≤ n := by
  rw [RealizeQiLeast.image,←zero_iff H,←read_point,codePoint,app_top_iff,
    read_point,zero_iff H,index_numeral]

theorem exact_image (c : Code) (n : ℕ) : width (codePoint c) (im c n) = n := by
  have b := (adjunction H c n (im c n)).mp le_rfl
  refine le_antisymm b (le_of_not_gt fun h => ?_)
  exact (RealizeQiLeast.image_mono H c h).not_ge ((adjunction H c _ _).mpr le_rfl)

include H in
theorem regular (c : Code) : Regular (codePoint c) := by
  intro k
  exact ⟨im c (k+1),by rw [exact_image];exact Nat.lt_succ_self _⟩

theorem edge_image (c : Code) (n : ℕ) :
    app (codePoint c) (edge n) = edge (im c n) := by
  have e : At (app (codePoint c) (edge n)) (im c n) :=
    fun m => ((edge_at n).app_top _ m).trans (adjunction H c n m).symm
  exact finite_unique e (edge_at _) (idem_app _ _ (idem_edge _)) (idem_edge _)

theorem quotient_image (c a b : Code) (n : ℕ) :
    residue (im c n) (.app c a) = residue (im c n) (.app c b) ↔
      residue n a = residue n b := by
  simp only [←read_point,codePoint,app_eq_iff,exact_image]

include H in
theorem kernel_image (p : Point) (c a b : Code) :
    Kernel (app (codePoint c) p) (.app c a) (.app c b) ↔ Kernel p a b := by
  rw [Kernel,Kernel,codePoint,codePoint,←ld,←ld,(regular H c).app_inj.eq_iff]

include L H

theorem act_mark (c : Code) (n : ℕ) :
    D.onMap E (W c) (mark D j n) = mark D j (im c n) := by
  rw [mark,mark,Representation.onMap,D.along,RealizeQiUniversality.action H j L]
  rfl

theorem measured_image (c : Code) (y : Y) :
    width (codePoint c) (gauge D j (D.onMap E (W c) y)) = gauge D j y := by
  have e (n : ℕ) : width (codePoint c) (gauge D j (D.onMap E (W c) y)) ≤ n ↔
      gauge D j y ≤ n := by
    rw [←adjunction H,gauge_le,gauge_le,←act_mark D j L H,(D.movers E _).mono.lt_iff_lt]
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

theorem points_image (V : Set Y) (c a b : Code) :
    Tests D (D.onMap E (W c) '' V) C j (.app c a) (.app c b) ↔ Tests D V C j a b := by
  rw [tests_iff D j _ _ _ L,tests_iff D j _ _ _ L,Set.forall_mem_image]
  simp only [←read_point,codePoint,app_eq_iff,measured_image D j L H]

theorem experiment_image (P : Ultrafilter Stack) (c a b : Code) :
    Experiments D C j (liftList c P) (.app c a) (.app c b) ↔ Experiments D C j P a b := by
  rw [observation D j L,observation D j L,lift_profile,kernel_image H]

theorem prefix_image (c a b : Code) (n : ℕ) :
    Tests D (Set.Iio (D.onMap E (W c) (mark D j n))) C j (.app c a) (.app c b) ↔
      Tests D (Set.Iio (mark D j n)) C j a b := by
  rw [act_mark D j L H,classification D j L,classification D j L,
    cut_prefix,cut_prefix,kernel_edge,kernel_edge,quotient_image]

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.adjunction
#print axioms LogicUnity.CrossRepo.RealizeObservers.exact_image
#print axioms LogicUnity.CrossRepo.RealizeObservers.regular
#print axioms LogicUnity.CrossRepo.RealizeObservers.edge_image
#print axioms LogicUnity.CrossRepo.RealizeObservers.quotient_image
#print axioms LogicUnity.CrossRepo.RealizeObservers.kernel_image
#print axioms LogicUnity.CrossRepo.RealizeObservers.act_mark
#print axioms LogicUnity.CrossRepo.RealizeObservers.measured_image
#print axioms LogicUnity.CrossRepo.RealizeObservers.points_image
#print axioms LogicUnity.CrossRepo.RealizeObservers.experiment_image
#print axioms LogicUnity.CrossRepo.RealizeObservers.prefix_image
