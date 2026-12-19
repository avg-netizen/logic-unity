import LogicUnity.CrossRepo.RealizeObserverTest
import LogicUnity.CrossRepo.RealizeRestrictionVisible

/-!
# A single old element measures one finite quotient

Its test is the diagonal entry of the old partial graph. Its precision
is one beyond the largest critical index of a used seed, or zero for
a ground element.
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


def precision (i : ℕ) := index H (RealizeQiComparison.pure (uL i)) + 1

theorem precision_eq (i : ℕ) : precision H i = sig H (uL i) + 1 := by
  rw [precision,index_pure]

noncomputable def depth (x : IterUlt U) := (slots x).sup (precision H)

omit [WellFoundedLT Ω] in
theorem depth_seed (i : ℕ) : depth H (s i) = precision H i := by
  rw [depth,slots_seed,Finset.sup_singleton]

include E j in
theorem precision_mono : StrictMono (precision H) := by
  intro i k l
  rw [precision_eq,precision_eq]
  apply Nat.succ_lt_succ
  apply (strict E j).lt_iff_lt.mp
  change gamma E j (sig (RealizeHull.levels E j) (uL i)) <
    gamma E j (sig (RealizeHull.levels E j) (uL k))
  rw [RealizeHull.orbit_index,RealizeHull.orbit_index]
  exact kappa_strictMono E j l

theorem fixed_cut (a : E.A) (i : ℕ) : E.act a i = i ↔ i < E.crit a := by
  refine ⟨fun h => lt_of_not_ge fun b => ?_,E.crit_fix a i⟩
  exact (RealizeRestriction.rise (E.act_strictMono a) (E.crit_lt a) b).ne h.symm

theorem slot_fixed (a : E.A) (x : IterUlt U) :
    seen D j a x = D.observe E j x ↔ ∀ i ∈ slots x, κ i < E.crit a := by
  unfold seen Representation.onMap Representation.observe Representation.includeOld
  simp only [Function.comp_apply,D.commute,←shift_comp,D.incl.mono.injective.eq_iff]
  rw [slot_agree]
  exact forall₂_congr fun i _ => fixed_cut a _

include L H in
theorem measured (a : Code) (x : IterUlt U) :
    (x,x) ∈ old D C j a ↔ residue (depth H x) a = 2^(depth H x) := by
  change seen D j (W a) x = D.observe E j x ↔ _
  rw [slot_fixed,critical H j L,zero_iff H,depth,Finset.sup_le_iff]
  refine forall₂_congr fun i _ => ?_
  rw [←RealizeHull.orbit_index E j i,(strict E j).lt_iff_lt,precision_eq]
  rfl

include L H

theorem exact_delay (a : Code) (x : IterUlt U) (l : k < 2^(depth H x)) :
    (x,x) ∈ old D C j (after a k) ↔ k = delay (depth H x) a := by
  rw [measured D j L H,unique l]

theorem one_test (a b : Code) (x : IterUlt U) :
    (x,x) ∈ old D C j (after b (delay (depth H x) a)) ↔
      residue (depth H x) a = residue (depth H x) b := by
  rw [measured D j L H,detects]

theorem read_from_point (a b : Code) (x : IterUlt U) :
    (∀ k < 2^(depth H x), (x,x) ∈ old D C j (after a k) ↔ (x,x) ∈ old D C j (after b k)) ↔
      residue (depth H x) a = residue (depth H x) b := by
  refine ⟨fun h => (one_test D j L H a b x).mp ((h _ (delay_lt _ _)).mp
    ((one_test D j L H a a x).mpr rfl)),fun h k _ => ?_⟩
  rw [measured D j L H,measured D j L H,(after_eq _ k _ _).mpr h]

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.precision_mono
#print axioms LogicUnity.CrossRepo.RealizeObservers.fixed_cut
#print axioms LogicUnity.CrossRepo.RealizeObservers.slot_fixed
#print axioms LogicUnity.CrossRepo.RealizeObservers.measured
#print axioms LogicUnity.CrossRepo.RealizeObservers.exact_delay
#print axioms LogicUnity.CrossRepo.RealizeObservers.one_test
#print axioms LogicUnity.CrossRepo.RealizeObservers.read_from_point
