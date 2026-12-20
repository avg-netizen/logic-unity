import LogicUnity.CrossRepo.JointPinsRankCertified
import LogicUnity.CrossRepo.JointPinsRankCofinal

/-!
# Native realization from pure membership at any limit height

The critical sequence and the larger dyadic chart are cofinal.
Every tape is checked on those levels, including all completions.
There is no exhaustion, measure or table-totality hypothesis.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon AppRibbonCopy RealizeLaverLists
open LaverFBridge AppDyadicCritical RealizeQiSource RealizeAbstractTables
open LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RealizeQiTrace
variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
variable {P Q : Pat} {T : Deck} {ms : List ℕ}

include z in
theorem levels_exhausted : Exhaustible o :=
  Strong.exhaustible (a:=z.val) z.prop

theorem levels_elementary : FactLogic.Elementary ((A).act z) :=
  Strong.elementaryFacts (a:=z.val) z.prop (levels_exhausted z)

theorem orbit_eq (n : ℕ) : kappa A z n = criticalSeq z.val n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [kappa,ih]; rfl

theorem orbit_cofinal (x : Set.Iio o) : ∃ n, x < kappa A z n := by
  obtain ⟨n,h⟩ := Strong.cofinal (a:=z.val) z.prop x
  exact ⟨n,(orbit_eq z n).symm ▸ h⟩

theorem chart_cofinal (x : Set.Iio o) : ∃ n, x < RealizeAbstractTables.gamma A z n := by
  obtain ⟨n,h⟩ := orbit_cofinal z x
  rw [Full.address (levelled z) A z n] at h
  exact ⟨_,h⟩

theorem chart_facts (xs : List (Set.Iio o)) (m : Critical.Marked (B:=A) z xs) (l : ℕ) :
    SubtleOmega.Fact xs l ↔ ReflectionCompletion.ShapedFacts.Shape xs l :=
  Critical.fact_iff (rank_logical z (levels_exhausted z)) (levelled z) m l

theorem native_checked (r : Realized C z P T) : Critical.Checked C z P T :=
  checked z (levels_exhausted z) r

theorem native_walk (v : Valid P) (r : walk rawStep P ms = some Q) :
    Critical.Checked C z Q (trace P (source P) ms) :=
  certified_walk z (levels_exhausted z) v r

variable (ho : IsSuccPrelimit o) (e : RankEmbedding o) (h : MovesObject e)

theorem pure_walk (v : Valid P) (r : walk rawStep P ms = some Q) :
    Critical.Checked (universeComp ho) (generator ho e h) Q (trace P (source P) ms) :=
  native_walk (generator ho e h) v r

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.levels_exhausted
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.levels_elementary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.orbit_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.orbit_cofinal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.chart_cofinal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.chart_facts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.native_checked
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.native_walk
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.pure_walk
