import LogicUnity.CrossRepo.RealizeFirstBridge

/-!
# Exact ranks of the marks and a strict gap in order type

The initial iterate has type F(ω). This already fits below the second
successor mark of the fixed point, whereas the elementary comparison
of the two orders is cofinal. Here F denotes the seed dilator on types.
-/

namespace LogicUnity.CrossRepo.RealizeFirstAction
open MixedIter SubtleOmega FactLogic Filter ImageMover
open RnDilatorIteratedCollapse
variable {Ω : Type} [LinearOrder Ω] (U : NormalMeasure Ω)

local notation "X" => First U
local notation "D" => uniform U (First U)
local notation "e" => firstRoll U
open Ordinal
open TriplesMeasureSeeds (IterUlt)
variable [WellFoundedLT Ω]

noncomputable def index (x : X) := typein (α:=X) (· < ·) x

theorem index_least : index U (least U) = 0 := by
  apply le_antisymm _ bot_le
  by_contra! a
  have p := typein_lt_type (α:=X) (· < ·) (least U)
  obtain ⟨x,z⟩ := typein_surj (α:=X) (· < ·) (a.trans p)
  have b : index U (least U) ≤ index U x :=
    (typein_le_typein _).mpr (least_le U _).not_gt
  exact a.not_ge (b.trans_eq z)

theorem index_next (x : X) : index U (next U x) = stages U (index U x) := by
  have a : typein (α:=Power U X) (· < ·) (e (next U x)) = index U (next U x) :=
    typein_apply (e).toRelIsoLT.toInitialSeg _
  rw [←a,next,OrderIso.apply_symm_apply]
  exact (stages_rank U x).symm

theorem index_mark (n : ℕ) : index U (mark U n) = (stages U)^[n] 0 := by
  induction n with
  | zero => exact index_least U
  | succ n ih => rw [mark_next,index_next,ih,Function.iterate_succ_apply']

theorem first_mark : index U (mark U 1) = typeLT Ω :=
  (index_mark U 1).trans (stages_zero U)

theorem iterate_type : typeLT (IterUlt U) = stages U (typeLT ℕ) := by
  rw [stages_type]
  exact (prefixIso U).toRelIsoLT.ordinalType_congr

include U in
theorem omega_below : typeLT ℕ < typeLT Ω := by
  by_contra! a
  obtain ⟨f⟩ := Ordinal.type_le_iff.mp a
  exact no_numbers U f f.injective

theorem second_mark : typeLT (IterUlt U) < index U (mark U 2) := by
  rw [iterate_type,mark_next,index_next,first_mark]
  exact stages_strict U (omega_below U)

theorem larger : typeLT (IterUlt U) < typeLT X :=
  (second_mark U).trans (typein_lt_type (α:=X) (· < ·) _)

theorem no_reverse : ¬ Nonempty (X ↪o IterUlt U) :=
  fun ⟨f⟩ => (larger U).not_ge f.ltEmbedding.ordinal_type_le

end LogicUnity.CrossRepo.RealizeFirstAction

#print axioms LogicUnity.CrossRepo.RealizeFirstAction.index_mark
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.first_mark
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.iterate_type
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.second_mark
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.larger
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.no_reverse
