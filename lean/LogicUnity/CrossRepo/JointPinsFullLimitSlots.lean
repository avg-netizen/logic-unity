import LogicUnity.CrossRepo.JointPinsFullLimitTransform
import LogicUnity.CrossRepo.JointPinsFullLimitProfile

/-!
The critical action sits naturally inside the faithful entry action

The inclusion preserves the orbit cuts and least supports. Omitting a
single preimage at the critical level already forces an extra entry.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)
variable {z} {o : Obj z X} {v₀ : State (Room X)}
open RnDilatorIteratedCollapse (Predilator Dilator Trace Psi psi_wellFounded normalForm_exists_unique)
variable {k l : ℕ}
variable {E : Predilator} {g : ℕ → E.obj ℕ}
universe w'
variable {D' : EmbeddingAlgebra.{0,w'} ℕ} {z' : D'.A} {r₀ : ℕ → ℕ}
open RealizeQiUniversality (initial root slot_gamma)
open RealizeDyadicSlots (level start start_mono move_start mark_top level_mark)
variable (L : Leveled)

def pick (a : X) : Fin 1 ↪o X :=
  OrderEmbedding.ofStrictMono (fun _ => a) fun i j h =>
    False.elim (h.ne (Subsingleton.elim i j))

theorem Intertwines.axis (v : Intertwines z z' r₀) (q : r₀ (kappa D z 0) = kappa D' z' 0)
    (a : X) : v.induce X (Limit.axis z a) = Limit.axis z' a := by
  have w : v.induce ℕ (Limit.axis z 0) = Limit.axis z' 0 := by
    rw [←anchor_axis,←anchor_axis,v.at_anchor,q]
  have t : v.induce (Fin 1) (Limit.axis z 0) = Limit.axis z' 0 := by
    apply (relabel z' (pick (0 : ℕ))).injective
    rw [←v.natural,axis_map,axis_map]
    exact w
  have l := v.natural (pick a) (Limit.axis z 0)
  rw [axis_map,t,axis_map] at l
  exact l

theorem dyadic :
    Intertwines (D:=initial L) (D':=system L) (root L) (gen L) start := by
  refine ⟨start_mono,fun i n => ?_⟩
  rw [read_critical,read_slot,move_start]

theorem dyadic_base (n : ℕ) :
    start (kappa (initial L) (root L) n) = kappa (system L) (gen L) n := by
  rw [address_nat,address L (system L),slot_gamma]

theorem dyadic_axis (a : X) :
    (dyadic L).induce X (axis (D:=initial L) (root L) a) = axis (D:=system L) (gen L) a :=
  (dyadic L).axis (dyadic_base L 0) a

theorem levels_step (i n : ℕ) :
    level (step (D:=system L) (gen L) i n) =
      step (D:=initial L) (root L) i (level n) := by
  rw [read_critical,read_slot,RealizeDyadicSlots.move,level_mark]

theorem dyadic_range (i n : ℕ) :
    start n ∈ Set.range (step (D:=system L) (gen L) i) ↔
      n ∈ Set.range (step (D:=initial L) (root L) i) := by
  constructor
  · rintro ⟨j,t⟩
    refine ⟨level j,?_⟩
    rw [←levels_step,t,←mark_top,level_mark]
  rintro ⟨j,rfl⟩
  exact ⟨_,((dyadic L).eqn i j).symm⟩

theorem exact_of_slots (u : Exact (D:=system L) (gen L)) :
    Exact (D:=initial L) (root L) := by
  intro i n h
  apply (dyadic_range L i n).mp
  apply u
  unfold Care at *
  rw [←(dyadic L).eqn,←(dyadic L).eqn,of_not_not h]
  exact not_not_intro rfl

theorem onto_of_slots (u : Function.Surjective (anchor (D:=system L) (gen L))) :
    Function.Surjective (anchor (D:=initial L) (root L)) :=
  (onto_iff _).mpr (exact_of_slots L (onto_exact u))

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Intertwines.axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.dyadic
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.dyadic_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.levels_step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.dyadic_range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.exact_of_slots
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.onto_of_slots
