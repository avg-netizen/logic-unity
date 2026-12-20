import LogicUnity.CrossRepo.JointPinsCardinalCarrier
import LogicUnity.CrossRepo.JointPinsCardinalSize

/-!
# Strict interpolation between two attained position vectors

The bare shift image with the prescribed anchors realizes the least
possible position vector. The original hull itself realizes a second,
larger vector. The requested positions are strictly between them.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
local notation "j" => up M
local notation "k" => kShift M
local notation "D" => Set.Iio (s 1)

open PairSlots (Reflect)
open Products (Carrier)
variable {H B : Set (IterUlt M)} {r : IterUlt M → IterUlt M}

theorem target_strict (w : Set.MapsTo (prescribed M) H B) :
    StrictMono (target w) := fun _ _ l => (skip_mover M).mono (up_strict l)

theorem on_self (v : Reflect H) : Set.MapsTo (prescribed M) H H :=
  (v.maps skipSecond_strict).comp (v.maps succ_strict)

theorem least_positions (v : Reflect H) :
    IsLeast (positions H Carrier) (fun z => position z) := by
  let f (x : H) := prescribed M x.val
  have m : StrictMono f := fun _ _ l => (skip_mover M).mono (up_strict l)
  let e := m.orderIso f
  have d : DiagramOn H (prescribed M) := by
    have t : DiagramOn H j := DiagramOn.reindex succ_strict
    exact t.comp (DiagramOn.reindex skipSecond_strict (F:=Set.univ)) (fun _ _ => trivial)
  have u : Set.MapsTo (prescribed M) H (Set.range f) := fun x h => ⟨⟨x,h⟩,rfl⟩
  refine ⟨⟨Set.range f,u,(iso_carrier_iff v e (fun _ => rfl)).mp d,?_⟩,?_⟩
  · exact funext (fun x => position_iso e x)
  rintro _ ⟨A,w,_,rfl⟩
  exact fun z => position_mono (target_strict w) z

theorem self_positions (v : Reflect H) :
    observed (on_self v) ∈ positions H Carrier :=
  ⟨H,on_self v,⟨v.incl,v.rows⟩,rfl⟩

theorem between_positions (v : Reflect H) :
    (fun z => position z) < requested v ∧ requested v < observed (on_self v) := by
  have inc : StrictMono (position (X:=H)) := fun _ _ l => position_lt.mpr l
  have low (z : H) : z ≤ source v z := (skip_mover M).mono.le_apply
  have high (z : H) : source v z ≤ target (on_self v) z :=
    (skip_mover M).mono.monotone up_strict.le_apply
  have l : v.point 1 < source v (v.point 1) := (skip_mover M).moves
  have t : source v (v.point 0) < target (on_self v) (v.point 0) :=
    (skip_mover M).mono (up_mover M).moves
  exact ⟨lt_of_le_not_ge (fun z => inc.monotone (low z))
      (fun h => (inc l).not_ge (h (v.point 1))),
    lt_of_le_not_ge (fun z => inc.monotone (high z))
      (fun h => (inc t).not_ge (h (v.point 0)))⟩

variable (M)

/-- Finite lists suffice to distinguish the values of the iterate. -/
theorem iterate_size : #I = 2 ^ #Ω := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  haveI := infinite_base M
  let read (p : I) (L : List Ω) := val p (fun i => L.getD i d)
  have e : Function.Injective read := by
    intro p q h
    apply (eq_iff_ae _ _).mpr
    apply ae_of_forall
    intro w
    let N := max (rep p).arity (rep q).arity
    let L := (List.range N).map w
    have a (i) (l : i < N) : L.getD i d = w i := by
      simp only [L,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range l]
      rfl
    exact (val_congr p (fun i l => (a i (l.trans_le (le_max_left _ _))).symm)).trans
      ((congrFun h L).trans (val_congr q (fun i l => a i (l.trans_le (le_max_right _ _)))))
  apply le_antisymm
  · have s' := mk_le_of_injective e
    rw [←power_def,mk_list_eq_mk,power_self_eq (aleph0_le_mk Ω)] at s'
    exact s'
  obtain ⟨t,_,b⟩ := large_interval M
  exact b.symm.trans_le (mk_set_le _)

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.least_positions
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.self_positions
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.between_positions
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.iterate_size
