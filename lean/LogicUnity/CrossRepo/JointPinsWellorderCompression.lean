import LogicUnity.CrossRepo.JointPinsWellorderOneClosure

/-!
# Compressing a descent to a well-order of the size of the rank

The union of the ranges of the countably many functions involved
suffices. In particular, the first excluded ordinal has exactly the
cardinality of the ordinal levels of the ambient rank.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Cardinal Terms
variable {δ α : Ordinal.{u+1}} {x : Terms.Term o}

include z in
theorem rank_size : #(ℕ × O) = #O := by
  letI : Infinite O := Infinite.of_injective (κ) (kappa_strictMono A z).injective
  rw [mk_prod,mk_nat,Cardinal.lift_aleph0,Cardinal.lift_id',aleph0_mul_mk_eq]

theorem compress (s : Starts z x) :
    ∃ (Y : Type (u+1)) (_ : LinearOrder Y) (_ : WellFoundedLT Y),
      #Y ≤ #O ∧ ¬ Preserves z Y := by
  obtain ⟨f,rfl,m⟩ := s
  let r := fun i : ℕ × O => (f i.1).val i.2
  let T := Set.range r
  let Y := Shrink.{u+1} T
  let w := (equivShrink.{u+1} T).symm
  letI : LinearOrder Y := LinearOrder.lift' w w.injective
  have k : StrictMono (fun y : Y => (w y).val) := fun _ _ l => l
  let g := w.symm ∘ Set.rangeFactorization r
  have h : Function.Surjective g := w.symm.surjective.comp Set.rangeFactorization_surjective
  refine ⟨Y,inferInstance,k.wellFoundedLT,(mk_le_of_surjective h).trans_eq (rank_size z),?_⟩
  intro u
  apply u (fun i a => g (i,a)) (Term.arg ∘ f)
  intro i
  refine (Pair.reverse z ((m i).pair z)).mono z ?_
  intro a b l
  rw [←k.lt_iff_lt]
  simp only [g,Function.comp_apply,Equiv.apply_symm_apply]
  exact l

theorem Frontier.card (t : Frontier z δ) : δ.card = #O := by
  have m : ¬ Safe z δ := fun h => ((t _).mp h).false
  unfold Safe at m
  push Not at m
  obtain ⟨_,s,_⟩ := m
  obtain ⟨Y,_,_,k,r⟩ := compress z s
  have l : δ ≤ typeLT Y :=
    le_of_not_gt fun v => r ((safe_type z _).mp ((t _).mpr v))
  have a := Ordinal.card_le_card l
  have b := Ordinal.card_le_card ((t _).mp (Safe.base z)).le
  rw [Ordinal.card_type] at a b
  exact (a.trans k).antisymm b

theorem Frontier.between (t : Frontier z δ) :
    typeLT O < δ ∧ δ < (succ (#O)).ord := by
  refine ⟨(t _).mp (Safe.base z),?_⟩
  rw [Cardinal.lt_ord,t.card z]
  exact lt_succ _

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.compress
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.card
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.between
