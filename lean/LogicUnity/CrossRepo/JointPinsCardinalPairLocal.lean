import LogicUnity.CrossRepo.JointPinsCardinalPairSplit

/-!
# Local criteria for inserting a comparison point
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace Duo
variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
variable {V : Moves α} {W : Moves β}
variable {a b d x y z : α} {F G T : Set α} {f : α → β}
variable {w : β} {P : β → Prop}

structure Neighbor (F : Set α) (x z y : α) : Prop where
  left : x ∈ F
  right : y ∈ F
  lt : x < z
  gt : z < y
  covers : ∀ a ∈ F, a ≤ x ∨ y ≤ a

structure Fit (V : Moves α) (W : Moves β) (f : α → β) (x z y : α) (w : β) : Prop where
  lt : f x < w
  gt : w < f y
  still : W.Still w ↔ V.Still z
  left : W.Before (f x) w ↔ V.Before x z
  right : W.Before w (f y) ↔ V.Before z y

theorem Neighbor.outside (d : Neighbor F x z y) : z ∉ F := by
  intro h
  exact (d.covers z h).elim d.lt.not_ge d.gt.not_ge

theorem Neighbor.image (d : Neighbor F x z y) (m : StrictMonoOn f F) :
    ∀ a ∈ f '' F, a ≤ f x ∨ f y ≤ a := by
  rintro _ ⟨a,h,rfl⟩
  exact (d.covers a h).imp (m.monotoneOn h d.left) (m.monotoneOn d.right h)

theorem Fit.compare (L : Laws V) (K : Laws W) (r : Realizes V W F f)
    (d : Neighbor F x z y) (v : Fit V W f x z y w) (h : a ∈ F) :
    (f a < w ↔ a < z) ∧ (w < f a ↔ z < a) ∧
      (W.Before (f a) w ↔ V.Before a z) ∧ (W.Before w (f a) ↔ V.Before z a) := by
  rcases d.covers a h with l|l
  · have b := r.inc.monotoneOn h d.left l
    have u := b.trans_lt v.lt
    have t := l.trans_lt d.lt
    exact ⟨iff_of_true u t,iff_of_false u.asymm t.asymm,
      (K.chain b v.lt.le).trans
        ((or_congr (r.test h d.left) v.left).trans (L.chain l d.lt.le).symm),
      iff_of_false (fun e => u.asymm (K.lt e)) (fun e => t.asymm (L.lt e))⟩
  have b := r.inc.monotoneOn d.right h l
  have u := v.gt.trans_le b
  have t := d.gt.trans_le l
  exact ⟨iff_of_false u.asymm t.asymm,iff_of_true u t,
    iff_of_false (fun e => u.asymm (K.lt e)) (fun e => t.asymm (L.lt e)),
    (K.chain v.gt.le b).trans
      ((or_congr v.right (r.test d.right h)).trans (L.chain d.gt.le l).symm)⟩

/-- One extension is simultaneous on both comparisons and both reserve conditions. -/
theorem Fit.extend (L : Laws V) (K : Laws W) (r : Realizes V W F f)
    (d : Neighbor F x z y) (v : Fit V W f x z y w) (h : Safe W P (f '' F))
    (g : Nice W P w) (l : Space W P (f x) w) (u : Space W P w (f y)) :
    ∃ b : α → β, Set.EqOn b f F ∧ Realizes V W (insert z F) b ∧
      Safe W P (b '' insert z F) := by
  classical
  let b := Function.update f z w
  have bv : b z = w := Function.update_self _ _ _
  have be : Set.EqOn b f F :=
    fun a t => Function.update_of_ne (show a ≠ z from fun e => d.outside (e ▸ t)) _ _
  refine ⟨b,be,⟨?_,?_,?_⟩,?_⟩
  · rintro a (rfl|ha) c (rfl|hc) k
    · exact (lt_irrefl _ k).elim
    · rw [bv,be hc]
      exact (v.compare L K r d hc).2.1.mpr k
    · rw [be ha,bv]
      exact (v.compare L K r d ha).1.mpr k
    rw [be ha,be hc]
    exact r.inc ha hc k
  · rintro a (rfl|ha)
    · rw [bv]
      exact v.still
    rw [be ha]
    exact r.fix ha
  · rintro a c (rfl|ha) (rfl|hc)
    · exact iff_of_false (fun e => lt_irrefl _ (K.lt e)) (fun e => lt_irrefl _ (L.lt e))
    · rw [bv,be hc]
      exact (v.compare L K r d hc).2.2.2
    · rw [be ha,bv]
      exact (v.compare L K r d ha).2.2.1
    rw [be ha,be hc]
    exact r.test ha hc
  refine (h.insert K (Set.mem_image_of_mem _ d.left) (Set.mem_image_of_mem _ d.right)
    (d.image r.inc) v.lt v.gt g l u).restrict ?_
  rintro _ ⟨a,(rfl|ha),rfl⟩
  · exact .inl bv
  exact .inr ⟨a,ha,(be ha).symm⟩

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Fit.compare
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Fit.extend
