import LogicUnity.CrossRepo.JointPinsCardinalPairFill

/-!
# Propagating a partial address to the two images

The tests are sufficient to control every comparison in the union.
An equality across the two images can occur only at an old point
where the two actions agreed.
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
variable {g : α → β}

def Moves.push (V : Moves α) (F : Set α) := V.J '' F ∪ V.K '' F

structure Advances (V : Moves α) (W : Moves β) (F : Set α) (f g : α → β) : Prop where
  left : ∀ {x}, x ∈ F → g (V.J x) = W.J (f x)
  right : ∀ {x}, x ∈ F → g (V.K x) = W.K (f x)

theorem advance (L : Laws V) (h : Realizes V W F f) : ∃ g, Advances V W F f g := by
  classical
  let g (u : α) := if p : u ∈ V.J '' F then W.J (f p.choose)
    else if t : u ∈ V.K '' F then W.K (f t.choose) else f u
  refine ⟨g,?_,?_⟩
  · intro x i
    have q := Set.mem_image_of_mem V.J i
    rw [show g (V.J x) = _ from dif_pos q,V.jm.injective q.choose_spec.2]
  intro x i
  unfold g
  split
  · rename_i p
    have e := L.touch p.choose_spec.2
    have c : V.Still x := by
      have d := p.choose_spec.2
      rw [e] at d
      exact d.symm
    rw [e]
    exact Eq.symm ((h.fix i).mpr c)
  have q := Set.mem_image_of_mem V.K i
  rw [dif_pos q,V.km.injective q.choose_spec.2]

theorem Realizes.mixed (L : Laws V) (K : Laws W) (h : Realizes V W F f)
    (i : x ∈ F) (j : y ∈ F) :
    W.K (f x) < W.J (f y) ↔ V.K x < V.J y := by
  have d : W.J (f y) = W.K (f x) ↔ V.J y = V.K x := by
    rw [K.equal,L.equal]
    exact and_congr ⟨fun e => h.inc.injOn j i e,congrArg _⟩ (h.fix j)
  rw [←not_le,←not_le (a:=V.J y),le_iff_lt_or_eq,le_iff_lt_or_eq (a:=V.J y)]
  exact not_congr (or_congr (h.test j i) d)

theorem Advances.inc (L : Laws V) (K : Laws W) (h : Realizes V W F f)
    (u : Advances V W F f g) : StrictMonoOn g (V.push F) := by
  rintro _ (⟨x,i,rfl⟩|⟨x,i,rfl⟩) _ (⟨y,j,rfl⟩|⟨y,j,rfl⟩) l
  · rw [u.left i,u.left j]
    exact W.jm (h.inc i j (V.jm.lt_iff_lt.mp l))
  · rw [u.left i,u.right j]
    exact (h.test i j).mpr l
  · rw [u.right i,u.left j]
    exact (h.mixed L K i j).mpr l
  rw [u.right i,u.right j]
  exact W.km (h.inc i j (V.km.lt_iff_lt.mp l))

theorem Advances.realizes (L : Laws V) (K : Laws W) (h : Realizes V W F f)
    (u : Advances V W F f g) : Realizes V W (V.push F) g := by
  have t := u.inc L K h
  refine ⟨t,?_,?_⟩
  · rintro _ (⟨x,i,rfl⟩|⟨x,i,rfl⟩)
    · rw [u.left i]
      exact iff_of_true (K.square _) (L.square _)
    rw [u.right i,K.next_fix,L.next_fix]
    exact h.fix i
  intro a b p q
  have v := t.lt_iff_lt p q
  rcases p with ⟨x,i,rfl⟩|⟨x,i,rfl⟩
  · have k : W.Still (g (V.J x)) := by rw [u.left i]; exact K.square _
    exact (K.left k).trans (v.trans (L.left (L.square _)).symm)
  rcases q with ⟨y,j,rfl⟩|⟨y,j,rfl⟩
  · have k : W.Still (g (V.J y)) := by rw [u.left j]; exact K.square _
    exact (K.right k).trans (v.trans (L.right (L.square _)).symm)
  rw [u.right i,u.right j,K.next_before,L.next_before]
  exact h.test i j

theorem Advances.image (u : Advances V W F f g) :
    g '' V.push F = W.push (f '' F) := by
  ext b
  constructor
  · rintro ⟨_,(⟨x,i,rfl⟩|⟨x,i,rfl⟩),rfl⟩
    · exact .inl ⟨_,⟨_,i,rfl⟩,(u.left i).symm⟩
    exact .inr ⟨_,⟨_,i,rfl⟩,(u.right i).symm⟩
  rintro (⟨_,⟨x,i,rfl⟩,rfl⟩|⟨_,⟨x,i,rfl⟩,rfl⟩)
  · exact ⟨_,.inl ⟨_,i,rfl⟩,u.left i⟩
  exact ⟨_,.inr ⟨_,i,rfl⟩,u.right i⟩

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.advance
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Realizes.mixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Advances.realizes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Advances.image
