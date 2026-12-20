import LogicUnity.CrossRepo.JointPinsCardinalPairPropagate

/-!
# Restoring room under both shifts

Across a class boundary the previous separator can itself be
shifted. Inside one class the first shift of a lower companion
separates the two kinds of images.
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
variable {α : Type v} {β : Type u} [LinearOrder α] [LinearOrder β]
variable {V : Moves α} {W : Moves β}
variable {a b d x y z : α} {F G T : Set α} {f : α → β}
variable {P U : α → Prop}

theorem Laws.same_still (L : Laws V) (h : V.Same x y) : V.Still x ↔ V.Still y := by
  rcases lt_trichotomy x y with l|rfl|l
  · exact iff_of_false (L.different h l).1 (L.different h l).2
  · rfl
  exact iff_of_false (L.different h.symm l).2 (L.different h.symm l).1

theorem Safe.push (L : Laws V) (h : Safe V P F)
    (j : ∀ {a}, P a → U (V.J a)) (k : ∀ {a}, P a → U (V.K a)) :
    Safe V U (V.push F) := by
  constructor
  · rintro _ (⟨x,p,rfl⟩|⟨x,p,rfl⟩)
    · exact ⟨j (h.nice p).good,fun c => (c (L.square _)).elim⟩
    refine ⟨k (h.nice p).good,fun c => ?_⟩
    obtain ⟨a,t,l,u⟩ := (h.nice p).companion (mt (L.next_fix _).mpr c)
    exact ⟨V.K a,k t,V.km l,L.map_same u⟩
  intro a b p q
  rcases p with ⟨x,i,rfl⟩|⟨x,i,rfl⟩
  · exact Space.base (L.square _)
  intro e t
  have c := mt (L.next_fix _).mpr e
  rcases q with ⟨y,m,rfl⟩|⟨y,m,rfl⟩
  · by_cases d : V.Before x y
    · obtain ⟨z,g,st,l,u⟩ := h.gap i m c d
      exact ⟨V.J z,j g,L.square _,(L.low _).trans_lt (V.jm l),V.jm u⟩
    have r : V.Same x y := ⟨d,(L.lt t).asymm⟩
    obtain ⟨z,g,l,u⟩ := (h.nice m).companion (mt (L.same_still r).mpr c)
    exact ⟨V.J z,j g,L.square _,L.inside (L.trans r u.symm) c,V.jm l⟩
  obtain ⟨z,g,st,l,u⟩ := h.gap i m c ((L.next_before _ _).mp t)
  exact ⟨V.K z,k g,(L.next_fix _).mpr st,V.km l,V.km u⟩

theorem Safe.deep {T : Set I} (h : Safe (actual M) (Multiple 1) T) :
    Safe (actual M) Deep ((actual M).push T) :=
  h.push (laws M) (fun m => m.J) (fun m => m.K)

theorem next_diagram {e : α → I} (L : Laws V) (a : G.Finite)
    (d : V.push F ⊆ G) (i : x ∈ V.push F) (t : y ∈ V.push F)
    (b : ∀ z ∈ G, x ≤ z ∧ z ≤ y) (r : Realizes V (actual M) F e)
    (h : Safe (actual M) (Multiple 1) (e '' F)) :
    ∃ g : α → I, Advances V (actual M) F e g ∧ Realizes V (actual M) G g ∧
      Safe (actual M) (Multiple 1) (g '' G) := by
  obtain ⟨u,p⟩ := advance L r
  have c : Safe (actual M) Deep (u '' V.push F) := by rw [p.image]; exact h.deep
  obtain ⟨g,q,s',v⟩ := fill_deep (n:=1) L a d i t b (p.realizes L (laws M) r) c
  exact ⟨g,⟨fun j => (q (.inl ⟨_,j,rfl⟩)).trans (p.left j),
    fun j => (q (.inr ⟨_,j,rfl⟩)).trans (p.right j)⟩,s',v⟩

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Safe.push
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Safe.deep
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.next_diagram
