import LogicUnity.CrossRepo.JointPinsCardinalPairLevels

/-!
# Reserve witnesses on finite comparison diagrams

An interval crossing a class boundary has a reserved point where the
two shifts coincide, unless its left endpoint is already such a point.
Each endpoint on which they disagree also has an earlier companion.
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
variable {P U : α → Prop}

structure Nice (V : Moves α) (P : α → Prop) (x : α) : Prop where
  good : P x
  companion : ¬ V.Still x → ∃ a, P a ∧ a < x ∧ V.Same a x

def Space (V : Moves α) (P : α → Prop) (x y : α) :=
  ¬ V.Still x → V.Before x y → ∃ a, P a ∧ V.Still a ∧ x < a ∧ a < y

structure Safe (V : Moves α) (P : α → Prop) (F : Set α) : Prop where
  nice : ∀ {x}, x ∈ F → Nice V P x
  gap : ∀ {x y}, x ∈ F → y ∈ F → Space V P x y

theorem Nice.mono (h : Nice V P x) (g : ∀ a, P a → U a) : Nice V U x := by
  refine ⟨g _ h.good,fun e => ?_⟩
  obtain ⟨a,p,t,d⟩ := h.companion e
  exact ⟨a,g _ p,t,d⟩

theorem Space.mono (h : Space V P x y) (g : ∀ a, P a → U a) : Space V U x y := by
  intro e l
  obtain ⟨a,p,t,d,r⟩ := h e l
  exact ⟨a,g _ p,t,d,r⟩

theorem Safe.mono (h : Safe V P F) (g : ∀ a, P a → U a) : Safe V U F :=
  ⟨fun i => (h.nice i).mono g,fun i j => (h.gap i j).mono g⟩

theorem Safe.restrict (h : Safe V P F) (g : G ⊆ F) : Safe V P G :=
  ⟨fun i => h.nice (g i),fun i j => h.gap (g i) (g j)⟩

theorem Space.base (h : V.Still x) : Space V P x y := fun q => (q h).elim

theorem Space.close (h : V.Same x y) : Space V P x y := fun _ q => (h.1 q).elim

theorem Space.backward (L : Laws V) (h : y ≤ x) : Space V P x y :=
  fun _ q => (h.not_gt (L.lt q)).elim

theorem Space.trans (L : Laws V) (h : Space V P x y) (g : Space V P y z)
    (l : x ≤ y) (r : y ≤ z) : Space V P x z := by
  intro e m
  by_cases u : V.Before x y
  · obtain ⟨a,p,q,v,w⟩ := h e u
    exact ⟨a,p,q,v,w.trans_le r⟩
  have b : ¬ V.Still y := by
    rcases l.eq_or_lt with eq|lt
    · exact eq ▸ e
    exact fun k => u ((L.right k).mpr lt)
  obtain ⟨a,p,q,v,w⟩ := g b ((L.apart m).resolve_left u)
  exact ⟨a,p,q,l.trans_lt v,w⟩

theorem Space.earlier (L : Laws V) (h : Space V P x y) (d : V.Same a x) (l : a < x) :
    Space V P a y := by
  intro _ m
  obtain ⟨b,p,q,v,w⟩ := h (L.different d l).2 ((L.same_first d).mp m)
  exact ⟨b,p,q,l.trans v,w⟩

theorem Space.later (L : Laws V) (h : Space V P x y) (d : V.Same x a) (l : x < a) :
    Space V P a y := by
  intro _ m
  obtain ⟨b,p,q,v,w⟩ := h (L.different d l).1 ((L.same_first d).mpr m)
  exact ⟨b,p,q,(L.right q).mp ((L.same_first d).mp ((L.right q).mpr v)),w⟩

theorem Space.before (L : Laws V) (h : Space V P x y) (d : V.Same a y) :
    Space V P x a := by
  intro e m
  obtain ⟨b,p,q,v,w⟩ := h e ((L.same_last d).mp m)
  exact ⟨b,p,q,v,(L.left q).mp ((L.same_last d).mpr ((L.left q).mpr w))⟩

theorem Safe.insert (L : Laws V) (h : Safe V P F) (i : x ∈ F) (j : y ∈ F)
    (v : ∀ a ∈ F, a ≤ x ∨ y ≤ a) (l : x < z) (r : z < y) (d : Nice V P z)
    (m : Space V P x z) (u : Space V P z y) : Safe V P (insert z F) := by
  constructor
  · rintro _ (rfl|b)
    · exact d
    exact h.nice b
  rintro a b (rfl|w) (rfl|t)
  · exact Space.backward L le_rfl
  · rcases v b t with q|q
    · exact Space.backward L (q.trans l.le)
    exact Space.trans L u (h.gap j t) r.le q
  · rcases v a w with q|q
    · exact Space.trans L (h.gap w i) m q l.le
    exact Space.backward L (r.le.trans q)
  exact h.gap w t

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Space.trans
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Space.later
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Space.before
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Safe.insert
