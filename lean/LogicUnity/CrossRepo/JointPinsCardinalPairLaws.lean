import LogicUnity.CrossRepo.JointPinsCardinalDoubleTotal

/-!
# The comparison laws of two adjacent shifts

Write J and K for the two strictly increasing maps. The open comparison
J x < K y separates x and y into different convex classes. Inside one
class all K images precede all J images, except at a singleton where
the two images can coincide. The equations below describe exactly
which initial actions on ℕ have an address in the measured iterate.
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

structure Moves (A : Type u) [LinearOrder A] where
  J : A → A
  K : A → A
  jm : StrictMono J
  km : StrictMono K

def Moves.Still (V : Moves α) (x : α) := V.K x = V.J x

def Moves.Before (V : Moves α) (x y : α) := V.J x < V.K y

def Moves.Same (V : Moves α) (x y : α) := ¬ V.Before x y ∧ ¬ V.Before y x

structure Laws (V : Moves α) : Prop where
  low : ∀ x, V.K x ≤ V.J x
  touch : ∀ {x y}, V.J x = V.K y → x = y
  apart : ∀ {x y z}, V.Before x z → V.Before x y ∨ V.Before y z
  square : ∀ x, V.Still (V.J x)
  next_fix : ∀ x, V.Still (V.K x) ↔ V.Still x
  next_before : ∀ x y, V.Before (V.K x) (V.K y) ↔ V.Before x y

/-- A comparison embedding on a suborder. -/
structure Realizes (V : Moves α) (W : Moves β) (F : Set α) (f : α → β) : Prop where
  inc : StrictMonoOn f F
  fix : ∀ {x}, x ∈ F → (W.Still (f x) ↔ V.Still x)
  test : ∀ {x y}, x ∈ F → y ∈ F → (W.Before (f x) (f y) ↔ V.Before x y)

variable {V : Moves α} {W : Moves β}
variable {a b d x y z : α} {F G T : Set α} {f : α → β}

theorem Moves.Before.mono (h : V.Before x y) (l : a ≤ x) (r : y ≤ b) :
    V.Before a b :=
  (V.jm.monotone l).trans_lt (h.trans_le (V.km.monotone r))

theorem Moves.Same.symm (h : V.Same x y) : V.Same y x := And.symm h

theorem Realizes.same (h : Realizes V W F f) (i : x ∈ F) (j : y ∈ F) :
    W.Same (f x) (f y) ↔ V.Same x y :=
  and_congr (not_congr (h.test i j)) (not_congr (h.test j i))

namespace Laws
variable (L : Laws V)
include L

theorem lt (h : V.Before x y) : x < y :=
  V.jm.lt_iff_lt.mp (lt_of_lt_of_le h (L.low y))

theorem left (h : V.Still x) : V.Before x y ↔ x < y := by
  unfold Moves.Still at h
  unfold Moves.Before
  rw [←h,V.km.lt_iff_lt]

theorem right (h : V.Still y) : V.Before x y ↔ x < y := by
  unfold Moves.Still at h
  unfold Moves.Before
  rw [h,V.jm.lt_iff_lt]

theorem different (h : V.Same x y) (l : x < y) : ¬V.Still x ∧ ¬V.Still y :=
  ⟨fun e => h.1 ((L.left e).mpr l),fun e => h.1 ((L.right e).mpr l)⟩

theorem shorter (h : ¬V.Still x) : V.K x < V.J x := (L.low x).lt_of_ne h

theorem equal : V.J x = V.K y ↔ x = y ∧ V.Still x := by
  constructor
  · intro h
    obtain rfl := L.touch h
    exact ⟨rfl,h.symm⟩
  rintro ⟨rfl,h⟩
  exact Eq.symm h

theorem inside (h : V.Same x y) (e : ¬V.Still x) : V.K x < V.J y :=
  lt_of_le_of_ne (le_of_not_gt h.2) (fun b => e ((L.touch b.symm) ▸ (L.equal.mp b.symm).2))

theorem chain (h : x ≤ y) (k : y ≤ z) :
    V.Before x z ↔ V.Before x y ∨ V.Before y z :=
  ⟨L.apart,fun p => p.elim (fun q => q.mono le_rfl k) (fun q => q.mono h le_rfl)⟩

theorem same_first (h : V.Same x y) : V.Before x z ↔ V.Before y z := by
  exact ⟨fun l => (L.apart l).resolve_left h.1,fun l => (L.apart l).resolve_left h.2⟩

theorem same_last (h : V.Same x y) : V.Before z x ↔ V.Before z y := by
  exact ⟨fun l => (L.apart l).resolve_right h.2,fun l => (L.apart l).resolve_right h.1⟩

theorem trans (h : V.Same x y) (g : V.Same y z) : V.Same x z :=
  ⟨fun l => g.1 ((L.same_first h).mp l),fun l => g.2 ((L.same_last h).mp l)⟩

theorem map_same (h : V.Same x y) : V.Same (V.K x) (V.K y) :=
  ⟨fun l => h.1 ((L.next_before _ _).mp l),fun l => h.2 ((L.next_before _ _).mp l)⟩

end Laws

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Laws.equal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Laws.chain
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Laws.trans
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Laws.map_same
