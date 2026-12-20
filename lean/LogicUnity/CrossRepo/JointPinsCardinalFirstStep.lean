import LogicUnity.CrossRepo.JointPinsCardinalFirstCap

/-!
# Prescribed values in the order recursion

Two kinds of points have prescribed values. The inverse is required
on points in the image of P. The intertwining equation determines
values on points in the image of Q. The two prescriptions agree on
the intersection.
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

namespace First
variable {H F G K : Set (IterUlt M)} {z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))
local notation "R" => up M

namespace Axis
variable (v : Axis p q)
local notation "P" => shift M p v.mono
local notation "Q" => shift M q v.inc

variable {x y t d : F} {f : F → IterUlt M}


structure Step (x : F) (a : ∀ y : F, y < x → I) (z : I) : Prop where
  bound : P z ≤ x.val
  exact : ∀ w, P w = x.val → z = w
  strict : ∀ y, ∀ l : y < x, a y l < z
  high : x.val ∉ Set.range P → s 0 < z ∧ Wide (R z)
  future : v.Future F x.val z
  before : ∀ y, ∀ l : y < x, x.val < Q y.val → z < R (a y l)
  under : ∀ y, ∀ l : y < x, x.val = Q y.val → z = R (a y l)

def Prior (x : F) (f : F → I) : Prop :=
  ∀ y, y < x → v.Step y (fun t _ => f t) (f y)

theorem up_moves (l : s 0 ≤ z) : z < R z :=
  moves (p:=id) (q:=fun i => i+1) ⟨⟨strictMono_id,rfl⟩,succ_strict,fun _ => rfl⟩ l

theorem below (h : v.Prior x f) (e : y.val ∉ Set.range P) (b : y < x) (a : t < x)
    (l : t.val < Q y.val) : f t < R (f y) := by
  rcases lt_trichotomy t y with j|rfl|j
  · exact ((h y b).strict t j).trans_le up_strict.le_apply
  · exact up_moves ((h t a).high e).1.le
  exact (h t a).before y j l

theorem anchor (h : v.Prior x f) (e : P z = x.val) :
    v.Step x (fun t _ => f t) z := by
  refine ⟨e.le,fun w j => (shift_strictMono M _ v.mono).injective (e.trans j.symm),?_,
    fun m => (m ⟨z,e⟩).elim,v.future e.ge,?_,?_⟩
  · intro t a
    apply (shift_strictMono M _ v.mono).lt_iff_lt.mp
    exact ((h t a).bound.trans_lt a).trans_eq e.symm
  · intro t a l
    exact (h t a).future 1 z (e.symm ▸ x.property) (e.trans_lt l)
  intro t a l
  have d : Q t.val ∈ Set.range P := ⟨z,e.trans l⟩
  obtain ⟨w,j⟩ := v.preimage d
  rw [(h t a).exact w j]
  apply (shift_strictMono M _ v.mono).injective
  rw [←v.commute,j,←l,e]

theorem next_point (h : v.Prior x f) (e : x.val ∉ Set.range P) (l : x.val = Q y.val) :
    v.Step x (fun t _ => f t) (R (f y)) := by
  have a : y.val ∉ Set.range P := by
    rintro ⟨w,d⟩
    exact e ⟨R w,by rw [←v.commute,d,←l]⟩
  have b : y < x := (v.moves (v.above a).le).trans_eq l.symm
  have u := h y b
  obtain ⟨r,k⟩ := u.high a
  refine ⟨?_,fun w j => (e ⟨w,j⟩).elim,?_,
    fun _ => ⟨r.trans_le up_strict.le_apply,k.up⟩,?_,?_,?_⟩
  · rw [←v.commute,l]
    exact (shift_strictMono M _ v.inc).monotone u.bound
  · intro t w
    exact v.below h a b w ((show t.val < x.val from w).trans_eq l)
  · rw [l]
    exact Future.next v u.future
  · intro t w j
    have d : y < t := (shift_strictMono M _ v.inc).lt_iff_lt.mp (l.symm.trans_lt j)
    exact up_strict ((h t w).strict y d)
  intro t w j
  have d : y = t := Subtype.ext ((shift_strictMono M _ v.inc).injective (l.symm.trans j))
  exact congrArg (R ∘ f) d

end Axis
end First
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.Step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.Prior
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.up_moves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.anchor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.next_point
