import LogicUnity.CrossRepo.JointPinsCardinalAnyRecurrence

/-!
# Forced values on interval indices

The diagram determines the values on earlier P or Q images.
Closure under lower witnesses is enough to verify the inequalities
at an anchor. Only eventual upper bounds remain to be considered
when choosing a free value.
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

namespace AnySlot
open First
variable {H F G K : Set (IterUlt M)} {z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))


local notation "O" => zero M
variable {a b : IterUlt M} {k m : ℕ}

namespace Scale
variable (v : Scale M p)
local notation "P" => shift M p v.mono
local notation "Q" => v.source
local notation "R" => v.target
variable {x y t d : F} {f : F → IterUlt M}

structure Step (x : F) (a : ∀ y : F, y < x → I) (z : I) : Prop where
  bound : P z ≤ x.val
  exact : ∀ w, P w = x.val → z = w
  strict : ∀ y, ∀ l : y < x, a y l < z
  high : x.val ∉ Set.range P → O < z ∧ High R z
  before : ∀ y, ∀ l : y < x, x.val < Q y.val → z < R (a y l)
  under : ∀ y, ∀ l : y < x, x.val = Q y.val → z = R (a y l)

def Prior (x : F) (f : F → I) : Prop :=
  ∀ y, y < x → v.Step y (fun t _ => f t) (f y)

theorem below (h : v.Prior x f) (e : y.val ∉ Set.range P) (b : y < x) (a : t < x)
    (l : t.val < Q y.val) : f t < R (f y) := by
  rcases lt_trichotomy t y with j|rfl|j
  · exact ((h y b).strict t j).trans_le v.tgt.le_apply
  · exact v.jumps _ ((h t a).high e).1
  exact (h t a).before y j l

theorem anchor (j : v.Prepared F) (h : v.Prior x f) (e : P z = x.val) :
    v.Step x (fun t _ => f t) z := by
  refine ⟨e.le,fun w j => (shift_strictMono M _ v.mono).injective (e.trans j.symm),?_,
    fun m => (m ⟨z,e⟩).elim,?_,?_⟩
  · intro t a
    apply (shift_strictMono M _ v.mono).lt_iff_lt.mp
    exact ((h t a).bound.trans_lt a).trans_eq e.symm
  · intro t a l
    obtain ⟨w,m,u,d⟩ := j _ t.property z (e.symm ▸ x.property) (e.trans_lt l)
    rcases u.eq_or_lt with r|r
    · exact d.trans_eq (congrArg R ((h t a).exact w r).symm)
    let y : F := ⟨P w,m⟩
    have k : y < t := r
    exact d.trans (v.tgt (((h y (k.trans a)).exact _ rfl).symm.trans_lt ((h t a).strict y k)))
  intro t a l
  have d : Q t.val ∈ Set.range P := ⟨z,e.trans l⟩
  obtain ⟨w,j⟩ := v.preimage _ d
  rw [(h t a).exact w j]
  apply (shift_strictMono M _ v.mono).injective
  rw [←v.commute,j,←l,e]

theorem next_point (h : v.Prior x f) (e : x.val ∉ Set.range P) (l : x.val = Q y.val) :
    v.Step x (fun t _ => f t) (R (f y)) := by
  have a : y.val ∉ Set.range P := by
    rintro ⟨w,d⟩
    exact e ⟨R w,by rw [←v.commute,d,←l]⟩
  have b : y < x := (v.moves _ (v.above a)).trans_eq l.symm
  have u := h y b
  obtain ⟨r,k⟩ := u.high a
  refine ⟨?_,fun w j => (e ⟨w,j⟩).elim,?_,
    fun _ => ⟨r.trans_le v.tgt.le_apply,k.next⟩,?_,?_⟩
  · rw [←v.commute,l]
    exact v.src.monotone u.bound
  · intro t w
    exact v.below h a b w ((show t.val < x.val from w).trans_eq l)
  · intro t w j
    have d : y < t := v.src.lt_iff_lt.mp (l.symm.trans_lt j)
    exact v.tgt ((h t w).strict y d)
  intro t w j
  have d : y = t := Subtype.ext (v.src.injective (l.symm.trans j))
  exact congrArg (R ∘ f) d

end Scale
end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Scale.Step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Scale.below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Scale.anchor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Scale.next_point
