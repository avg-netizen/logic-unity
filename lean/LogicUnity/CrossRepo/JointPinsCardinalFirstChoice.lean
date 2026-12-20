import LogicUnity.CrossRepo.JointPinsCardinalFirstStep

/-!
# Free choices in the order recursion

Every pending upper bound lies above all assigned lower values and
supports the required future inequalities. The least such upper
bound can be used for all these constraints simultaneously.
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


def Ends (x : F) (f : F → I) :=
  {y | s 0 < y ∧ Wide y ∧ v.Future F x.val y ∧ ∀ t < x, f t < y}

theorem base_end (h : v.Prior x f) (e : x.val ∉ Set.range P) :
    ∃ y ∈ v.Ends x f, ∀ z < y, P z < x.val := by
  obtain ⟨y,l,d,w⟩ := v.cap e
  refine ⟨y,⟨(d _).mpr ?_,w,v.future l.le,?_⟩,fun _ j => (d _).mp j⟩
  · rw [v.first]
    exact v.above e
  intro t b
  exact (d _).mpr ((h t b).bound.trans_lt b)

theorem next_end (h : v.Prior x f) (e : y.val ∉ Set.range P)
    (b : y < x) (m : x.val < Q y.val) : R (f y) ∈ v.Ends x f := by
  obtain ⟨j,k⟩ := (h y b).high e
  exact ⟨j.trans_le up_strict.le_apply,k,
    Future.lower v (Future.next v (h y b).future) m.le,
    fun t l => v.below h e b l ((show t.val < x.val from l).trans m)⟩

theorem free (a : Small F) (h : v.Prior x f) (e : x.val ∉ Set.range P)
    (m : ¬ ∃ t : F, x.val = Q t.val) :
    ∃ z, v.Step x (fun y _ => f y) z := by
  obtain ⟨y,k,d⟩ := v.base_end h e
  let T := v.Ends x f
  have b : T.Nonempty := ⟨_,k⟩
  let w := wellFounded_lt.min T b
  have g : w ∈ T := wellFounded_lt.min_mem T b
  let Z := insert (s 0) (f '' Set.Iio x)
  have u : Small Z := Small.insert (mk_image_le.trans_lt ((mk_set_le _).trans_lt a)) _
  have l : ∀ z ∈ Z, z < w := by
    rintro z (rfl|⟨t,j,rfl⟩)
    · exact g.1
    exact g.2.2.2 _ j
  obtain ⟨z,n,r,j,p'⟩ := Future.buffer v a g.2.2.1 g.2.1 u l
  have px : P z < x.val := d _ (n.trans_le (wellFounded_lt.min_le k))
  refine ⟨z,px.le,fun _ i => (e ⟨_,i⟩).elim,
    fun t i => r _ (.inr ⟨t,i,rfl⟩),fun _ => ⟨r _ (.inl rfl),j⟩,p',?_,
    fun t _ i => (m ⟨t,i⟩).elim⟩
  intro t i o
  by_cases c : t.val ∈ Set.range P
  · obtain ⟨k,j⟩ := c
    apply (shift_strictMono M _ v.mono).lt_iff_lt.mp
    rw [(h t i).exact k j,←v.commute,j]
    exact px.trans o
  exact n.trans_le (wellFounded_lt.min_le (v.next_end h c i o))

theorem choose (a : Small F) (h : v.Prior x f) :
    ∃ z, v.Step x (fun y _ => f y) z := by
  by_cases e : x.val ∈ Set.range P
  · obtain ⟨z,l⟩ := e
    exact ⟨z,v.anchor h l⟩
  by_cases m : ∃ t : F, x.val = Q t.val
  · obtain ⟨t,l⟩ := m
    exact ⟨_,v.next_point h e l⟩
  exact v.free a h e m

end Axis
end First
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.Ends
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.base_end
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.next_end
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.free
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.choose
