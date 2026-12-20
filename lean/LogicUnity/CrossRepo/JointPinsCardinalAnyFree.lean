import LogicUnity.CrossRepo.JointPinsCardinalAnyForced

/-!
# Free values chosen at successor indices

At a free point choose a successor below the least outstanding upper
bound. Every later image of this successor admits the same room
for the next choice.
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

theorem cap {x : I} (e : x ∉ Set.range P) :
    ∃ y, x < P y ∧ (∀ z, z < y ↔ P z < x) ∧ Wide y := by
  let T := {z | x < P z}
  obtain ⟨i,k⟩ := RealizePair.seed_cofinal M x
  have t : T.Nonempty := ⟨s i,k.trans_le (shift_strictMono M _ v.mono).le_apply⟩
  let y := wellFounded_lt.min T t
  have m : x < P y := wellFounded_lt.min_mem T t
  have b (z) : z < y ↔ P z < x := by
    refine ⟨fun l => ?_,fun h => (shift_strictMono M _ v.mono).lt_iff_lt.mp (h.trans m)⟩
    exact (le_of_not_gt (fun h => wellFounded_lt.not_lt_min T h l)).lt_of_ne
      (fun q => e ⟨z,q⟩)
  refine ⟨y,m,b,?_⟩
  have j : Set.Iio y = {z | P z < x} := Set.ext b
  rw [Wide,j]
  exact cut v.toBlocks e

def Ends (_ : Scale M p) (x : F) (f : F → I) :=
  {y | O < y ∧ Wide y ∧ ∀ t < x, f t < y}

theorem base_end (h : v.Prior x f) (e : x.val ∉ Set.range P) :
    ∃ y ∈ v.Ends x f, ∀ z < y, P z < x.val := by
  obtain ⟨y,l,d,w⟩ := v.cap e
  refine ⟨y,⟨(d _).mpr ?_,w,?_⟩,fun _ j => (d _).mp j⟩
  · rw [shift_zero]
    exact v.above e
  intro t b
  exact (d _).mpr ((h t b).bound.trans_lt b)

theorem next_end (h : v.Prior x f) (e : y.val ∉ Set.range P)
    (b : y < x) (m : x.val < Q y.val) : R (f y) ∈ v.Ends x f := by
  obtain ⟨j,k⟩ := (h y b).high e
  exact ⟨j.trans_le v.tgt.le_apply,k 0,
    fun t l => v.below h e b l ((show t.val < x.val from l).trans m)⟩

theorem free (a : First.Small F) (h : v.Prior x f) (e : x.val ∉ Set.range P)
    (m : ¬ ∃ t : F, x.val = Q t.val) :
    ∃ z, v.Step x (fun y _ => f y) z := by
  obtain ⟨y,k,d⟩ := v.base_end h e
  let T := v.Ends x f
  have b : T.Nonempty := ⟨_,k⟩
  let w := wellFounded_lt.min T b
  have g : w ∈ T := wellFounded_lt.min_mem T b
  let Z := insert (O) (f '' Set.Iio x)
  have u : First.Small Z := First.Small.insert (mk_image_le.trans_lt ((mk_set_le _).trans_lt a)) _
  have l : ∀ z ∈ Z, z < w := by
    rintro z (rfl|⟨t,j,rfl⟩)
    · exact g.1
    exact g.2.2 _ j
  obtain ⟨z,n,r,c,j⟩ := successor_below g.2.1 u l
  have px : P z < x.val := d _ (n.trans_le (wellFounded_lt.min_le k))
  refine ⟨z,px.le,fun _ i => (e ⟨_,i⟩).elim,
    fun t i => r _ (.inr ⟨t,i,rfl⟩),fun _ => ⟨r _ (.inl rfl),v.high _ _ j⟩,?_,
    fun t _ i => (m ⟨t,i⟩).elim⟩
  intro t i o
  by_cases c : t.val ∈ Set.range P
  · obtain ⟨k,j⟩ := c
    apply (shift_strictMono M _ v.mono).lt_iff_lt.mp
    rw [(h t i).exact k j,←v.commute,j]
    exact px.trans o
  exact n.trans_le (wellFounded_lt.min_le (v.next_end h c i o))

theorem choose (g : v.Prepared F) (a : First.Small F) (h : v.Prior x f) :
    ∃ z, v.Step x (fun y _ => f y) z := by
  by_cases e : x.val ∈ Set.range P
  · obtain ⟨z,l⟩ := e
    exact ⟨z,v.anchor g h l⟩
  by_cases m : ∃ t : F, x.val = Q t.val
  · obtain ⟨t,l⟩ := m
    exact ⟨_,v.next_point h e l⟩
  exact v.free a h e m

end Scale
end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Scale.cap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Scale.base_end
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Scale.next_end
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Scale.free
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Scale.choose
