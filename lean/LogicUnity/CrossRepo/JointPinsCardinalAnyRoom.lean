import LogicUnity.CrossRepo.JointPinsCardinalAnyAbsorb

/-!
# Room at shifted successors

When passing from one interval to the next, the lower side has
cofinality at least the first gap bound. Shifts fixing zero preserve
the successor relation by the previously proved cut theorem.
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
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))


local notation "O" => zero M
variable {a b d t : IterUlt M} {k m : ℕ}

theorem wide_one (M : NormalMeasure Ω) : Wide (seed (M:=M) 1) := by
  intro F h u
  let r (a : F) : Set.Iio (seed (M:=M) 1) := ⟨a.val,u a.property⟩
  have e : ¬ IsCofinal (Set.range r) :=
    fun t => h.not_ge ((Order.cof_le t).trans mk_range_le)
  unfold IsCofinal at e
  push Not at e
  obtain ⟨p,v⟩ := e
  exact ⟨_,p.property,fun _ l => v _ ⟨⟨_,l⟩,rfl⟩⟩

theorem wide (h : 0 < i) : Wide (s i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : 0 < i
    · exact (show up M (s i) = s (i+1) from shift_seed M _ succ_strict i) ▸ (ih e).up
    obtain rfl : i = 0 := by omega
    exact wide_one M

def Next (x y : I) := x < y ∧ ∀ z < y, z ≤ x

theorem succ (x : I) : ∃ y, Next x y := by
  obtain ⟨n,h⟩ := RealizePair.seed_cofinal M x
  let T := Set.Ioi x
  have d : T.Nonempty := ⟨_,h⟩
  exact ⟨wellFounded_lt.min T d,wellFounded_lt.min_mem T d,fun _ l =>
    le_of_not_gt (fun e => wellFounded_lt.not_lt_min T e l)⟩

theorem Next.shift (h : Next x y) (v : Blocks p) :
    Next (shift M _ v.mono x) (shift M _ v.mono y) := by
  refine ⟨shift_strictMono M _ v.mono h.1,fun z l => le_of_not_gt fun e => ?_⟩
  have u := First.Small.nat (M:=M) (fun _ => x)
  obtain ⟨t,a,d⟩ := section_bound v u (x:=z) (by rintro _ ⟨_,rfl⟩;exact e)
  exact (d x ⟨0,rfl⟩).not_ge (h.2 _
    ((shift_strictMono M _ v.mono).lt_iff_lt.mp (a.trans_lt l)))

theorem Next.wide (h : Next x y) (a : 0 < i) : Wide (start i y) := by
  intro F v u
  obtain ⟨t,l,d⟩ := AnySlot.wide (M:=M) a _ (v.image (last i)) (by
    rintro _ ⟨w,_,rfl⟩
    exact small _ _)
  refine ⟨combine i x t,step h.1 l _,fun z b => ?_⟩
  have m := h.2 _ ((start_bound _ _ _).mp (u b))
  have k : combine i (first i z) (last i z) < combine i x t := by
    rcases m.eq_or_lt with e|e
    · rw [e]
      exact within i x (d _ ⟨z,b,rfl⟩)
    exact step e (small _ _) _
  rwa [recover] at k

theorem successor_below (h : Wide y) (a : First.Small F) (u : ∀ z ∈ F, z < y) :
    ∃ x < y, (∀ z ∈ F, z < x) ∧ ∃ t, Next t x := by
  obtain ⟨w,e,d⟩ := h F a (fun _ l => u _ l)
  obtain ⟨v,l,k⟩ := h _ (First.Small.nat (M:=M) (fun _ => w)) (by rintro _ ⟨_,rfl⟩;exact e)
  obtain ⟨x,b⟩ := succ w
  have m := k w ⟨0,rfl⟩
  have j : x ≤ v := le_of_not_gt (fun t => m.not_ge (b.2 _ t))
  exact ⟨x,j.trans_lt l,fun _ p => (d _ p).trans b.1,w,b⟩

end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.wide_one
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.wide
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.succ
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Next.shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Next.wide
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.successor_below
