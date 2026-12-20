import LogicUnity.CrossRepo.JointPinsCardinalPairBands

/-!
# Lowering the first point when both images agree

The initial band can be built above a temporarily larger value.
Only its least point must be lowered afterwards. All reserves for
later points survive this operation.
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

theorem restore (L : Laws V) (K : Laws W) (r : Realizes V W F f)
    (d : Safe W P (f '' F)) (a : x ∈ F) (h : ∀ t ∈ F, x ≤ t)
    (i : V.Still x) (j : W.Still w) (k : P w) (l : w ≤ f x) :
    ∃ g : α → β, g x = w ∧ (∀ t ≠ x, g t = f t) ∧
      Realizes V W F g ∧ Safe W P (g '' F) := by
  classical
  let g := Function.update f x w
  have e : g x = w := Function.update_self _ _ _
  have b (t) (c : t ≠ x) : g t = f t := Function.update_of_ne c _ _
  have inc : StrictMonoOn g F := by
    intro t p u q m
    have d := r.inc p q m
    rw [b u ((h t p).trans_lt m).ne']
    by_cases t' : t = x
    · subst t
      rw [e]
      exact l.trans_lt d
    rw [b t t']
    exact d
  have m : W.Still (g x) := by rw [e]; exact j
  refine ⟨g,e,b,⟨inc,?_,?_⟩,?_,?_⟩
  · intro t p
    rcases eq_or_ne t x with rfl|c
    · exact iff_of_true m i
    rw [b t c]
    exact r.fix p
  · intro t u p q
    have v := inc.lt_iff_lt p q
    rcases eq_or_ne t x with rfl|c
    · exact (K.left m).trans (v.trans (L.left i).symm)
    rcases eq_or_ne u x with rfl|o
    · exact (K.right m).trans (v.trans (L.right i).symm)
    rw [b t c,b u o]
    exact r.test p q
  · rintro _ ⟨t,p,rfl⟩
    rcases eq_or_ne t x with rfl|c
    · exact ⟨e.symm ▸ k,fun q => (q m).elim⟩
    rw [b t c]
    exact d.nice ⟨_,p,rfl⟩
  rintro _ _ ⟨t,p,rfl⟩ ⟨u,q,rfl⟩
  rcases eq_or_ne t x with rfl|c
  · exact Space.base m
  rcases eq_or_ne u x with rfl|o
  · exact Space.backward K (inc.monotoneOn a p (h _ p))
  rw [b t c,b u o]
  exact d.gap ⟨_,p,rfl⟩ ⟨_,q,rfl⟩

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.restore
