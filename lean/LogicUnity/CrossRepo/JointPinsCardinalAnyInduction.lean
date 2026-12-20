import LogicUnity.CrossRepo.JointPinsCardinalAnyPrefix

/-!
# A commuting left inverse at every individual omission

Induct on the index of the first moved slot. A consecutive start is
handled by slicing. A missing slot is handled by the preceding
interval argument. Both operations preserve the full support bound.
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

namespace Preserves

def Can (v : Preserves n p q) (F : Set I) :=
  ∃ g : I → I, Function.LeftInverse g (shift M _ v.mono) ∧ StrictMonoOn g F ∧
    Square F g v.inc (skipAt_mono n)

theorem cons (v : Preserves (n+1) p q) (e : p 1 = 1)
    (ih : ∀ {F : Set I}, First.Small F → (v.tail_case e).Can F)
    (a : First.Small F) : v.Can F := by
  choose h k t r using fun d : Ω => ih (a.image (fun x => slice x d))
  choose g e using fun x => assemble (fun d => h d (slice x d))
  refine ⟨g,?_,?_,?_⟩
  · intro x
    refine slice_eq_iff.mpr (Filter.mem_of_superset
      (M.U.inter_mem (e (shift M _ v.mono x)) (Later.split v.mono v.zero x)) ?_)
    rintro d ⟨l,u⟩
    exact (Eq.trans l (congrArg (h d) u)).trans (k d _)
  · intro x m y w l
    refine slice_lt_iff.mpr (Filter.mem_of_superset
      (M.U.inter_mem (M.U.inter_mem (e x) (e y)) (slice_lt l)) ?_)
    rintro d ⟨⟨f,b⟩,u⟩
    exact f.trans_lt ((t d ⟨x,m,rfl⟩ ⟨y,w,rfl⟩ u).trans_eq (Eq.symm b))
  intro x m
  refine slice_eq_iff.mpr (Filter.mem_of_superset
    (M.U.inter_mem (M.U.inter_mem (e (shift M _ v.inc x)) (Later.split v.inc v.zero_q x))
      (M.U.inter_mem (e x) (Families.Blocks.slice_omit (g x) n))) ?_)
  rintro d ⟨⟨l,u⟩,j,b⟩
  exact (Eq.trans l (congrArg (h d) u)).trans
    ((r d _ ⟨x,m,rfl⟩).trans (Eq.trans b (congrArg (omitSlot M n) j)).symm)

theorem gap (v : Preserves (n+1) p q) {t : ℕ → ℕ} (w : Preserves (n+1) t r)
    (b : Comparison (t (n+1)) skipSecond q r) (e : ∀ i, p i = skipSecond (t i))
    (ih : ∀ {F : Set I}, First.Small F → w.Can F)
    (a : First.Small F) : v.Can F := by
  obtain ⟨g,u,d,k⟩ := Second.inverse b a
  obtain ⟨h,l,j,z⟩ := ih (a.image g)
  refine ⟨h ∘ g,?_,j.comp d (Set.mapsTo_image _ _),?_⟩
  · intro x
    have r : shift M _ v.mono x = kShift M (shift M _ w.mono x) := by
      rw [kShift,←shift_comp]
      exact (RealizePair.slot_agree _ _ _).mpr fun i _ => e i
    rw [r,Function.comp_apply,u _,l _]
  intro x m
  exact (congrArg h (k x m)).trans (z _ ⟨x,m,rfl⟩)

theorem bounded (j : ℕ) (v : Preserves n p q) (l : p n < j)
    (a : First.Small F) : v.Can F := by
  induction j generalizing n p q F with
  | zero => omega
  | succ j ih =>
    cases n with
    | zero =>
      obtain ⟨g,e,l,d,_⟩ := v.start.inverse a
      exact ⟨g,e,l,fun x m => (d _ m).trans (congrFun (PairSlots.old_zero M).symm _)⟩
    | succ n =>
      rcases (v.mono.id_le 1).eq_or_lt with e|e
      · apply v.cons e.symm _ a
        intro K b
        apply ih (v.tail_case e.symm) _ b
        have d := v.positive
        unfold Later.tail
        omega
      obtain ⟨t,r,w,b,h,k⟩ := v.reduce e
      exact v.gap w b h (fun m => ih w (k.trans_le (Nat.le_of_lt_succ l)) m) a

theorem inverse (v : Preserves n p q) (a : First.Small F) :
    ∃ g : I → I, Function.LeftInverse g (shift M _ v.mono) ∧ StrictMonoOn g F ∧
      Square F g v.inc (skipAt_mono n) :=
  bounded _ v (Nat.lt_succ_self _) a

end Preserves
end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Preserves.cons
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Preserves.gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Preserves.bounded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Preserves.inverse
