import LogicUnity.CrossRepo.JointPinsCardinalLaterSlice

/-!
# Equivariant inversion after a fixed prefix

Apply the inverse on the set of slices separately at each ground
point, then assemble the resulting values. Both restrictions and
commuting squares pass through the assembly.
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

namespace Later
open First
variable {H F G K : Set (IterUlt M)} {x y : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))
local notation "R" => up M

namespace At


theorem inverse (v : At n p q) (a : First.Small F) :
    ∃ g : I → I, Function.LeftInverse g (shift M _ v.left) ∧ StrictMonoOn g F ∧
      Square F g v.right (skipAt_mono n) := by
  induction n generalizing p q F with
  | zero =>
    obtain ⟨g,e,l,j,_⟩ := v.one.inverse a
    exact ⟨g,e,l,fun x m => (j _ m).trans (congrFun (PairSlots.old_zero M).symm _)⟩
  | succ n ih =>
    choose h k t r using fun d : Ω => ih v.tail (a.image (fun x => slice x d))
    choose g e using fun x => assemble (fun d => h d (slice x d))
    refine ⟨g,?_,?_,?_⟩
    · intro x
      refine slice_eq_iff.mpr (Filter.mem_of_superset
        (M.U.inter_mem (e (shift M _ v.left x)) (Later.split v.left v.blocks.zero x)) ?_)
      rintro d ⟨l,u⟩
      exact (Eq.trans l (congrArg (h d) u)).trans (k d _)
    · intro x m y w l
      refine slice_lt_iff.mpr (Filter.mem_of_superset
        (M.U.inter_mem (M.U.inter_mem (e x) (e y)) (slice_lt l)) ?_)
      rintro d ⟨⟨f,b⟩,u⟩
      exact f.trans_lt ((t d ⟨x,m,rfl⟩ ⟨y,w,rfl⟩ u).trans_eq (Eq.symm b))
    intro x m
    refine slice_eq_iff.mpr (Filter.mem_of_superset
      (M.U.inter_mem (M.U.inter_mem (e (shift M _ v.right x)) (Later.split v.right (v.fixed _ (Nat.zero_lt_succ _)) x))
        (M.U.inter_mem (e x) (Families.Blocks.slice_omit (g x) n))) ?_)
    rintro d ⟨⟨l,u⟩,j,b⟩
    exact (Eq.trans l (congrArg (h d) u)).trans
      ((r d _ ⟨x,m,rfl⟩).trans (Eq.trans b (congrArg (omitSlot M n) j)).symm)

theorem signed (v : At n p q) (a : First.Small F) :
    ∃ g : I → I, Function.LeftInverse g (shift M _ v.left) ∧ DiagramOn F g ∧
      Square F g v.right (skipAt_mono n) := by
  obtain ⟨H,_,⟨A⟩⟩ := atlas M
  obtain ⟨C,j⟩ := Atlas.Code.natural A
  have m : First.Small (C.support F) := C.size.trans_lt (max_lt (First.lower M) a)
  obtain ⟨g,e,l,d⟩ := v.inverse m
  exact ⟨C.change g,C.left j _ e,C.signed l,promote j _ _ d⟩

theorem frame (v : At n p q) (a : First.Small H) (d : SeedHull H) :
    ∃ f : H → I, Full.Frame p H f ∧ ∀ x : H, f (d.act v.right x) = omitSlot M n (f x) := by
  obtain ⟨g,e,t,k⟩ := v.signed a
  refine ⟨g ∘ Subtype.val,⟨d,v.blocks,?_,?_,fun x => e x.val⟩,fun x => k _ x.property⟩
  · intro φ x
    exact (t.formulas _ _ (fun i _ => (x i).property)).symm.trans (d.incl φ x)
  intro n x y
  exact (d.rows n x y).trans (t.rows _ _ _ (fun i _ => ⟨(x i).property,(y i).property⟩))

end At
end Later
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.At.inverse
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.At.signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.At.frame
