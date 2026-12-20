import LogicUnity.CrossRepo.JointPinsCardinalBlockSlices

/-!
# Removing the gaps from left to right

The partial inverses are chosen on successive images of the
prescribed set. Comparison with the shifted bounding seeds ensures
that the indices of the upper bounds never increase. Thus each
tested point eventually stays fixed.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Families
namespace Blocks
variable {F H : Set (IterUlt M)} {p q : ℕ → ℕ}

def residual (p : ℕ → ℕ) (i j : ℕ) := if j ≤ i then j else p j - p i + i

def width (p : ℕ → ℕ) (i : ℕ) := p (i+1) - p i - 1

theorem residual_mono (h : StrictMono p) (i : ℕ) : StrictMono (residual p i) := by
  intro a b l
  by_cases u : b ≤ i
  · simp only [residual,if_pos (l.le.trans u),if_pos u,l]
  have v := h (lt_of_not_ge u)
  have t := h l
  unfold residual
  split_ifs <;> omega

theorem initial (z : p 0 = 0) : residual p 0 = p := by
  funext j
  cases j <;> simp [residual,z]

theorem factor (h : StrictMono p) (i : ℕ) :
    residual p i = stretch i (width p i) ∘ residual p (i+1) := by
  funext j
  have a : p i < p (i+1) := h (Nat.lt_succ_self i)
  by_cases u : j ≤ i+1
  · simp only [Function.comp_apply,residual,stretch,width]
    by_cases v : j = i+1
    · subst j
      split_ifs <;> omega
    split_ifs <;> omega
  have d := h (lt_of_not_ge u)
  simp only [Function.comp_apply,residual,stretch,width]
  split_ifs <;> omega

theorem sequence (b : #F < size M 0) (h : StrictMono p) (z : p 0 = 0) :
    ∃ f : ℕ → I → I, (∀ i, DiagramOn F (f i)) ∧
      (∀ i x, f i (shift M _ h x) = shift M _ (residual_mono h i) x) ∧
      ∀ x ∈ F, ∀ n, x < s n → ∀ i ≥ n, f i x = f n x := by
  classical
  let Y (f : I → I) := (f '' F) ∪ Set.range s
  have small (f : I → I) : #(Y f) < size M 0 := by
    have a := le_max_left ℵ₀ (#F)
    haveI : Countable (Set.range s) := (Set.countable_range s).to_subtype
    have r : #(Set.range s) ≤ ℵ₀ := mk_le_aleph0
    exact (mk_union_le _ _).trans_lt
      ((add_le_of_le a (mk_image_le.trans (le_max_right _ _))
        (r.trans a)).trans_lt (max_lt (large M 0) b))
  choose G back sign using fun i f => gap (small f) i (width p i)
  let f : ℕ → I → I := Nat.rec id (fun i g => G i g ∘ g)
  have step (i) (x) : f (i+1) x = G i (f i) (f i x) := rfl
  have upper (x : I) (m : x ∈ F) (n : ℕ) (l : x < s n) (i : ℕ) : f i x < s n := by
    induction i with
    | zero => exact l
    | succ i ih =>
      let g := stretch_mono i (width p i)
      have a : f i x ∈ Y (f i) := .inl ⟨x,m,rfl⟩
      have t : shift M _ g (s n) ∈ Y (f i) :=
        .inr ⟨_,(shift_seed M _ g n).symm⟩
      have v := (sign i (f i)).order a t
      rw [step]
      exact (v.mp (ih.trans_le (shift_strictMono M _ g).le_apply)).trans_eq (back i (f i) _)
  refine ⟨f,?_,?_,?_⟩
  · intro i
    induction i with
    | zero => exact ⟨fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
    | succ i ih =>
      exact ih.comp (sign i (f i)) (fun x m => .inl ⟨x,m,rfl⟩)
  · intro i x
    induction i with
    | zero =>
      exact (RealizePair.slot_agree h (residual_mono h 0) x).mpr
        (fun j _ => congrFun (initial z).symm j)
    | succ i ih =>
      let g := stretch_mono i (width p i)
      let r := residual_mono h (i+1)
      have e : shift M _ (residual_mono h i) x = shift M _ g (shift M _ r x) := by
        rw [←shift_comp]
        exact (RealizePair.slot_agree _ _ x).mpr fun j _ => congrFun (factor h i) j
      rw [step,ih,e]
      exact back i (f i) _
  intro x m n l i a
  induction a with
  | refl => rfl
  | @step i v ih =>
    have e : shift M _ (stretch_mono i (width p i)) (f i x) = f i x :=
      shift_fix_lt_seed _ _ _ n (fun _ r => if_pos (r.le.trans v)) (upper x m n l i)
    rw [step]
    exact ((congrArg (G i (f i)) e.symm).trans (back i (f i) _)).trans ih

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.residual_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.factor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.sequence
