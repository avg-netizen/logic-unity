import LogicUnity.CrossRepo.JointPinsCardinalSectionsTame

/-!
# Fixed syntax after an arbitrary small partition

Color the finite pieces of a proposed obstruction and retain any
measure-one set of rows for each piece. Below the cofinality bound,
failure forces one color, one sign and one formula or row whose
successful-column sets realize all patterns on a measure-one set.
Every pattern has strictly more witnesses than the size of the base.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
local notation "D" => Set.Iio (s 1)
namespace Traces
variable {α : Type u} {F : Set (IterUlt M)} {G : Ω → IterUlt M → IterUlt M}

def columns (G : Ω → I → I) (C : Finset F → α) (R : Finset F → Set Ω)
    (i : α) (P : Syntax) : Set (Set Ω) :=
  {T | ∃ B, C B = i ∧ ∃ a ∈ R B,
    {b | DiagramOn (part B) (array (fun _ => G) a b)} ∈ M.U ∧
      T ∈ sections (part B) (array (fun _ => G) a) P}

theorem columns_large (C : Finset F → α) (R : Finset F → Set Ω)
    {i : α} {P : Syntax} {T : Set Ω} (v : T ∈ columns G C R i P) : T ∈ M.U := by
  obtain ⟨_,_,_,_,h,w⟩ := v
  exact sections_large h P T w

theorem good_rows (v : ∀ B : Finset I, {b | DiagramOn (B : Set I) (G b)} ∈ M.U)
    (B : Finset F) :
    {a | {b | DiagramOn (part B) (array (fun _ => G) a b)} ∈ M.U} ∈ M.U := by
  classical
  let A := B.image (Subtype.val : F → I)
  have e : part B = (A : Set I) := Finset.coe_image.symm
  rw [e]
  refine Filter.mem_of_superset (slice_finite A) fun a h => ?_
  refine Filter.mem_of_superset (v (A.image (fun x => slice x a))) fun _ t => ?_
  exact DiagramOn.comp h t (fun _ m => Finset.mem_image.mpr ⟨_,m,rfl⟩)

theorem partition (b : #F < Order.cof D) (n : ¬ Signed F)
    (inv : ∀ a, Function.LeftInverse (G a) (up M))
    (v : ∀ B : Finset I, {b | DiagramOn (B : Set I) (G b)} ∈ M.U)
    (C : Finset F → α) (m : #α < gapSize M 2) (R : Finset F → Set Ω)
    (q : ∀ B, R B ∈ M.U) :
    ∃ i P, ∃ H ∈ M.U, Many (#Ω) (columns G C R i P) H := by
  classical
  by_contra z
  have t (i) : ∃ H ∈ M.U, ∀ P, Tame M (columns G C R i P) H :=
    tame_countable (columns G C R i) fun P w => z ⟨i,P,w⟩
  choose H h w using t
  have l : #(Set.range (H ∘ C)) < gapSize M 2 :=
    (mk_le_mk_of_subset (Set.range_comp_subset_range C H)).trans_lt (mk_range_le.trans_lt m)
  refine n (by_tails b inv (H ∘ C) (fun _ => h _) l ?_)
  intro B
  refine Filter.mem_of_superset (M.U.inter_mem (q B) (good_rows v B)) ?_
  rintro a ⟨r,d⟩
  haveI : Finite (part B) := Set.Finite.to_subtype
    ((Finset.finite_toSet B).image Subtype.val)
  exact sections_tame d (fun P T f => w (C B) P T ⟨B,rfl,a,r,d,f⟩)

end Traces

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.columns_large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.good_rows
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.partition
