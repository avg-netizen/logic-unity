import LogicUnity.CrossRepo.JointPinsCardinalBasePulls

/-!
# Actual core labels on the whole ground order

Via enumeration the hull of all increasing charts has the original
order type. Its distinguished labels are in both intrinsic cores
and the enumeration sends them into the actual measured order.
Almost every index is unchanged under this identification.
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
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {i j n : ℕ} {r h : Ω → Ω}

variable (v : Checks M d H D R)

local notation "Y" => arena H D


theorem fixed_large (m : D ∈ M.U) (b : Ω ≃o D) :
    {x | (b x).val = x} ∈ M.U := by
  have k : StrictMono (Subtype.val ∘ b) := (Subtype.strictMono_coe _).comp b.strictMono
  refine Filter.mem_of_superset (M.U.inter_mem m
    (M.diag _ fun i => M.tail (b i).val)) ?_
  rintro x ⟨h,l⟩
  let i := b.symm ⟨x,h⟩
  have e : (b i).val = x := congrArg Subtype.val (b.apply_symm_apply _)
  have t : i ≤ x := le_trans k.le_apply e.le
  rcases t.eq_or_lt with g|g
  · exact (congrArg (Subtype.val ∘ b) g.symm).trans e
  exact (e.not_lt (l _ g)).elim

namespace Whole
variable (b : Ω ≃o D) (e : arena H D ≃o Ω)

def mark (z : Ω) : Y := ⟨(b z).val,seed_subset v (b z).property⟩

def label : Ω → Ω := e ∘ mark v b

theorem strict : StrictMono (label v b e) :=
  e.strictMono.comp (show StrictMono (mark v b) from fun _ _ h => b.strictMono h)

theorem unchanged : {x | label v b e x = x} ∈ M.U := by
  refine Filter.mem_of_superset (M.U.inter_mem (fixed_large v.large b)
    (fixed_large (M:=M) (Filter.mem_of_superset v.large (seed_subset v)) e.symm)) ?_
  rintro x ⟨m,k⟩
  exact (congrArg e (show mark v b x = e.symm x from Subtype.ext (m.trans (Eq.symm k)))).trans
    (e.apply_symm_apply _)

include v in
theorem above (x : Y) : ∃ y, x < y := by
  obtain ⟨z,h,m⟩ := M.above v.large x.val
  exact ⟨⟨z,seed_subset v h⟩,m⟩

theorem cores (x : Ω) : Core (label v b e x) ∧ CoreI (label v b e x) := by
  let k := mark v b x
  obtain ⟨h,j⟩ := v.cores _ (b x).property
  constructor
  · intro c l
    obtain ⟨y,rfl⟩ := e.surjective c
    have r : Reach k y := ((native v).rows 0 (fun _ => k) (fun _ => y)).mpr
      (h y.val (show k < y from e.lt_iff_lt.mp l))
    exact (Products.iso_rows e 0 (fun _ => k) (fun _ => y)).mp r
  rw [coreI_iff_sat] at j ⊢
  intro n
  exact (Products.iso_elementary e (above v) _ (fun _ => k)).mpr
    (((native v).incl _ (fun _ => k)).mp (j n))

noncomputable def onD (r : Ω → Ω) (x : Ω) : Ω := by
  classical
  exact if m : x ∈ D then (b (r (b.symm ⟨x,m⟩))).val else x

theorem onD_apply (r : Ω → Ω) (x : Ω) : onD b r (b x).val = (b (r x)).val := by
  simp [onD,(b x).property]

theorem actD (a : StrictMono r) : Map D (onD b r) := by
  constructor
  · intro x w y l d
    simp only [onD,dif_pos w,dif_pos l]
    exact b.strictMono (a (b.symm.strictMono (show (⟨x,w⟩ : D) < ⟨y,l⟩ from d)))
  intro x h
  simp only [onD,dif_pos h]
  exact Subtype.property _

noncomputable def lift (a : StrictMono r) : Ω → Ω :=
  e ∘ relabel H (actD b a) ∘ e.symm

theorem along (a : StrictMono r) (x : Y) :
    lift b e a (e x) = e (relabel H (actD b a) x) := by
  simp [lift]

theorem at_label (a : StrictMono r) (x : Ω) :
    lift b e a (label v b e x) = label v b e (r x) := by
  unfold label
  rw [Function.comp_apply,Function.comp_apply,along]
  exact congrArg e (Subtype.ext ((on_seed v (actD b a) _ (b x).property).trans
    (onD_apply b r x)))

end Whole
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.fixed_large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Whole.strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Whole.unchanged
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Whole.above
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Whole.cores
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Whole.onD_apply
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Whole.actD
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Whole.along
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Whole.at_label
