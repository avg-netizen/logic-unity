import LogicUnity.CrossRepo.JointPinsCardinalGapPlace

/-!
# One family of ground sets controls all the diagrams

The family depends on the original hull and language alone.
Every increasing sequence meeting the family at all its coordinates
supports direct evaluation, including the shift tests on the hull.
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

namespace Wide
open Direct Full.Thin
open JointPinsRoom.Blocks (floor col)
variable {n i j : ℕ} {ι : Type u} {c : Cardinal.{u}} {A : Set (Set Ω)}

variable {y : ℕ → IterUlt M} {r : ℕ → ℕ}

abbrev Trials (F : Set I) (ι : Type u) :=
  Tests F ⊕ (F × List ℕ) ⊕ (List F × ι)

theorem trial_bound (b : #F < gapSize M n) (d : #ι < gapSize M n) : #(Trials F ι) < gapSize M n := by
  haveI := infinite_base M
  let c := max (#Ω) (max (#F) (#ι))
  have o : #Ω < gapSize M n := (selector_bounds M).1.trans_le (gap_bounds M n).1
  have v : c < gapSize M n := max_lt o (max_lt b d)
  have m : ℵ₀ ≤ c := (aleph0_le_mk Ω).trans (le_max_left _ _)
  have u : #F ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have k : #ι ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have l : #(List F) ≤ c := (mk_list_le_max F).trans (max_le m u)
  have f : Cardinal.lift.{u} (#Fm) ≤ c :=
    (Cardinal.lift_le.mpr (Cardinal.mk_le_aleph0 (α:=Fm))).trans (by simpa using m)
  simp only [Trials,Tests,mk_sum,mk_prod,mk_list_eq_mk,mk_nat,lift_id,lift_uzero,lift_aleph0]
  exact (add_le_of_le m (add_le_of_le m (mul_le_of_le m l f)
    (mul_le_of_le m l (mul_le_of_le m l m))) (add_le_of_le m (mul_le_of_le m u m) (mul_le_of_le m l k))).trans_lt v

variable (R : ι → Extra Ω)

noncomputable def trial (H : Set I) : Trials H ι → Set (ℕ → Ω)
  | .inl (.inl (L,φ)) => fmTest φ (listed L)
  | .inl (.inr (L,K,m)) => rowTest m (listed L) (listed K)
  | .inr (.inl z) =>
    let a := JointPinsRoom.Blocks.read z.1.val z.2
    {t | val (shift M a a.strictMono z.1.val) t = val z.1.val (t ∘ a)} ∩
    {t | val (s z.2.length) t = t z.2.length}
  | .inr (.inr (L,i)) => Direct.check (R i) (listed L)

theorem valid (b : Trials H ι) : AE M (trial R H b) := by
  rcases b with ((⟨L,φ⟩|⟨L,K,m⟩)|z|⟨L,i⟩)
  · exact ae_fm _ _
  · exact ae_row _ _ _
  · exact (val_shift _ _).inter (val_seed _)
  exact extra_ae _ _

def Ready (H : Set I) (e : ℕ → I) :=
  ∀ z, AE M {t | fill e id t ∈ trial R H z}

theorem controls (b : #H < gapSize M n) (d : #ι < gapSize M n) :
    ∃ A : Set (Set Ω), #A < gapSize M n ∧ (∀ T ∈ A, T ∈ M.U) ∧
      ∀ e : ℕ → I, StrictMono e → (∀ j, ∀ T ∈ A, MemLift M T (e j)) → Ready R H e := by
  choose S u N w using fun z : Trials H ι => large_box (valid R z)
  refine ⟨Set.range S,mk_range_le.trans_lt (trial_bound b d),
    by rintro _ ⟨z,rfl⟩;exact u z,fun e m l z => ?_⟩
  have a (j) : AE M {t | fill e id t j ∈ S z} := by
    have g := lift_ae.mp (l j _ (Set.mem_range_self z))
    simpa only [fill,Full.Thin.read,ite_self,id_eq] using g
  have r := ae_first (N z) (fun j => {t | fill e id t j ∈ S z}) (fun j _ => a j)
  exact (r.inter (sorted m strictMono_id (N z))).mono fun _ v => w z _ v.1 v.2

end Wide
end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.trial_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.valid
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.controls
