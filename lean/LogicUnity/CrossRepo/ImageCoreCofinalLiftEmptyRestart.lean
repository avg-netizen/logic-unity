import LogicUnity.CrossRepo.ImageCoreCofinalLiftFirstCutRestart

/-!
# The exact reach of an active cut after an interval without triples

No triple beginning above b reaches a roof at most d. This
prevents every positive self-placement lowering the first
triple beginning at d while keeping b fixed.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


def EmptyBelow (d : Ω) := ∃ b < d, ∀ x, b < x → ∀ y z, z ≤ d → ¬ Fact [x,y,z] 1

theorem EmptyBelow.no_contact (v : EmptyBelow d) : ¬Contact d := by
  obtain ⟨b,bd,n⟩ := v
  intro h
  obtain ⟨x,y,t,k,_⟩ := h {b} (by simp [bd])
  exact n _ (k _ (by simp)) _ _ le_rfl t

theorem EmptyBelow.excludes {reg : Reg Ω} (v : EmptyBelow d) (h : Fact [x,y,z] 1) (dx : d ≤ x)
    (u : Local d (stepUp reg d) (stepUp reg z)) : False := by
  obtain ⟨b,bd,n⟩ := v
  obtain ⟨xy,yz⟩ := triple_shape h
  have bx := bd.trans_le dx
  have by' := bx.trans xy
  have bz := by'.trans yz
  have xz := xy.trans yz
  let F : Finset Ω := {b,x,y,z}
  have k := cov_step reg z
  have low (a) (i : a ∈ F) : a < stepUp reg z := by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at i
    rcases i with rfl|rfl|rfl|rfl
    exacts [bz.trans k.1,xz.trans k.1,yz.trans k.1,k.1]
  obtain ⟨f,t,w⟩ := u F low
  have p := t.2.2 [x,y,z] 1 (by simp [F]) h
  exact n _ ((t.2.1 b (by simp [F]) bd).symm.trans_lt
    (t.1 _ (by simp [F]) _ (by simp [F]) bx)) _ (f z)
    (le_of_not_gt fun e => (cov_step reg d).2 e (w _ (by simp [F]))) p

variable (reg : Reg Ω)

theorem empty_crest (r : Ω) : EmptyBelow (crest reg r) := by
  refine ⟨r,lt_crest reg r,?_⟩
  intro x l y z m t
  have xz := (triple_shape t).1.trans (triple_shape t).2
  obtain ⟨n,k⟩ := before_crest (xz.trans_le m)
  obtain ⟨_,e⟩ := run_limit reg l k
  exact no_triple_succ e y z t


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.EmptyBelow.excludes
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.empty_crest

