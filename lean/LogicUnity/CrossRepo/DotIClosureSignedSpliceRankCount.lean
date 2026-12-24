
import LogicUnity.CrossRepo.DotIClosureSignedSpliceRankLoss
import Mathlib.SetTheory.Cardinal.Regular

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureLinked
open Filter Order Ordinal
open scoped Ordinal
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {q : Ω} {W : List Ω} {l : ℕ}

/-- The full (possibly transfinite) negative tree below a countable
roof has countable height. Actual answer labels, not arbitrary
branch indices, are bounded by the roof. -/
theorem BadTree.countable_height (T : BadTree q W l) (small : (Set.Iio q).Countable) :
    T.height< (ω₁ : Ordinal.{u}) := by
  induction T with
  | basic N =>
    rw [BadTree.height]
    exact Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one
  | @ask W l x s R ch ih =>
    have len : W.length=2*l := by have := s.1;simp at this;omega
    have sub : {y : Ω|Answer (BelowR Fact q) (W++[q]) l [x] [y]} ⊆ Set.Iio q :=
      fun _ A=>((answer_one_iff len).mp A).2.1
    haveI : Countable {y : Ω // Answer (BelowR Fact q) (W++[q]) l [x] [y]} := (small.mono sub).to_subtype
    rw [BadTree.height]
    exact Ordinal.iSup_lt_omega_one (fun y=>(Cardinal.isSuccLimit_omega 1).succ_lt (ih y.1 y.2))

theorem badCost_countable (small : (Set.Iio q).Countable) :
    badCost q W l<(ω₁ : Ordinal.{u}) := by
  classical
  by_cases H : Nonempty (BadTree q W l)
  · obtain ⟨T⟩:=H
    exact (badCost_le T).trans_lt (T.countable_height small)
  rw [badCost,dif_neg H]
  exact Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one

/-- One countable ordinal bounds EVERY native negative rank on
EVERY finite row of the countable signed stage. This is not just
a per-proof countability observation. -/
theorem stage_rank_bound (reg : Reg Ω) :
    ∃ K<(ω₁ : Ordinal.{u}),∀ q<stageOneI reg,∀ W : List Ω,
      (∀ x∈W,x<stageOneI reg)→∀ l,badCost q W l<K := by
  classical
  let I := Set.Iio (stageOneI reg)
  have small : (Set.Iio (stageOneI reg)).Countable :=
    (next_spec reg (Iio_botI_countable reg)).2.2.1
  haveI : Countable I := small.to_subtype
  let J := I × List I × ℕ
  let C (j : J) : Ordinal.{u} := succ (badCost j.1.1 (j.2.1.map Subtype.val) j.2.2)
  let K := ⨆ j,C j
  have B (j : J) : C j<(ω₁ : Ordinal.{u}) :=
    (Cardinal.isSuccLimit_omega 1).succ_lt (badCost_countable (small.mono (fun _ h=>h.trans j.1.2)))
  refine ⟨K,Ordinal.iSup_lt_omega_one B,?_⟩
  intro q qs W low l
  have lift : ∃ Z : List I,Z.map Subtype.val=W := by
    induction W with
    | nil=>exact ⟨[],rfl⟩
    | cons x W ih=>
      obtain ⟨Z,e⟩:=ih (fun _ h=>low _ (List.mem_cons.mpr (.inr h)))
      exact ⟨⟨x,low _ List.mem_cons_self⟩::Z,by simp [e]⟩
  obtain ⟨Z,e⟩:=lift
  let j : J := (⟨q,qs⟩,Z,l)
  have le : C j≤K := Ordinal.le_iSup _ j
  have step : badCost q W l<C j := by
    change badCost q W l < succ (badCost q (Z.map Subtype.val) l)
    rw [e]
    exact lt_succ _
  exact step.trans_le le

#print axioms BadTree.countable_height
#print axioms badCost_countable
#print axioms stage_rank_bound
end LogicUnity.CrossRepo.DotIClosureSignedSplice
