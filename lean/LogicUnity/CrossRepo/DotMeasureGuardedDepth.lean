import LogicUnity.CrossRepo.RoadmapAudit3
import LogicUnity.CrossRepo.CoiterateSmallMeasures

namespace LogicUnity.CrossRepo.DotMeasureGuardedDepth
open Classical
open Ordinal
open scoped Ordinal Cardinal
open SubtleOmega TriplesMeasureSeeds MeasureDependentMitchell
open CoiterateSmallMeasures RnKunenCoiterationFodor

universe v
variable {Ω : Type v} [LinearOrder Ω]

/-- Only the fence atom mentions earlier seeds; D n remains canonical. -/
def fence {k : ℕ} (xs : Fin k→Ω) : Set Ω := {x | ∀ i, xs i<x}

def depthEnv {k : ℕ} (xs : Fin k→Ω) : ℕ ⊕ Unit → Set Ω
  | .inl n => D n
  | .inr _ => fence xs

def guarded (μ : Type) (n : ℕ) : TestExpr (ℕ⊕Unit) μ :=
  .inter (.atom (.inl n)) (.atom (.inr ()))

def family {μ : Type} (env : μ→DepMeasureName Ω) : SmallPredFamily.{0,v} Ω where
  Carrier := fun _ => TestExpr (ℕ⊕Unit) μ
  eval := fun e xs => evalExpr (depthEnv xs) env e
  compl := TestExpr.neg
  eval_compl := fun _ _=>rfl

@[simp] theorem eval_guarded {μ : Type} (env : μ→DepMeasureName Ω) {k : ℕ}
    (xs : Fin k→Ω) (n : ℕ) :
    (family env).eval (guarded μ n) xs = D n ∩ fence xs := rfl

theorem fence_mem {k : ℕ} (U : NormalMeasure Ω) (xs : Fin k→Ω) : fence xs∈U.U := by
  have H : (⋂ i ∈ (Finset.univ : Finset (Fin k)),Set.Ioi (xs i))∈U.U :=
    (Filter.biInter_finset_mem _).2 fun i _=>U.tail (xs i)
  exact Filter.mem_of_superset H (fun z hz i=>Set.mem_iInter₂.mp hz i (Finset.mem_univ _))

theorem guard_mem_iff {k : ℕ} (U : NormalMeasure Ω) (xs : Fin k→Ω) (n : ℕ) :
    D n ∩ fence xs ∈ U.U ↔ depth n U := by
  rw [←finite_depth n U]
  exact ⟨fun h=>Filter.mem_of_superset h Set.inter_subset_left,
    fun h=>U.U.inter_mem h (fence_mem U xs)⟩

/-- Genuine parameter dependence even though the positive-tail test is
invariant in measure. -/
theorem guard_uses_support {μ : Type} (env : μ→DepMeasureName Ω) {a b : Ω}
    (ab : a<b) :
    b ∈ (family env).eval (guarded μ 0) (fun _ : Fin 1=>a) ∧
    b ∉ (family env).eval (guarded μ 0) (fun _ : Fin 1=>b) := by
  simp [fence,D,ab]

variable {θ : Cardinal.{0}} {μ : Type}

def atSupport (env : μ→DepMeasureName Ω) (n : ℕ) {α : Pt θ}
    (s : Finset (Pt θ)) (h : ∀ a∈s,a<α) : StagePred (family env) α :=
  ⟨s,h,guarded μ n⟩

theorem stageDepth {env : μ→DepMeasureName Ω} (U : NormalMeasure Ω) (n : ℕ)
    {α : Pt θ} (s : Finset (Pt θ)) (h : ∀ a∈s,a<α) :
    stageMeasure U α (atSupport env n s h) ↔ depth n U := by
  unfold stageMeasure
  by_cases d : depth n U
  · have E : {xs : Fin s.card→Ω |
            (family env).eval (guarded μ n) xs∈U.U}=Set.univ := by
      ext xs; simp [guard_mem_iff,d]
    change prodMem U s.card {xs : Fin s.card→Ω | (family env).eval (guarded μ n) xs∈U.U} ↔ depth n U
    rw [E]
    exact iff_of_true (prodMem_univ U _) d
  · have E : {xs : Fin s.card→Ω |
            (family env).eval (guarded μ n) xs∈U.U}=∅ := by
      ext xs; simp [guard_mem_iff,d]
    change prodMem U s.card {xs : Fin s.card→Ω | (family env).eval (guarded μ n) xs∈U.U} ↔ depth n U
    rw [E]
    exact iff_of_false (prodMem_empty U _) d

theorem memStage_after_support {F : SmallPredFamily.{0,v} Ω}
    (U : NormalMeasure Ω) {α ξ : Pt θ} (hξ : ξ<α) (x : StagePred F α)
    (after : ∀ j∈x.supp,j<ξ) : memStage U α x ξ ↔ stageMeasure U α x := by
  unfold memStage stageMeasure
  rw [if_pos hξ]
  exact insert_strict_above_eval after (F.eval x.code) U

theorem guard_not_before_support {env : μ→DepMeasureName Ω} (U : NormalMeasure Ω)
    {α ξ : Pt θ} (n : ℕ) (s : Finset (Pt θ)) (h : ∀ a∈s,a<α)
    {σ : Pt θ} (S : σ∈s) (ξσ : ξ≤σ) : ¬memStage U α (atSupport env n s h) ξ := by
  intro H
  by_cases xa : ξ<α
  · unfold memStage at H
    rw [if_pos xa] at H
    let e := s.orderIsoOfFin rfl
    let j := e.symm ⟨σ,S⟩
    have ij : insertIdx s ξ ≤ insertEmb s ξ j := by
      let i := (insert ξ s).orderIsoOfFin rfl
      change i.symm ⟨ξ,Finset.mem_insert_self _ _⟩ ≤ i.symm
        ⟨(e j).1,Finset.mem_insert_of_mem (e j).2⟩
      apply i.symm.monotone
      change ξ≤(e j).1
      simpa [j] using ξσ
    have bad : prodMem U (insert ξ s).card (∅ : Set (Fin (insert ξ s).card→Ω)) := by
      apply prodMem_mono U _ (prodMem_inter U H (prodMem_strictMono U _))
      intro ys ⟨ysg,mono⟩
      have tail : ((ys∘insertEmb s ξ) j)<ys (insertIdx s ξ) := ysg.2 j
      exact (tail.not_ge (mono.monotone ij)).elim
    exact prodMem_empty U _ bad
  · exact (memStage_of_le U (le_of_not_gt xa) _) H

/-- Exact supported seed evaluation, not just stage measure invariance. -/
theorem guarded_seed_iff {env : μ→DepMeasureName Ω} (U : NormalMeasure Ω)
    {α ξ : Pt θ} (n : ℕ) (s : Finset (Pt θ)) (h : ∀ a∈s,a<α) :
    memStage U α (atSupport env n s h) ξ ↔
      ξ<α ∧ (∀ j∈s,j<ξ) ∧ depth n U := by
  by_cases xa : ξ<α
  · by_cases after : ∀ j∈s,j<ξ
    · exact (memStage_after_support U xa _ after).trans
        ((stageDepth U n s h).trans ⟨fun d=>⟨xa,after,d⟩,fun H=>H.2.2⟩)
    · push Not at after
      obtain ⟨σ,S,ξσ⟩ := after
      exact iff_of_false (guard_not_before_support U n s h S ξσ)
        (fun H=>ξσ.not_gt (H.2.1 σ S))
  · exact iff_of_false (memStage_of_le U (le_of_not_gt xa) _) (fun H=>xa H.1)

theorem guarded_stage_transport {env : μ→DepMeasureName Ω} (U : NormalMeasure Ω)
    {α β ξ : Pt θ} (ab : α≤β) (x : ξ<α) (n : ℕ) (s : Finset (Pt θ)) (h : ∀ j∈s,j<α) :
    memStage U β (StagePred.emb ab (atSupport env n s h)) ξ ↔
      memStage U α (atSupport env n s h) ξ := by
  change memStage U β (atSupport env n s (fun j hj=>(h j hj).trans_le ab)) ξ ↔ _
  rw [guarded_seed_iff,guarded_seed_iff]
  simp [x,x.trans_le ab]

#print axioms stageDepth
#print axioms guarded_seed_iff
#print axioms guarded_stage_transport
end LogicUnity.CrossRepo.DotMeasureGuardedDepth
