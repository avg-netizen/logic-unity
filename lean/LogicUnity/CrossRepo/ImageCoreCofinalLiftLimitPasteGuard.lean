import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPasteBoundary
import LogicUnity.CrossRepo.ImageCoreCofinalLiftRootCompression

/-!
# Transfer a finite test from the next loss to the boundary
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y w : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
local notation "W" => crestTowerSup reg

variable (B : LossBoundary reg r d)
include B

theorem LossBoundary.step_bound : T ≤ d := le_of_not_gt fun h =>
  (cov_step reg D).2 (B.first.lt.trans B.start) h

theorem LossBoundary.link (R : Reach d q) (U : UnitLoss reg T q)
    (l : d ≤ x) (k : x ≤ q) :
    ∃ A : Finset Ω, (∀ a ∈ A, a ≤ q) ∧
      ∀ f, PosCopy T A f → r ≤ f d → f d < d → f x < d := by
  classical
  induction x using (show WellFounded ((· < ·) : Ω → Ω → Prop) from wellFounded_lt).induction with
  | h x ih =>
    rcases l.eq_or_lt with e|l
    · subst x
      exact ⟨∅,by simp,fun _ _ _ v => v⟩
    by_cases m : ∃ a b, d ≤ a ∧ Fact [a,b,x] 1
    · obtain ⟨a,b,j,V⟩ := m
      obtain ⟨ab,bx⟩ := triple_shape V
      obtain ⟨G,o,J⟩ := ih a (ab.trans bx) j ((ab.trans bx).le.trans k)
      let A := insert d (insert a (insert b (insert x G)))
      refine ⟨A,?_,?_⟩
      · intro z i
        simp only [A,Finset.mem_insert] at i
        rcases i with rfl|rfl|rfl|rfl|i
        exacts [R.1,(ab.trans bx).le.trans k,bx.le.trans k,k,o _ i]
      intro f K s h
      have p := J f (posCopy_mono_subset K (fun z i => by simp [A,i])) s h
      have w : r ≤ f a := j.eq_or_lt.elim (fun e => s.trans (congrArg f e).le)
        (fun v => s.trans (K.1 _ (by simp [A]) _ (by simp [A]) v).le)
      have Y : Fact [f a,f b,f x] 1 := K.2.2 [a,b,x] 1 (by simp [A]) V
      exact lt_of_not_ge fun m => B.clear _ _ _ w p m Y
    push Not at m
    have M := Cut.pin_of_empty_top reg (B.cut reg) l (R.trim l.le k) m
    have h := k.lt_of_ne fun e => by
      subst x
      exact U ((M.cover reg).2.mono (B.step_bound reg) R.1 le_rfl)
    have s := cov_step reg x
    refine ⟨{d,x,stepUp reg x},?_,?_⟩
    · intro z i
      simp only [Finset.mem_insert,Finset.mem_singleton] at i
      rcases i with rfl|rfl|rfl
      exacts [R.1,k,le_of_not_gt (s.2 h)]
    intro f K _ p
    have V : Fact [f d,f x,f (stepUp reg x)] 1 :=
      K.2.2 [d,x,stepUp reg x] 1 (by simp) (M.at_succ s)
    exact B.cut reg V (by simp) ⟨_,by simp,p⟩ _ (by simp)

/-- A finite diagram through the next loss forces the boundary to stay up. -/
theorem LossBoundary.guard (R : Reach d q) (U : UnitLoss reg T q) :
    ∃ A : Finset Ω, (∀ a ∈ A, a ≤ q) ∧ d ∈ A ∧ ∀ f, PosCopy T A f → d ≤ f d := by
  classical
  obtain ⟨G,o,H⟩ := B.link reg R U R.1 le_rfl
  obtain ⟨F,p,j,K⟩ := U.guard reg
  obtain ⟨b,w,v,L⟩ := B.supply r B.start
  obtain ⟨E,i,m,Z⟩ := L.guard reg
  let A := insert d (G ∪ (F ∪ E))
  refine ⟨A,?_,by simp [A],?_⟩
  · intro z h
    simp only [A,Finset.mem_insert,Finset.mem_union] at h
    rcases h with rfl|h|h|h
    exacts [R.1,o _ h,p _ h,(i _ h).trans (v.le.trans R.1)]
  intro f V
  have low := (Z f (posCopy_mono_subset V (fun _ t => by simp [A,t]))).trans_lt
    (V.1 _ (by simp [A,m]) _ (by simp [A]) v)
  have up := K f (posCopy_mono_subset V (fun _ t => by simp [A,t]))
  exact le_of_not_gt fun a => (H f (posCopy_mono_subset V (fun _ t => by simp [A,t]))
    (w.trans low).le a).not_ge (R.1.trans up)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LossBoundary.step_bound
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LossBoundary.link
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LossBoundary.guard
