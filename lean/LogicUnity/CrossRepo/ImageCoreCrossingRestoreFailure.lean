import LogicUnity.CrossRepo.ImageCoreCrossingRestoreStage
import LogicUnity.CrossRepo.ImageCoreCofinalLiftDouble

/-!
# Forced displacement of a cut separates two kinds of obstruction
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

/-- On one fixed finite diagram a successful bounded copy has
to start outside the pin tree, or stretch one of the pinned edges. -/
def Stretched (a : Ω) (G : Finset Ω) (f : Ω → Ω) : Prop :=
  ∃ y ∈ G, ∃ z ∈ G, Pin a y ∧ y ⋖ z ∧ Fact [f a,f y,f z] 1 ∧ ¬f y ⋖ f z

theorem stretch_iff (i : a ∈ G) (k : Copy r G f) :
    Stretched a G f ↔ ¬KeepsSuccessors a G f := by
  constructor
  · rintro ⟨y,j,z,t,h,e,_,w⟩ v
    exact w (v y j z t h e)
  intro v
  unfold KeepsSuccessors at v
  push Not at v
  obtain ⟨y,j,z,t,h,e,w⟩ := v
  exact ⟨y,j,z,t,h,e,(k.2.2 [a,y,z] 1 (by simp [i,j,t])).mp (h.at_succ e),w⟩

theorem Stretched.many (v : Stretched a G f) (ab : a < f a)
    (k : RootChoice a (f a)) (s : x < f a) :
    ∃ r, a < r ∧ x < r ∧ r < f a ∧ Pin a r ∧ Sparse r ∧ Pin r (f a) := by
  obtain ⟨y,_,z,_,_,_,h,w⟩ := v
  have m : Double (f a) (f y) := ⟨_,h,w⟩
  obtain ⟨r,j,l,t,u⟩ := m.incoming (F:={a,x}) (by simp [ab,s])
  have ar := l a (by simp)
  exact ⟨r,ar,l x (by simp),j,(k.resolve_left ab.ne).tree u ar,t,u⟩

theorem Stretched.bound (v : Stretched a G f) (ab : a < f a)
    (k : RootChoice a (f a)) : crest reg a < f a := by
  obtain ⟨r,m,_,i,_,_,p⟩ := v.many ab k ab
  exact (crest_le (run_below reg m p.no_prev)).trans_lt i

structure StepBarrier (a b : Ω) (H : Finset Ω) : Prop where
  start : a ∈ H
  high : ∀ y ∈ H, a ≤ y
  obstacle : ∀ f, Copy O H f → (∀ y ∈ H, a ≤ f y ∧ f y < b) →
    a < f a ∧ (¬Pin a (f a) ∨ Stretched a H f)

theorem no_step_iff (c : Cut a) (v : PosCoreI a) (ab : a < b) :
    ¬Covers (stepUp reg a) b ↔ ∃ H, StepBarrier reg a b H := by
  rw [upper_step_iff reg c v ab]
  constructor
  · intro m
    unfold UpperStep at m
    push Not at m
    obtain ⟨H,i,k,u⟩ := m
    refine ⟨H,i,k,fun f t e => ?_⟩
    have w := u _ t e
    have l := (e _ i).1.lt_of_ne fun id => w (.inl id) (fun d j z n p y =>
      c.first.sparse.triple_covBy (by
        have h : Fact [f a,f d,f z] 1 := (t.2.2 [a,d,z] 1 (by simp [i,j,n])).mp (p.at_succ y)
        rw [← id] at h
        exact h))
    exact ⟨l,or_iff_not_imp_left.mpr fun q => (stretch_iff i t).mpr (w (.inr (of_not_not q)))⟩
  rintro ⟨H,h⟩ u
  obtain ⟨f,k,t,j,e⟩ := u H h.start h.high
  obtain ⟨l,n⟩ := h.obstacle f k t
  exact n.elim (fun w => w (j.resolve_left l.ne)) (fun w => (stretch_iff h.start k).mp w e)

theorem StepBarrier.start_moves (v : StepBarrier reg a S H) (k : Guarded reg a a) :
    ∃ t, a < t ∧ t < S ∧ (¬Pin a t ∨
      (crest reg a < t ∧ ∀ x < t, ∃ r, a < r ∧ x < r ∧ r < t ∧
        Pin a r ∧ Sparse r ∧ Pin r t)) := by
  obtain ⟨f,j,w⟩ := k.upper reg v.high
  obtain ⟨l,e⟩ := v.obstacle f j w
  refine ⟨_,l,(w _ v.start).2,or_iff_not_imp_left.mpr fun h => ?_⟩
  have u : RootChoice a (f a) := .inr (of_not_not h)
  have z := e.resolve_left h
  exact ⟨z.bound reg l u,fun _ v => z.many l u v⟩

#print axioms stretch_iff
#print axioms Stretched.many
#print axioms Stretched.bound
#print axioms no_step_iff
#print axioms StepBarrier.start_moves

end LogicUnity.CrossRepo.ImageCoreCofinalLift
