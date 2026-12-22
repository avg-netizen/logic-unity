import LogicUnity.CrossRepo.ImageCoreCrossingFullStep

/-!
# Two exact obstruction statements for the full signed stage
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

/-- All signs in the matrix are taken strictly below the stage. -/
def InteriorObstruction : Prop :=
  ∃ p xs l x q b Y B, ReplyMatrix reg S p xs l x q b Y B

/-- A single support defeats every attempted repair. One row
on it witnesses the additional array condition for every size.
The universal quantifier over repairs is essential. -/
def LastObstruction : Prop :=
  ∃ a b F c, ∃ up : Bool, ∃ xs l,
    LastCut a S ∧ a ≤ b ∧ b < S ∧ Covers b S ∧
    b ∈ F ∧ (∀ y ∈ F, a ≤ y) ∧ ¬ Repair reg b F ∧
    b < c ∧ c < S ∧ (if up then c = stepUp reg b else a < b ∧ ∀ z, ¬z ⋖ b) ∧
    SplitRow F b c xs l ∧ RowArrays reg a b c F xs l up ∧ (b = a → EdgeArrays reg a)

theorem DeniedStep.no_repair (v : DeniedStep reg a b F) : ¬Repair reg b F := by
  rintro ⟨_,l,k,_,f,w,s,t⟩
  obtain ⟨_,_,r,h⟩ := v.error reg l k f w s
  exact t _ _ r h

theorem LastCut.obstruction (s : LastCut a S) (n : S < K) : LastObstruction reg := by
  obtain ⟨b,i,l,w,h⟩ := s.least_step reg n
  obtain ⟨F,c,u,xs,m,t,j,z,e,r,k⟩ := s.step_arrays reg i l w h
  exact ⟨_,_,_,_,_,_,_,s,i,l,w,t.1,t.2.1,t.no_repair reg,j,z,e,r,k,fun eq =>
    s.edge_arrays reg (eq ▸ h)⟩

theorem LastObstruction.gap (v : LastObstruction reg) : S < K := by
  obtain ⟨a,b,F,_,_,_,_,s,i,k,w,m,l,n,_⟩ := v
  exact (stageOneI_le_leastCoreI reg).lt_of_ne fun e =>
    n ((s.all_steps reg).mp e b i k w F m l)

theorem LastObstruction.finite (v : LastObstruction reg) :
    ∃ F, ∀ f, Copy S F f → ∃ x ∈ F, S ≤ f x := by
  obtain ⟨a,b,F,_,_,_,_,s,i,k,w,m,l,n,_⟩ := v
  refine ⟨F,fun f t => ?_⟩
  by_contra! low
  have p := (cov_step reg b).1
  have q := (le_of_not_gt fun x => (cov_step reg b).2 k x).lt_of_ne
    (fun e => stageOneI_not_covBy reg (e ▸ cov_step reg b))
  apply n
  refine ⟨_,p,q,f,copy_param t k.le,low,fun y o e => ?_,fun xs z u v => v ?_⟩
  · exact le_of_not_gt fun x => (cov_step reg b).2
      ((t.2.1 _ m k).symm.trans_lt (t.1 _ m _ o (p.trans_le e))) x
  have eq : xs.map (spliceAt (stepUp reg b) id f) = xs.map f := by
    apply List.map_congr_left
    intro x o
    unfold spliceAt
    split
    next e => exact (t.2.1 _ (u.mem _ o) (e.trans q)).symm
    rfl
  rw [eq]
  exact t.2.2 xs z u.mem

theorem signed_gap_exact : S < K ↔ InteriorObstruction reg ∨ LastObstruction reg := by
  constructor
  · intro n
    rcases stages_cases reg with ⟨c,_⟩ | ⟨_,s,_⟩
    · obtain ⟨_,_,_,_,w⟩ := (c.matrix_iff reg).mp n
      obtain ⟨_,_,_,_,_,j⟩ := w _ (botI_lt_stageOneI reg)
      exact Or.inl ⟨_,_,_,_,_,_,_,_,j⟩
    exact Or.inr (s.obstruction reg n)
  rintro (⟨_,_,_,_,_,_,_,_,m⟩ | h)
  · exact m.gap reg
  exact h.gap reg

#print axioms DeniedStep.no_repair
#print axioms LastCut.obstruction
#print axioms LastObstruction.gap
#print axioms LastObstruction.finite
#print axioms signed_gap_exact

end LogicUnity.CrossRepo.ImageCoreCofinalLift
