import LogicUnity.CrossRepo.ImageCoreCrossingForcedStart

/-!
# The least threshold yields reach to the entire signed stage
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

include reg in
theorem reaches_stage (b : a ≤ S)
    (w : ∀ t, a ≤ t → t < S → Reach a (stepUp reg t)) : Reach a S := by
  refine ⟨b,?_⟩
  rcases b.eq_or_lt with k|k
  · rw [← k]
    exact (reach_refl _).2
  intro F l
  let H := insert a F
  have n : H.Nonempty := Finset.insert_nonempty ..
  have h : H.max' n < S := (Finset.mem_insert.mp (H.max'_mem n)).elim
    (fun e => e.trans_lt k) (l _)
  apply (w _ (H.le_max' _ (Finset.mem_insert_self ..)) h).2 F
  exact fun _ i => (H.le_max' _ (Finset.mem_insert_of_mem i)).trans_lt (cov_step reg _).1

theorem LastCut.floor_limit (v : LastCut a S) (w : StartFloor reg a b)
    (lim : ∀ x, ¬x ⋖ b) : Reach b S := by
  apply reaches_stage reg (w.le_stage reg)
  intro t l k
  refine reach_of_heads (w.above reg (v.guard reg)) (l.trans (cov_step reg _).1.le) ?_
  intro x u
  obtain ⟨y,i,j⟩ := (not_preceded_iff b).mp lim _ u
  obtain ⟨f,_,_,m,e,p⟩ := v.start_path reg w j l k ∅
  exact ⟨f a,i.trans_le m,e,p.past reg (e.trans_le l)⟩

theorem LastCut.floor_predecessor (v : LastCut a S) (w : StartFloor reg a b)
    (e : p ⋖ b) (bs : b < S) : Reach p S := by
  apply reaches_stage reg (e.1.trans bs).le
  intro t pt k
  have h := le_max_right t b
  obtain ⟨f,_,_,m,u,j⟩ := v.start_path reg w e.1 h (max_lt k bs) ∅
  have pe := m.eq_of_not_lt (fun t => e.2 t u)
  rw [pe]
  have z := j.past reg (u.trans_le h)
  exact z.trim (pe.ge.trans (pt.trans (cov_step reg _).1.le)) (le_of_not_gt fun r =>
    (cov_step reg t).2 ((le_max_left t b).trans_lt (cov_step reg _).1) r)

/-- As soon as the threshold is internal, the starts can themselves
be required to reach the entire signed stage, uniformly in the diagram. -/
theorem LastCut.floor_reach (v : LastCut a S) (w : StartFloor reg a b)
    (bs : b < S) (k : x < b) (F : Finset Ω) :
    ∃ f, Copy O F f ∧ (∀ z ∈ F, f z < S) ∧ x ≤ f a ∧ f a < b ∧ Reach (f a) S := by
  by_cases lim : ∀ p, ¬p ⋖ b
  · obtain ⟨f,j,m,t,u,h⟩ := v.start_path reg w k le_rfl bs F
    exact ⟨f,j,m,t,u,h.reach.trans (v.floor_limit reg w lim)⟩
  push Not at lim
  obtain ⟨p,e⟩ := lim
  obtain ⟨f,j,m,t,u⟩ := w.place reg e.1 F
  have id := t.eq_of_not_lt (fun z => e.2 z u)
  have xp := le_of_not_gt (fun z => e.2 z k)
  exact ⟨f,j,m,xp.trans t,u,id ▸ v.floor_predecessor reg w e bs⟩

#print axioms reaches_stage
#print axioms LastCut.floor_limit
#print axioms LastCut.floor_predecessor
#print axioms LastCut.floor_reach

end LogicUnity.CrossRepo.ImageCoreCofinalLift
