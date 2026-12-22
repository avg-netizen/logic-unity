import LogicUnity.CrossRepo.ImageCoreCrossingStops

/-!
# Reflected predecessors at every earlier positive least maximum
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

/-- Every earlier loss above a terminal head gives cofinally many
predecessor heads, with the same roof and the original head as pivot. -/
theorem loss_predecessor (U : UnitLoss reg O t)
    (h : Fact [a,b,z] 1) (at' : a < t) (tz : t < z) (pa : p < a) :
    ∃ r, p < r ∧ r < a ∧ Fact [r,a,t] 1 := by
  have C : Cut t := Cut.unit_after reg (cut_of_stopped (stopped_botI reg)) U (botI_le reg _)
  have bt := C h (by simp) ⟨_,by simp,at'⟩ b (by simp)
  have w : Fact [a,b,t] 1 :=
    Cut.descend reg (xs:=[a,b]) C le_rfl tz.le (by simp [at',bt]) h
  obtain ⟨A,k,i,j⟩ := U.guard reg
  let F := insert p (insert a (insert b A))
  have sa : A ⊆ F := fun _ m => by simp [F,m]
  have low (x) (l : x ∈ F) : x < z := by
    simp only [F,Finset.mem_insert] at l
    rcases l with rfl|rfl|rfl|l
    exacts [pa.trans (at'.trans tz),at'.trans tz,bt.trans tz,(k _ l).trans_lt tz]
  obtain ⟨ab,bz⟩ := triple_shape h
  obtain ⟨f,Q,e,_⟩ := (triple_iff ab bz).mp h _ (by simp [F]) low
  have r := (Q.2.1 _ (by simp [F]) pa).symm.trans_lt (Q.1 _ (by simp [F]) _ (by simp [F]) pa)
  have m := (Q.1 _ (by simp [F]) _ (by simp [F]) ab).trans_eq e
  have u := j f (posCopy_mono_param (botI_le reg _) (posCopy_mono_subset Q sa))
  have s := Q.2.2 [a,b,t] 1 (by simp [F,i]) w
  simp only [List.map_cons,List.map_nil,e] at s
  exact ⟨_,r,m,Cut.descend reg (xs:=[f a,a]) C le_rfl u (by simp [m.trans at',at']) s⟩

/-- Least admissible heads strictly rise along the losses even if
the nontrivial facts at those roofs are unrelated. -/
theorem loss_heads (h : Fact [a,b,z] 1) (pa : p < a) :
    ∃ X : Ω → Ω, ∀ t, a < t → t < z → UnitLoss reg O t →
      p < X t ∧ X t < a ∧ (∃ y, Fact [X t,y,t] 1) ∧
      ∀ v, t < v → v < z → UnitLoss reg O v → crest reg (X t) ≤ X v := by
  classical
  let A (t : Ω) := {x | p < x ∧ ∃ y, Fact [x,y,t] 1}
  let X (t : Ω) := if n : (A t).Nonempty then wellFounded_lt.min (A t) n else a
  have H (t) (l : a < t) (u : t < z) (V : UnitLoss reg O t) :
      X t ∈ A t ∧ X t < a ∧ ∀ x ∈ A t, X t ≤ x := by
    obtain ⟨r,j,k,w⟩ := loss_predecessor reg V h l u pa
    have i : r ∈ A t := ⟨j,_,w⟩
    have n : (A t).Nonempty := ⟨_,i⟩
    rw [show X t = _ from dif_pos n]
    exact ⟨wellFounded_lt.min_mem _ _,(wellFounded_lt.min_le i).trans_lt k,
      fun _ e => wellFounded_lt.min_le e⟩
  refine ⟨X,fun t l u V => ?_⟩
  obtain ⟨m,k,w⟩ := H _ l u V
  refine ⟨m.1,k,m.2,?_⟩
  intro v j g Z
  obtain ⟨⟨px,y,f⟩,i,_⟩ := H _ (l.trans j) g Z
  obtain ⟨r,o,d,b⟩ := loss_predecessor reg V f (i.trans l) j px
  have n := (w r ⟨o,_,b⟩).trans_lt d
  exact crest_le (run_below reg n (show Pin (X v) y from ⟨_,f⟩).no_prev)

#print axioms loss_predecessor
#print axioms loss_heads

end LogicUnity.CrossRepo.ImageCoreCofinalLift
