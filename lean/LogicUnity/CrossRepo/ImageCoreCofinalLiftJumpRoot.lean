import LogicUnity.CrossRepo.ImageCoreCofinalLiftStoppedStep
import LogicUnity.CrossRepo.ImageCoreJumpLowCutAndStoppedRoom

/-!
# Exact low cutoff and a strict escape barrier

The canonical low cutoff is always the root of the jump
threshold. Every escaping head below that threshold reaches
the threshold itself. The root and all points in its first
finite successor string are excluded as possible escaping
heads as well.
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


open ImageCoreReachMaxAndMinimalScreen ImageCoreJumpLowCutAndStoppedRoom
variable {reg : Reg Ω}
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
local notation "R" => reachRoot reg

theorem low_cut_eq (reg : Reg Ω) :
    jumpLowCut reg = reachRoot reg (jumpThreshold reg) := by
  by_cases s : Stopped (jumpThreshold reg)
  · rw [(stopped_iff_reachRoot_eq reg).mp s]
    apply jumpLowCut_eq_of_stopped_limit reg s
    intro r t
    by_contra! k
    exact stopped_jump_limit s _ ⟨t,fun _ i j => j.not_ge (k _ i)⟩
  exact jumpLowCut_eq_of_not_stopped reg s

theorem closed_before_jump (ad : a < D) (m : E a < J) : ClosedHead D a := by
  intro xs l i r
  by_cases s : Suitable (xs ++ [D]) l
  · have c := (Iio_leastPosCoreI_countable reg).mono
      (show Set.Iio (E a) ⊆ Set.Iio D from fun _ j => j.trans (reachMax_lt_D reg ad))
    have w := posNext_lt_D_of_lt_jumpThreshold reg m
    have k := (posNext_spec reg c).2.1
    obtain ⟨y,_,t,h⟩ := r.above w
    have u : Suitable (xs ++ [y]) l := ⟨by simpa using s.1,s.2⟩
    have safe : Safe a (E a) := safe_reachMax ad
    exact change (posCovers_mono_right w.le k) (posCovers_mono_right t.le k)
      safe i (safe i h u) h
  exact r.nonsuitable s

theorem escape_end (ad : a < D) (v : EscapeAt D a) : J ≤ E a :=
  le_of_not_gt (fun k => (escape_iff (leastPosCoreI_posCoreI reg) ad).mp v
    (closed_before_jump ad k))

theorem escape_jump (v : EscapeAt D a) (u : a ≤ J) (ad : a < D) : Reach a J :=
  (reach_reachMax reg ad).trim u (escape_end ad v)

theorem escape_root (v : EscapeAt D a) : R J < a := by
  have m := jumpLowCut_le_of_escapeAt reg v
  rw [low_cut_eq] at m
  exact m.lt_of_ne (fun h => stopped_no_escape (stopped_reachRoot reg _) D (h.symm ▸ v))

theorem escape_crest (v : EscapeAt D a) : crest reg (R J) ≤ a := by
  exact crest_le (run_below reg (escape_root v)
    (not_sparse_no_prev (fun s => sparse_no_escape s D v)))

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.low_cut_eq
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.closed_before_jump
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.escape_end
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.escape_jump
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.escape_crest
