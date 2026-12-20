import LogicUnity.CrossRepo.ImageCoreCofinalLiftBlockRestart

/-!
# Locating the first parameter where signed copying fails

The least positive core is globally separating. If it lies before
the first signed stage, all of its low parameters can therefore be
fixed at once.  In the other direction, a failure before the least
positive core needs an actual sign change across the boundary of
the component containing the first parameter that cannot be fixed.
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


open ImageCoreReachMaxAndMinimalScreen
variable {reg : Reg Ω}
local notation "S" => stageOneI reg
local notation "D" => leastPosCoreI reg
local notation "C" => leastCoreI reg
local notation "E" => reachMax reg
local notation "B" => reachBound reg
local notation "R" => reachRoot reg

theorem separates_D (reg : Reg Ω) : Separates (leastPosCoreI reg) Set.univ := by
  have s := (least_blocks reg).stopped reg
  refine ⟨fun _ h n v => Stopped.below s h n v,?_⟩
  intro xs l low y z u _ w _
  have k : Reach (leastPosCoreI reg) (max y z) := ⟨u.trans (le_max_left _ _),
    Local.of_covers (leastPosCoreI_posCoreI reg)⟩
  exact (separates_reached s k).terminal low u (le_max_left _ _) w (le_max_right _ _)

theorem cover_D_of_lt (v : D < S) : Covers D S := (separates_D reg).covers v

theorem component_below_stage (v : a < D) (t : a < S) : B a < S := by
  have low : E a < S := lt_of_not_ge (fun e => v.not_ge (reach_stage_lower t
    ((reach_reachMax reg v).trim t.le e)))
  have step := reachMax_covBy_reachBound reg v
  exact (le_of_not_gt (fun e => step.2 low e)).lt_of_ne
    (fun h => stageOneI_not_covBy reg (h ▸ step))

theorem Flip.beyond (v : Flip a (B a)) (s : Stopped a) (u : a < D) :
    ∃ x y z, a < x ∧ y ≤ E a ∧ E a < z ∧ Beyond reg x y z := by
  obtain ⟨xs,l,z,p,low,b,d,t,w⟩ := v
  have edge := reachMax_covBy_reachBound reg u
  have n : l+2 ≤ (xs ++ [z]).length := by
    by_contra! e
    exact w ((fact_iff_shape_of_len_lt (by simpa using e)).mpr
      (shape_smaller (fact_shape t) (fun _ i => (low _ i).2.trans_le d)))
  have len : l < xs.length := by simp only [List.length_append,List.length_singleton] at n;omega
  have k := pivot_triple t n (c:=z) List.getLast?_concat
  rw [List.getElem_append_left (by omega),List.getElem_append_left len] at k
  have h := low _ (List.getElem_mem (l:=xs) (n:=0) (by omega))
  have y := low _ (List.getElem_mem len)
  have ye : xs[l] ≤ E a := le_of_not_gt (fun i => edge.2 i y.2)
  have xe := (triple_shape k).1.le.trans ye
  have ez := edge.1.trans_le b
  have m : Beyond reg (xs[0]'(by omega)) xs[l] z :=
    ⟨xe.trans_lt (reachMax_lt_D reg u),k,(reachMax_laminar reg u h.1 xe).trans_lt ez⟩
  exact ⟨_,_,_,h.1.lt_of_ne (fun e => m.wide.not_sparse (e ▸ sparse_of_stopped s)),ye,ez,m⟩

def ParameterGap (b q : Ω) : Prop :=
  q < b ∧ Covers q b ∧ ∃ p, q ⋖ p ∧ p < b ∧ ¬Covers p b

theorem ParameterGap.block (v : ParameterGap S q) (u : q < D) :
    S ≤ D ∧ B (R q) < S ∧ Covers (R q) S ∧ ¬Covers (B (R q)) S ∧
      Flip (R q) (B (R q)) := by
  obtain ⟨qs,k,p,j,_,w⟩ := v
  have le : S ≤ D := le_of_not_gt (fun e => w ((cover_D_of_lt e).mono_left
    (le_of_not_gt (fun r => j.2 u r))))
  have s := stopped_reachRoot reg q
  have a := reachRoot_lt_D reg u
  have t := component_below_stage a ((reachRoot_le reg q).trans_lt qs)
  have b := k.mono_left (reachRoot_le reg q)
  have no : ¬Covers (B (R q)) S := fun h =>
    w (h.mono_left (le_of_not_gt (fun r => j.2 (lt_reachBound_reachRoot reg u) r)))
  exact ⟨le,t,b,no,of_not_not (fun e => no (block_restart s a b t.le e))⟩

theorem parameter_gap (v : S < C) : ∃ q, ParameterGap S q := by
  obtain ⟨q,p,k,j,u,v,_⟩ := exists_least_failing_param_covBy_of_stageOneI_lt_leastCoreI reg v
  exact ⟨q,k.1.trans j,u,p,k,j,v⟩

theorem stopped_parameter_gap (v : S < C) (le : S ≤ D) :
    ∃ q, ParameterGap S q ∧ Flip (R q) (B (R q)) ∧
      ∃ x y z, R q < x ∧ y ≤ E (R q) ∧ E (R q) < z ∧ Beyond reg x y z := by
  obtain ⟨q,t⟩ := parameter_gap v
  have u := t.1.trans_le le
  have h := (t.block u).2.2.2.2
  exact ⟨q,t,h,h.beyond (stopped_reachRoot reg _) (reachRoot_lt_D reg u)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cover_D_of_lt
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ParameterGap.block
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.stopped_parameter_gap
