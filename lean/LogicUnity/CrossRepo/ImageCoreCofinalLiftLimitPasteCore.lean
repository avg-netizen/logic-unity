import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPasteSweep

/-!
# The next bound is a positive core unless a triple crosses a limit of losses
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

theorem LossLimit.cut (s : NextCut D r) (rd : r < d) (L : LossLimit reg d) : Cut d := by
  rintro xs l v n ⟨x,i,h⟩ y j
  obtain ⟨b,k,u,A⟩ := L _ (max_lt rd h)
  have p := (max_lt_iff.mp k).1
  have a := (max_lt_iff.mp k).2
  exact (A.cut_above reg s.right s.lt p.le v n ⟨x,i,a⟩ y j).trans u

theorem LossLimit.sweep (s : NextCut D r) (u : UnitLoss reg T r)
    (_rd : r < d) (L : LossLimit reg d) (N : NoLossCrossing reg r d) :
    ∀ z p, r ≤ p → p ≤ d → DescendsTo D r z p := by
  have K (z x) (h : r ≤ x) (m : x < d) :
      DescendsTo D r z x ∧ ∃ b < d, PointDescent reg r z b x := by
    obtain ⟨b,i,j,V⟩ := L _ m
    have E := u.sweep reg s (h.trans i.le) V (fun y w t => N y w (t.trans j)) z x h i.le
    exact ⟨E.1,b,j,E.2⟩
  intro z p x l
  rcases l.lt_or_eq with i|rfl
  · exact (K z p x i).1
  intro y g f xs n o h
  apply descend_step_of_pointDescent reg s x g f _ o h
  intro t i j
  obtain ⟨b,k,v⟩ := (K z t i j).2
  exact ⟨b,k.trans_le g,v⟩

theorem loss_limit_next : LossLimit reg P := by
  intro x h
  obtain ⟨r,v,A⟩ := loss_progress reg h
  exact ⟨_,v.trans_lt (run_cov reg r 0).1,A 1⟩

/-- Without a high triple crossing a limit of losses, fixing everything below
the next covering bound is possible on every finite set. -/
theorem UnitLoss.core_of_clear (u : UnitLoss reg T r) (s : NextCut D r)
    (N : NoLossCrossing reg r (stepUp reg P)) : PosCoreI P := by
  classical
  have t := cov_step reg P
  have l := u.bound reg (after_D_countable reg)
  have L := loss_limit_next reg
  have Q := L.sweep reg s u l (fun x h i => N x h (i.trans t.1))
  have B : LossBoundary reg r P := ⟨s,l,L,N P l t.1 L,fun z p x g => Q z p x g.le⟩
  intro F
  let G := insert P F
  have m : G.Nonempty := Finset.insert_nonempty _ _
  have k := cov_step reg (G.max' m)
  have i := (G.le_max' _ (Finset.mem_insert_self ..)).trans_lt k.1
  exact (B.upgrade reg i.le (Local.of_covers
    (posNext_spec reg (after_D_countable reg)).2.1)).2 F
    (fun _ j => (G.le_max' _ (Finset.mem_insert_of_mem j)).trans_lt k.1)

structure FirstLossCrossing (r d : Ω) : Prop where
  first : NextCut D r
  unit : UnitLoss reg T r
  past : r < d
  upper : d ≤ P
  supply : LossLimit reg d
  prior : NoLossCrossing reg r d
  hit : ∃ x y z, r ≤ x ∧ x < d ∧ d ≤ z ∧ Fact [x,y,z] 1

theorem UnitLoss.first_crossing (u : UnitLoss reg T r) (s : NextCut D r)
    (H : ¬ PosCoreI P) : ∃ d, FirstLossCrossing reg r d := by
  let A := {d | r < d ∧ d ≤ P ∧ LossLimit reg d ∧
    ∃ x y z, r ≤ x ∧ x < d ∧ d ≤ z ∧ Fact [x,y,z] 1}
  have h : A.Nonempty := by
    by_contra V
    apply H (u.core_of_clear reg s ?_)
    intro d k l L x y z a b c m
    have dP := le_of_not_gt fun g => (cov_step reg _).2 g l
    have i : d ∈ A := ⟨k,dP,L,x,y,z,a,b,c,m⟩
    exact V ⟨d,i⟩
  let d := wellFounded_lt.min A h
  have J : d ∈ A := wellFounded_lt.min_mem A h
  refine ⟨d,s,u,J.1,J.2.1,J.2.2.1,?_,J.2.2.2⟩
  intro w k l L x y z a b c m
  exact l.not_ge (wellFounded_lt.min_le (s:=A)
    (show w ∈ A from ⟨k,l.le.trans J.2.1,L,x,y,z,a,b,c,m⟩))

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LossLimit.cut
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LossLimit.sweep
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.loss_limit_next
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.core_of_clear
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.first_crossing
