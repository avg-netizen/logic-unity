import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPasteFour

/-!
# The exact next cut, reach, triples and losses at the supremum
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

/-- The end of the four-point interval is both the first new cut and the first loss. -/
theorem UnitLoss.tower_next (u : UnitLoss reg T r) (s : NextCut D r) :
    NextCut (W r) (run reg (W r) 4) := by
  have K : Cut (W r) := (crestTowerSup_properties reg u s).1
  have V := s.lt.trans (crestTower_lt_sup reg r 0)
  refine ⟨K,(u.tower_loss_four reg s).cut_above reg K V (run_ge reg _ _),
    (run_strict reg (W r)) (show 0 < 4 by decide),?_⟩
  intro z l H
  have A := (u.tower_pin reg s).2.at_succ (run_cov reg _ 3)
  have B := H A (by simp) ⟨_,by simp,l⟩ (run reg (W r) 3) (by simp)
  exact le_of_not_gt fun m => (run_cov reg _ 3).2 B m

theorem UnitLoss.tower_range (u : UnitLoss reg T r) (s : NextCut D r) :
    Reach (W r) z ↔ W r ≤ z ∧ z ≤ run reg (W r) 4 := by
  have A : T ≤ W r := le_of_not_gt fun h =>
    (cov_step reg D).2 (s.lt.trans (crestTower_lt_sup reg r 0)) h
  refine ⟨fun H => ⟨H.1,le_of_not_gt fun h => ?_⟩,
    fun ⟨l,k⟩ => (u.tower_four reg s).trim l k⟩
  exact u.tower_loss_four reg s (H.2.mono A (run_ge reg _ _)
    (le_of_not_gt fun v => (cov_step reg _).2 h v))

theorem UnitLoss.tower_offset (u : UnitLoss reg T r) (s : NextCut D r) (n : ℕ) :
    UnitLoss reg T (run reg (W r) n) ↔ 4 ≤ n := by
  have t := u.tower_next reg s
  have v := s.lt.trans (crestTower_lt_sup reg r 0)
  constructor
  · intro p
    rcases Nat.eq_zero_or_pos n with h|h
    · subst n
      exact (p.inactive reg v (crestTowerSup_properties reg u s).2.2.2.2.1).elim
    have k : Cut (run reg (W r) n) := p.cut_above reg t.left v (run_ge reg _ n)
    exact (run_strict reg (W r)).le_iff_le.mp (t.least _
      ((run_strict reg (W r)) h) k)
  · intro e
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
    have N := (u.tower_loss_four reg s).steps reg j
    rwa [ImageCoreCrestBlockExact.run_add,Nat.add_comm] at N

theorem UnitLoss.tower_triples (u : UnitLoss reg T r) (s : NextCut D r) :
    Fact [W r,y,z] 1 ↔
      (y = run reg (W r) 1 ∧ z = run reg (W r) 2) ∨
      (y = run reg (W r) 3 ∧ z = run reg (W r) 4) := by
  obtain ⟨A,B⟩ := u.tower_pin reg s
  have t := u.tower_next reg s
  have N := (crestTowerSup_properties reg u s).2.2.2.2.2.2.2.2
  have X : W r ⋖ run reg (W r) 1 := run_cov reg _ 0
  have Y := run_cov reg (W r) 1
  have Z := run_cov reg (W r) 2
  constructor
  · intro h
    have low := (triple_shape h).1
    have high := t.right h (by simp) ⟨W r,by simp,t.lt⟩ y (by simp)
    have p := (Cut.sparse t.left).triple_covBy h
    rcases (show run reg (W r) 1 ≤ y from le_of_not_gt fun i => X.2 low i).eq_or_lt with e|e
    · subst y
      exact .inl ⟨rfl,le_antisymm (le_of_not_gt (p.2 Y.1)) (le_of_not_gt (Y.2 p.1))⟩
    rcases (show run reg (W r) 2 ≤ y from le_of_not_gt fun i => Y.2 e i).eq_or_lt with j|j
    · subst y
      exact (N (Pin.contact ⟨_,h⟩ le_rfl (A.at_succ Y))).elim
    have U := run_cov reg (W r) 3
    have l := le_antisymm (le_of_not_gt fun i => U.2 i high) (le_of_not_gt (Z.2 j))
    subst y
    exact .inr ⟨rfl,le_antisymm (le_of_not_gt (p.2 U.1)) (le_of_not_gt (U.2 p.1))⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  exacts [A.at_succ Y,B.at_succ (run_cov reg _ 3)]

theorem UnitLoss.tower_crest_bound (u : UnitLoss reg T r) (s : NextCut D r) :
    W r < crest reg (W r) ∧ crest reg (W r) ≤ P := by
  refine ⟨lt_crest reg _,crest_le (fun n => ?_)⟩
  have H := (u.tower_offset reg s (n+4)).mpr (by omega)
  exact ((run_strict reg (W r)) (show n < n+4 by omega)).trans
    (H.bound reg (after_D_countable reg))

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.tower_next
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.tower_range
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.tower_offset
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.tower_triples
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.tower_crest_bound
