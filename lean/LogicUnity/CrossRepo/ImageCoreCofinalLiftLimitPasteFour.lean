import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPastePin

/-!
# The first unit loss at the limit is four steps after it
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

theorem UnitLoss.tower_single (u : UnitLoss reg T r) (s : NextCut D r)
    (h : r < x) (l : x < W r) (p : Pin x y) : y = run reg x 1 := by
  obtain ⟨j,i⟩ := before_crestTowerSup reg l
  have m : x < crestIter reg r (j+1) :=
    i.trans (crestTower_strictMono reg _ (Nat.lt_succ_self j))
  obtain ⟨k,_,b,c⟩ := mem_crestIter_block reg r j h.le m
  have e := b.eq_or_lt.resolve_right fun v => by
    rw [crestIter_succ] at c
    obtain ⟨n,H⟩ := before_crest c
    obtain ⟨a,t⟩ := run_limit reg v H
    exact p.no_prev _ t
  subst x
  cases k with
  | zero => exact (lt_irrefl _ h).elim
  | succ k =>
    obtain ⟨_,q⟩ := p
    exact ((crestIter_triple_unique reg u s k).mp q).1

theorem UnitLoss.tower_pin (u : UnitLoss reg T r) (s : NextCut D r) :
    Pin (W r) (run reg (W r) 1) ∧ Pin (W r) (run reg (W r) 3) := by
  obtain ⟨k,_,_,_,A,_,B,_,N⟩ := crestTowerSup_properties reg u s
  exact ⟨B,Cut.second_pin reg k N (u.tower_three reg s)⟩

theorem UnitLoss.tower_four (u : UnitLoss reg T r) (s : NextCut D r) :
    Reach (W r) (run reg (W r) 4) :=
  (u.tower_pin reg s).2.next_reach (run_cov reg _ 3)

/-- A copy lowering the limit must preserve two different pins with the same head.
Every possible image above the guarded starting point has at most one. -/
theorem UnitLoss.tower_loss_four (u : UnitLoss reg T r) (s : NextCut D r) :
    UnitLoss reg T (run reg (W r) 4) := by
  classical
  let w := W r
  let a := run reg w
  have rw' : r < w := crestTower_lt_sup reg r 0
  obtain ⟨G,L,I,H⟩ := u.guard reg
  let F := insert w (insert (a 1) (insert (a 2) (insert (a 3) (insert (a 4) G))))
  have Q : G ⊆ F := fun _ i => by simp [F,i]
  have m (j : ℕ) (h : j ≤ 4) : a j ∈ F := by
    interval_cases j <;> simp [F,a,run]
  have W' : w ∈ F := by simp [F]
  intro v
  obtain ⟨f,V,M⟩ := v F (by
    intro z i
    have c := (cov_step reg (a 4)).1
    simp only [F,Finset.mem_insert] at i
    rcases i with rfl|rfl|rfl|rfl|rfl|i
    exacts [(run_ge reg w 4).trans_lt c,
      ((run_strict reg w) (show 1 < 4 by decide)).trans c,
      ((run_strict reg w) (show 2 < 4 by decide)).trans c,
      (run_cov reg w 3).1.trans c,c,
      ((L _ i).trans_lt rw').trans ((run_ge reg w 4).trans_lt c)])
  have low := (H f (posCopy_mono_subset V Q)).trans_lt (V.1 _ (Q I) _ W' rw')
  have high : f w < w := lt_of_not_ge fun j =>
    (M _ (m 4 le_rfl)).not_ge (run_le_of_map reg (fun i k =>
      V.1 _ (m i k.le) _ (m (i+1) k) (run_cov reg w i).1) j)
  obtain ⟨p,q⟩ := u.tower_pin reg s
  have Y : Pin (f w) (f (a 1)) := ⟨f (a 2),V.2.2 [w,a 1,a 2] 1
    (by simp [F]) (p.at_succ (run_cov reg w 1))⟩
  have Z : Pin (f w) (f (a 3)) := ⟨f (a 4),V.2.2 [w,a 3,a 4] 1
    (by simp [F]) (q.at_succ (run_cov reg w 3))⟩
  exact (V.1 _ (m 1 (by decide)) _ (m 3 (by decide))
    ((run_strict reg w) (show 1 < 3 by decide))).ne
    ((u.tower_single reg s low high Y).trans (u.tower_single reg s low high Z).symm)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.tower_single
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.tower_pin
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.tower_four
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.tower_loss_four
