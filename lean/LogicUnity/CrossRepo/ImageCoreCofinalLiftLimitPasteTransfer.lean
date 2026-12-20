import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPasteGuard

/-!
# Descent across an arbitrary gap between unit losses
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

/-- At a boundary all terminal tests above the old high interval descend through
the entire reached interval, including the next unit loss. -/
theorem LossBoundary.down (B : LossBoundary reg r d) (R : Reach d q) (U : UnitLoss reg T q)
    (base : DescendsTo D r z d) (l : d ≤ x) (k : x ≤ q) :
    DescendsTo D r z x ∧ PointDescent reg r z q x := by
  have Q := descendsTo_of_local (B.cut reg) B.start.le l (R.trim l k).2 base
  refine ⟨Q,?_⟩
  obtain ⟨A,o,I,J⟩ := B.guard reg R U
  refine ⟨insert x A,?_,?_⟩
  · intro a j
    exact (Finset.mem_insert.mp j).elim (fun e => e.le.trans k) (o a)
  intro f H M xs n g h
  have e := J f (posCopy_mono_subset H (Finset.subset_insert ..))
  have y : d ≤ f x := l.eq_or_lt.elim (fun t => e.trans (congrArg f t).le)
    (fun t => e.trans (H.1 _ (Finset.mem_insert_of_mem I) _ (Finset.mem_insert_self ..) t).le)
  have v := base _ y (M _ (Finset.mem_insert_self ..)).le xs n g h
  have t := R.trim l k
  have s : ∀ a ∈ xs.toFinset, a < d :=
    fun _ i => (g _ (List.mem_toFinset.mp i)).2.trans B.start
  have i : TerminalType xs.toFinset d xs n := ⟨fun _ j => List.mem_toFinset.mpr j,v⟩
  rw [← Cut.low_type (B.cut reg) s t l le_rfl] at i
  exact i.2

theorem LossBoundary.below (B : LossBoundary reg r d) (R : Reach d q)
    (U : UnitLoss reg T q) (l : d ≤ x) (k : x ≤ q) :
    UnitLoss reg T x ↔ x = q := by
  refine ⟨fun h => k.eq_or_lt.resolve_right fun p =>
    h (R.2.mono (B.step_bound reg) l (le_of_not_gt fun g => (cov_step reg _).2 p g)),
    fun e => e.symm ▸ U⟩

theorem LossBoundary.maximal (B : LossBoundary reg r d) (R : Reach d q)
    (U : UnitLoss reg T q) : Reach d x ↔ d ≤ x ∧ x ≤ q :=
  ⟨fun h => ⟨h.1,le_of_not_gt fun k => U (h.2.mono (B.step_bound reg) R.1
    (le_of_not_gt (fun i => (cov_step reg _).2 k i)))⟩,fun ⟨l,k⟩ => R.trim l k⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LossBoundary.down
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LossBoundary.below
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LossBoundary.maximal
