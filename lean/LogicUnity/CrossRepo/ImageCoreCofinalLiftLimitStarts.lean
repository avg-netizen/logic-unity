import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitSeparation

/-!
# Separation on each high component

The least positive core starts a new component in every
coherent positive limit. When the high signs are exact, every
high component starts at a genuine signed separation through
all of its own labels.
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

open Filter
variable {U : Ultrafilter (Ω → Ω)}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "R" => reachRoot reg

theorem Coherent.initial (h : Coherent D U) : Initial reg U D := by
  intro x xd u
  obtain ⟨p,pd,xp,s,_⟩ := stopped_successor reg xd
  obtain ⟨f,k,j,v⟩ := ((h {x}).and ((h.above pd le_rfl).and u)).exists
  have t := stopped_root_after reg s j.1.le
  rw [← v] at t
  exact xp.not_ge ((t.trans (reachRoot_le reg _)).trans_eq (k.1.2.1 x (by simp) xd))

theorem Coherent.base (h : Coherent D U) (dy : D ≤ y) :
    ∃ p, D ≤ p ∧ p ≤ y ∧ Initial reg U p ∧ SameComponent reg U p y := by
  obtain ⟨p,j,s,v⟩ := initial_exists reg U y
  exact ⟨p,le_of_not_gt (fun l => h.initial reg _ l (v.convex reg h l.le dy)),j,s,v⟩

theorem Initial.to_base (s : Initial reg U p) (h : Coherent D U) (dp : D ≤ p)
    (e : ExactHigh D U) (t : SameComponent reg U p y) (py : p ≤ y)
    (low : ∀ z ∈ xs, z < p) : Fact (xs ++ [y]) l ↔ Fact (xs ++ [p]) l := by
  by_cases a : ∀ z ∈ xs, D ≤ z
  · have exact_at {x} (i : D ≤ x) : Fact (xs ++ [x]) l ↔ LimitFact U (xs ++ [x]) l := by
      refine ⟨h.includes,e _ _ ?_⟩
      intro z j
      exact (List.mem_append.mp j).elim (a _) (fun m => i.trans_eq (List.mem_singleton.mp m).symm)
    rw [exact_at (dp.trans py),exact_at dp]
    exact s.terminal reg h t low
  push Not at a
  obtain ⟨z,i,j⟩ := a
  by_cases b : ∀ z ∈ xs, z < D
  · exact (separates_D reg).terminal b (dp.trans py) trivial dp trivial
  have short {x} (v : Fact (xs ++ [x]) l) : (xs ++ [x]).length < l + 2 := by
    by_contra! n
    have r := (separates_D reg).below (fun _ _ => trivial) v n
      ⟨_,List.mem_append_left _ i,j⟩
    rw [List.dropLast_concat] at r
    exact b r
  exact ⟨fun v => (fact_iff_shape_of_len_lt (by simpa using short v)).mpr
    (shape_smaller (fact_shape v) low), fun v =>
    (fact_iff_shape_of_len_lt (by simpa using short v)).mpr
      (shape_smaller (fact_shape v) (fun _ m => (low _ m).trans_le py))⟩

theorem Initial.separates (s : Initial reg U p) (h : Coherent D U) (dp : D ≤ p)
    (e : ExactHigh D U) (t : SameComponent reg U p q) : Separates p (Set.Iic q) := by
  refine ⟨fun _ => s.cut reg h,?_⟩
  intro xs l low y z py yq pz zq
  exact (s.to_base reg h dp e (t.convex reg h py yq) py low).trans
    (s.to_base reg h dp e (t.convex reg h pz zq) pz low).symm

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.initial
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.base
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Initial.separates

