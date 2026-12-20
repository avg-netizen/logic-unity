import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitStarts

/-!
# Mixed discrepancies occur already at component starts

A mixed extra sign can only be a suitable row recurring under
arbitrary low positive tests. It appears cofinally even at
stopped points and is detected at the first label of its high
component.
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

open Filter ImageCoreReachMaxAndMinimalScreen
variable {U : Ultrafilter (Ω → Ω)}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "R" => reachRoot reg

theorem Coherent.lower_root (h : Coherent D U) (py : D ≤ y) (i : b < D) :
    ∀ᶠ f in U.toFilter, b < R (f y) ∧ R (f y) < D := by
  obtain ⟨p,pd,bp,s,_⟩ := stopped_successor reg i
  exact (h.above pd py).mono fun _ j =>
    ⟨bp.trans_le (stopped_root_after reg s j.1.le),(reachRoot_le reg _).trans_lt j.2⟩

theorem Coherent.at_root (h : Coherent D U) (py : D ≤ y) (v : ∀ z ∈ xs, z < D) :
    LimitFact U (xs ++ [y]) l ↔ ∀ᶠ f in U.toFilter, Fact (xs ++ [R (f y)]) l := by
  have k : ∀ᶠ f in U.toFilter, ∀ x ∈ xs.toFinset, x < R (f y) :=
    (eventually_all_finset xs.toFinset).mpr fun _ i =>
      (h.lower_root reg py (v _ (List.mem_toFinset.mp i))).mono fun _ j => j.1
  have e : ∀ᶠ f in U.toFilter, Fact ((xs ++ [y]).map f) l ↔ Fact (xs ++ [R (f y)]) l := by
    refine (k.and (h xs.toFinset)).mono ?_
    rintro f ⟨s,j,_⟩
    have eq : xs.map f = xs :=
      (List.map_congr_left (f:=f) (g:=id) (fun _ i =>
        j.2.1 _ (List.mem_toFinset.mpr i) (v _ i))).trans (List.map_id _)
    rw [List.map_append,List.map_singleton,eq]
    exact (separates_reached (stopped_reachRoot reg _) (reach_reachRoot reg (f y))).terminal
      (fun _ i => s _ (List.mem_toFinset.mpr i)) (reachRoot_le reg _) le_rfl le_rfl
      (reachRoot_le reg _)
  exact ⟨fun t => (e.and t).mono fun _ m => m.1.mp m.2,
    fun t => (e.and t).mono fun _ m => m.1.mpr m.2⟩

theorem Coherent.at_stopped (h : Coherent D U) (py : D ≤ y) (v : ∀ z ∈ xs, z < D)
    (t : LimitFact U (xs ++ [y]) l) (low : ∀ z ∈ F, z < D) (bd : b < D) :
    ∃ p, Stopped p ∧ Inside F b D p ∧ (∀ z ∈ F, z < p) ∧ Fact (xs ++ [p]) l := by
  have k : ∀ᶠ f in U.toFilter, ∀ x ∈ F, x < R (f y) :=
    (eventually_all_finset F).mpr fun _ i =>
      (h.lower_root reg py (low _ i)).mono fun _ j => j.1
  obtain ⟨f,j,r,w,q⟩ := (k.and ((h.lower_root reg py bd).and
    ((h.passes reg low (G:={y}) (by simpa using py) bd).and
      ((h.at_root reg py v).mp t)))).exists
  have s := stopped_reachRoot reg (f y)
  have m := reach_tests (d:=D) reg s le_rfl j (reach_reachRoot reg (f y))
  exact ⟨_,s,⟨r.1,r.2,m.mpr (w _ (Finset.mem_singleton_self _)).2.2⟩,j,q⟩

theorem Coherent.returns (h : Coherent D U) (py : D ≤ y) (v : ∀ z ∈ xs, z < D)
    (t : LimitFact U (xs ++ [y]) l) : Returns D xs l := by
  intro F low
  obtain ⟨p,_,w,j,k⟩ := h.at_stopped reg py v t low (botI_lt_leastPosCoreI reg)
  exact ⟨p,w.2.1,j,w.2.2,k⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.at_root
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.at_stopped
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.returns
