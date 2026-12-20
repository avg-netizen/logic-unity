import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitClasses

/-!
# Separation at the first label of a limit component

No proper entries of a nontrivial limit fact cross this label.
It is therefore a cut for the original facts as well. Terminal
signs on earlier parameters are constant throughout the class.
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

theorem Initial.limit_cut (s : Initial reg U p) (h : Coherent d U)
    (v : LimitFact U zs l) (n : l+2 ≤ zs.length) (low : ∃ x ∈ zs, x < p) :
    ∀ y ∈ zs.dropLast, y < p := by
  obtain ⟨x,i,xp⟩ := low
  intro y j
  by_contra! e
  have t := s.below reg h xp (component_refl reg)
  obtain ⟨f,k,a,b⟩ := (t.and (v.and (h.mono e))).exists
  have q := Stopped.below (stopped_reachRoot reg (f p)) a (by simpa using n)
    ⟨f x,List.mem_map_of_mem i,k⟩ (f y)
    (by rw [← List.map_dropLast]; exact List.mem_map_of_mem j)
  exact q.not_ge ((reachRoot_le reg _).trans b)

theorem Initial.cut (s : Initial reg U p) (h : Coherent d U) : Cut p :=
  fun t => s.limit_cut reg h (h.includes t)

theorem Initial.terminal (s : Initial reg U p) (h : Coherent d U)
    (u : SameComponent reg U p y) (low : ∀ z ∈ xs, z < p) :
    LimitFact U (xs ++ [y]) l ↔ LimitFact U (xs ++ [p]) l := by
  have a : ∀ᶠ f in U.toFilter, ∀ x ∈ xs.toFinset, f x < R (f y) :=
    (eventually_all_finset xs.toFinset).mpr fun _ i =>
      s.below reg h (low _ (List.mem_toFinset.mp i)) u
  have e : ∀ᶠ f in U.toFilter,
      Fact ((xs ++ [y]).map f) l ↔ Fact ((xs ++ [p]).map f) l := by
    refine (a.and u).mono ?_
    rintro f ⟨k,j⟩
    have sub (x) (i : x ∈ xs.map f) : x < R (f y) := by
      obtain ⟨z,m,rfl⟩ := List.mem_map.mp i
      exact k _ (List.mem_toFinset.mpr m)
    have r := separates_reached (stopped_reachRoot reg _) (reach_reachRoot reg (f y))
    have t : Reach (R (f y)) (f p) := j ▸ reach_reachRoot reg (f p)
    have q := separates_reached (stopped_reachRoot reg _) t
    simp only [List.map_append,List.map_singleton]
    exact (r.terminal sub (reachRoot_le reg _) le_rfl le_rfl (reachRoot_le reg _)).trans
      (q.terminal sub le_rfl t.1 t.1 le_rfl)
  exact ⟨fun t => (e.and t).mono fun _ k => k.1.mp k.2,
    fun t => (e.and t).mono fun _ k => k.1.mpr k.2⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Initial.limit_cut
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Initial.cut
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Initial.terminal

