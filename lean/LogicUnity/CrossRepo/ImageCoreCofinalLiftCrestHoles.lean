import LogicUnity.CrossRepo.ImageCoreCofinalLiftCrestTargets

/-!
# Terminal failures across the jump threshold

A fixed terminal truth at D failing in every tail below D
either has a proper label at least a full successor string past
the jump threshold, or needs completion with pivot at or above
the threshold. Every such head reaches the first limit above
the threshold.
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
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
local notation "R" => reachRoot reg

theorem Holes.nontrivial (v : Holes D xs l) : l < xs.length := by
  have t := v.long reg
  simp only [List.length_append,List.length_singleton] at t
  omega

theorem Holes.jump_lt (v : Holes D xs l) : J < D := by
  obtain ⟨_,i,t⟩ := v.past_jump reg
  exact t.trans (before_last v.1 _ i)

theorem Holes.suitable (v : Holes D xs l)
    (small : ∀ y ∈ xs, y < crest reg J) : Suitable (xs ++ [D]) l := by
  have w := early_positive reg (v.jump_lt reg) le_rfl
  obtain ⟨p,j,t,k⟩ := crest_basic reg v.1 (v.nontrivial reg) w.space.le small
  obtain ⟨b,m,c⟩ := w.small _ j
  obtain ⟨y,u,a,r⟩ := v.2 _ (max_lt w.space m)
  have e := (le_max_left ..).trans_lt a
  have l := t.basic k (fun _ i => (small _ i).trans e) u.le
    (Local.of_covers (posCovers_mono_right ((le_max_right ..).trans a.le) c))
    (fact_unfold (c:=D) (by simp) v.1).1
  exact of_not_not fun n =>
    r (fact_of_basic (c:=y) (by simp) l (fun h => n ⟨by simpa using h.1,h.2⟩))

theorem Holes.suitable_pivot (v : Holes D xs l)
    (s : Suitable (xs ++ [D]) l) : J ≤ xs[l]'(v.nontrivial reg) := by
  by_contra! e
  have w := early_positive reg (v.jump_lt reg) le_rfl
  obtain ⟨b,m,c⟩ := w.small _ e
  have ne : xs ≠ [] := by intro j;have := v.nontrivial reg; simp [j] at this
  have hd := List.head?_eq_some_head ne
  have ad := before_last v.1 _ (List.head_mem ne)
  obtain ⟨y,u,a,r⟩ := v.2 _ (max_lt (reachMax_lt_D reg ad) m)
  have safe : Safe (xs.head ne) y :=
    fun i t j _ k => (safe_reachMax ad i t j _ k).trans ((le_max_left ..).trans_lt a)
  exact r (lower_suitable v.1 s hd safe ⟨v.nontrivial reg,le_rfl⟩ u.le
    (Local.of_covers (posCovers_mono_right ((le_max_right ..).trans a.le) c)))

theorem Holes.dichotomy (v : Holes D xs l) :
    (∃ y ∈ xs, crest reg J ≤ y) ∨
      (Suitable (xs ++ [D]) l ∧ J ≤ xs[l]'(v.nontrivial reg)) := by
  by_cases u : ∃ y ∈ xs, crest reg J ≤ y
  · exact .inl u
  push Not at u
  have s := v.suitable reg u
  exact .inr ⟨s,v.suitable_pivot reg s⟩

theorem Holes.reach (v : Holes D xs l) (hd : xs.head? = some a) :
    crest reg J ≤ E a ∧ Reach a (E a) := by
  have ad := before_last v.1 _ (List.mem_of_head? hd)
  refine ⟨?_,reach_reachMax reg ad⟩
  rcases v.dichotomy reg with ⟨y,i,k⟩|⟨_,u⟩
  · exact k.trans (proper_strict v.1 (v.nontrivial reg) hd ad _ i).le
  have n := v.nontrivial reg
  have h := pivot_triple v.1 (v.long reg) (c:=D) List.getLast?_concat
  rw [List.getElem_append_left (by omega),List.getElem_append_left n] at h
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
  rw [hd] at h
  have w : Beyond reg a xs[l] D := ⟨ad,h,reachMax_lt_D reg ad⟩
  exact (crest_mono reg u).trans w.gap

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Holes.suitable
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Holes.suitable_pivot
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Holes.dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Holes.reach
