import LogicUnity.CrossRepo.ImageCoreCofinalLiftInfiniteHead

/-!
# Recovery of positive reach at the first limit after a loss

The finite successors of a first high cut with a unit loss
are inactive cuts. At their limit positive reach restarts.
Indeed the positive terminal tests on any fixed high support
below this limit hold at every sufficiently late finite step.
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
local notation "T" => stepUp reg D
local notation "P" => posNext T

theorem UnitLoss.high_roof (u : UnitLoss reg T r) (s : NextCut D r)
    (v : Fact (xs ++ [crest reg r]) l) (lo : ∀ z ∈ xs, D ≤ z) (k : l < xs.length) :
    ∀ z ∈ xs, z < r := by
  have q := pivot_triple v (by simp;omega) (c:=crest reg r) List.getLast?_concat
  rw [List.getElem_append_left (by omega),List.getElem_append_left k] at q
  have xr := (triple_shape q).1.trans
    (u.limit_head reg s q (lo _ (List.getElem_mem _))).2.1
  have b := s.right v (by simp;omega) ⟨_,List.mem_append_left _ (List.getElem_mem _),xr⟩
  rwa [List.dropLast_concat] at b

theorem UnitLoss.limit_tests (u : UnitLoss reg T r) (s : NextCut D r)
    (hi : ∀ z ∈ F, D ≤ z) (lim : ∀ z ∈ F, z < run reg r n) :
    Tests F (crest reg r) (run reg r n) := by
  intro xs l v
  refine ⟨v.1,?_⟩
  rcases lt_or_ge l xs.length with k|k
  · have a (z) (i : z ∈ xs) := hi z (v.1 _ i)
    have b := u.high_roof reg s v.2 a k
    exact s.later reg u (run_ge reg _ _) (run_lt_crest reg _ _).le _
      (run_lt_crest reg _ _).le le_rfl _ _ (fun _ i => ⟨a _ i,b _ i⟩) v.2
  exact (fact_iff_shape_of_len_lt (by simp;omega)).mpr
    (shape_smaller (fact_shape v.2) (fun _ i => lim _ (v.1 _ i)))

theorem UnitLoss.restart (u : UnitLoss reg T r) (s : NextCut D r) :
    Active (crest reg r) := by
  by_contra no
  obtain ⟨F,_,hi,v⟩ := inactive_high reg (s.lt.trans (lt_crest reg r)) no
  obtain ⟨n,t⟩ := crest_bound v.1
  have b (z) (i : z ∈ F) := (t _ i).trans_lt (run_cov reg _ _).1
  exact v.2 _ (run_lt_crest reg r (n+1)) b (u.limit_tests reg s hi b)

theorem UnitLoss.restored (u : UnitLoss reg T r) (s : NextCut D r) :
    ¬UnitLoss reg T (crest reg r) ∧ Pin (crest reg r) (stepUp reg (crest reg r)) :=
  ⟨fun v => v.inactive reg (s.lt.trans (lt_crest reg _)) (u.restart reg s),
    Cut.first_pin reg (u.crest_cut reg s.right s.lt) (u.restart reg s)⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.limit_tests
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.restart
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.restored

