import LogicUnity.CrossRepo.ImageCoreCofinalLiftOpenReach
import LogicUnity.CrossRepo.ImageCoreCofinalLiftTerminal
import LogicUnity.CrossRepo.ImageCoreCrestTowerRestart
import LogicUnity.CrossRepo.ImageCoreIteratedCrestRestart

/-!
# Mixed terminal tests at the supremum of the finite crests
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

/-- Every earlier point in the interval receives the terminal tests above the limit.
Only the finite prefix of a test has to fit below that point. -/
theorem UnitLoss.tower_tests (u : UnitLoss reg T r) (s : NextCut D r)
    (rp : r ≤ p) (pw : p < W r) (wy : W r ≤ y) (lim : ∀ z ∈ F, z < p) :
    Tests F y p := by
  intro xs l v
  refine ⟨v.1,?_⟩
  have dy := s.lt.le.trans (rp.trans (pw.le.trans wy))
  rcases lt_or_ge l xs.length with i|i
  · have n : l + 2 ≤ (xs ++ [y]).length := by simp; omega
    by_cases k : ∀ x ∈ xs, D ≤ x
    · have tr := pivot_triple v.2 n (c := y) List.getLast?_concat
      rw [List.getElem_append_left (by omega),List.getElem_append_left i] at tr
      have V := (crestTowerSup_properties reg u s).2.2.1
      have h : xs[0] < r := lt_of_not_ge fun a =>
        V _ _ _ a ((lim _ (v.1 _ (List.getElem_mem _))).trans pw) wy tr
      have L := s.right v.2 n ⟨_,List.mem_append_left _ (List.getElem_mem _),h⟩
      rw [List.dropLast_concat] at L
      obtain ⟨j,z⟩ := before_crestTowerSup reg pw
      have t : p ≤ crestIter reg r (j+1) :=
        z.le.trans (crestTower_strictMono reg r (Nat.lt_succ_self j)).le
      exact crestIter_descends reg u s j rp t y (pw.le.trans wy) le_rfl _ _
        (fun _ i => ⟨k _ i,L _ i⟩) v.2
    push Not at k
    obtain ⟨x,j,h⟩ := k
    have L := (least_blocks reg).below reg v.2 n ⟨x,List.mem_append_left _ j,h⟩
    rw [List.dropLast_concat] at L
    exact (least_terminal reg (s.lt.le.trans rp) L).mpr ((least_terminal reg dy L).mp v.2)
  exact (fact_iff_shape_of_len_lt (by simp; omega)).mpr
    (shape_smaller (fact_shape v.2) (fun _ j => lim _ (v.1 _ j)))

/-- A top diagram can be pasted over an arbitrary finite lower diagram. -/
theorem UnitLoss.tower_reach (u : UnitLoss reg T r) (s : NextCut D r)
    (b : W r ≤ p)
    (K : ∀ G : Finset Ω, (∀ z ∈ G, W r ≤ z ∧ z < p) →
      ∀ a < W r, ∃ f, PosCopy (W r) G f ∧ ∀ z ∈ G, a < f z ∧ f z < W r) :
    Reach (W r) p := by
  classical
  refine ⟨b,?_⟩
  intro A L
  let F := A.filter (· < W r)
  let G := A.filter (W r ≤ ·)
  have I : A ⊆ F ∪ G := by
    intro z j
    simp [F,G,j,lt_or_ge z (W r)]
  have lo (z) (j : z ∈ F) := (Finset.mem_filter.mp j).2
  have hi (z) (j : z ∈ G) := (Finset.mem_filter.mp j).2
  obtain ⟨k,H⟩ := crestTowerSup_bound reg lo
  obtain ⟨f,Q,R⟩ := K G (fun z j => ⟨hi _ j,L _ (Finset.mem_filter.mp j).1⟩)
    _ (crestTower_lt_sup reg r k)
  have M (x) (i : x ∈ F) (z) (j : z ∈ G) := (H x i).trans (R z j).1
  have V (z) (j : z ∈ G) : Tests F z (f z) :=
    u.tower_tests reg s ((crestTower_ge reg r k).trans (R z j).1.le) (R z j).2
      (hi z j) (fun x i => M x i z j)
  have U := Cut.paste (crestTowerSup_properties reg u s).1 lo hi M Q V
  refine ⟨_,posCopy_mono_subset U I,?_⟩
  intro z j
  split
  · assumption
  · exact (R z (Finset.mem_filter.mpr ⟨j,le_of_not_gt (by assumption)⟩)).2

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.tower_tests
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.tower_reach
