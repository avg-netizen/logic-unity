import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPasteExact
import LogicUnity.CrossRepo.ImageCoreCrestNextLoss

/-!
# Upgrade local compression at a limit of unit losses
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

/-- The preceding losses approach d. No triple in the upper part of the
old interval reaches the boundary, and terminal descent already holds below d. -/
structure LossBoundary (r d : Ω) : Prop where
  first : NextCut D r
  start : r < d
  supply : ∀ x < d, ∃ b, x < b ∧ b < d ∧ UnitLoss reg T b
  clear : ∀ x y z, r ≤ x → x < d → d ≤ z → ¬ Fact [x,y,z] 1
  prior : ∀ z p, r ≤ p → p < d → DescendsTo D r z p

variable (B : LossBoundary reg r d)
include B

theorem LossBoundary.cut : Cut d := by
  rintro xs l v n ⟨x,i,h⟩ y j
  obtain ⟨b,k,u,A⟩ := B.supply _ (max_lt B.start h)
  have p := (max_lt_iff.mp k).1
  have a := (max_lt_iff.mp k).2
  exact (A.cut_above reg B.first.right B.first.lt p.le v n ⟨x,i,a⟩ y j).trans u

theorem LossBoundary.bound (lo : ∀ x ∈ F, x < d) :
    ∃ b, r ≤ b ∧ b < d ∧ ∀ x ∈ F, x < b := by
  let G := insert r F
  have m : G.Nonempty := Finset.insert_nonempty _ _
  have h : G.max' m < d := (Finset.mem_insert.mp (G.max'_mem m)).elim
    (fun e => e.trans_lt B.start) (lo _)
  obtain ⟨b,g,l,_⟩ := B.supply _ h
  exact ⟨b,((G.le_max' _ (Finset.mem_insert_self ..)).trans_lt g).le,l,
    fun _ i => (G.le_max' _ (Finset.mem_insert_of_mem i)).trans_lt g⟩

/-- Every earlier point in the interval receives the terminal tests above the limit.
Only the finite prefix of a test has to fit below that point. -/
theorem LossBoundary.tests
    (rp : r ≤ p) (pw : p < d) (wy : d ≤ y) (lim : ∀ z ∈ F, z < p) :
    Tests F y p := by
  intro xs l v
  refine ⟨v.1,?_⟩
  have dy := B.first.lt.le.trans (rp.trans (pw.le.trans wy))
  rcases lt_or_ge l xs.length with i|i
  · have n : l + 2 ≤ (xs ++ [y]).length := by simp; omega
    by_cases k : ∀ x ∈ xs, D ≤ x
    · have tr := pivot_triple v.2 n (c := y) List.getLast?_concat
      rw [List.getElem_append_left (by omega),List.getElem_append_left i] at tr
      have V := B.clear
      have h : xs[0] < r := lt_of_not_ge fun a =>
        V _ _ _ a ((lim _ (v.1 _ (List.getElem_mem _))).trans pw) wy tr
      have L := B.first.right v.2 n ⟨_,List.mem_append_left _ (List.getElem_mem _),h⟩
      rw [List.dropLast_concat] at L
      exact B.prior y _ rp pw y (pw.le.trans wy) le_rfl _ _
        (fun _ i => ⟨k _ i,L _ i⟩) v.2
    push Not at k
    obtain ⟨x,j,h⟩ := k
    have L := (least_blocks reg).below reg v.2 n ⟨x,List.mem_append_left _ j,h⟩
    rw [List.dropLast_concat] at L
    exact (least_terminal reg (B.first.lt.le.trans rp) L).mpr ((least_terminal reg dy L).mp v.2)
  exact (fact_iff_shape_of_len_lt (by simp; omega)).mpr
    (shape_smaller (fact_shape v.2) (fun _ j => lim _ (v.1 _ j)))

/-- A top diagram can be pasted over an arbitrary finite lower diagram. -/
theorem LossBoundary.paste
    (b : d ≤ p)
    (K : ∀ G : Finset Ω, (∀ z ∈ G, d ≤ z ∧ z < p) →
      ∀ a < d, ∃ f, PosCopy (d) G f ∧ ∀ z ∈ G, a < f z ∧ f z < d) :
    Reach (d) p := by
  classical
  refine ⟨b,?_⟩
  intro A L
  let F := A.filter (· < d)
  let G := A.filter (d ≤ ·)
  have I : A ⊆ F ∪ G := by
    intro z j
    simp [F,G,j,lt_or_ge z (d)]
  have lo (z) (j : z ∈ F) := (Finset.mem_filter.mp j).2
  have hi (z) (j : z ∈ G) := (Finset.mem_filter.mp j).2
  obtain ⟨k,rk,kd,H⟩ := B.bound reg lo
  obtain ⟨f,Q,R⟩ := K G (fun z j => ⟨hi _ j,L _ (Finset.mem_filter.mp j).1⟩)
    _ kd
  have M (x) (i : x ∈ F) (z) (j : z ∈ G) := (H x i).trans (R z j).1
  have V (z) (j : z ∈ G) : Tests F z (f z) :=
    B.tests reg (rk.trans (R z j).1.le) (R z j).2
      (hi z j) (fun x i => M x i z j)
  have U := Cut.paste (B.cut reg) lo hi M Q V
  refine ⟨_,posCopy_mono_subset U I,?_⟩
  intro z j
  split
  · assumption
  · exact (R z (Finset.mem_filter.mpr ⟨j,le_of_not_gt (by assumption)⟩)).2

theorem LossBoundary.upgrade (l : d ≤ q) (V : Local T d q) : Reach d q := by
  apply B.paste reg l
  intro G hi a ad
  obtain ⟨b,h,j,L⟩ := B.supply _ ad
  obtain ⟨F,o,k,U⟩ := L.guard reg
  obtain ⟨f,Q,R⟩ := V (F ∪ G) (fun _ i => (Finset.mem_union.mp i).elim
    (fun t => ((o _ t).trans_lt j).trans_le l) (fun t => (hi _ t).2))
  have K := posCopy_mono_subset Q Finset.subset_union_right
  refine ⟨f,⟨K.1,fun _ i e => (e.not_ge (hi _ i).1).elim,K.2.2⟩,?_⟩
  intro z i
  exact ⟨(h.trans_le (U f (posCopy_mono_subset Q Finset.subset_union_left))).trans
    (Q.1 _ (Finset.mem_union_left _ k) _ (Finset.mem_union_right _ i)
      (j.trans_le (hi _ i).1)),R _ (Finset.mem_union_right _ i)⟩

theorem LossBoundary.reach (l : d ≤ q) (Z : ∀ p, d ≤ p → p < q → ¬UnitLoss reg T p) :
    Reach d q :=
  B.upgrade reg l (ImageCoreCrestNextLoss.local_of_no_unitLoss reg
    (fun p g k => Classical.byContradiction (Z p g k)))

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LossBoundary.cut
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LossBoundary.bound
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LossBoundary.tests
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LossBoundary.paste
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LossBoundary.upgrade
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LossBoundary.reach
