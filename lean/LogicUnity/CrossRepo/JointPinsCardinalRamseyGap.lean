import LogicUnity.CrossRepo.JointPinsCardinalMultiplicity

/-!
# Partition obstructions in a seed gap

In every cover of a missed family by fewer than the gap number of
pieces, some piece realizes every pattern on a measure-one set. Each
pattern has more witnesses than any prescribed smaller cardinal.
The number of pieces is sharp even with this multiplicity requirement.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Traces
variable {α : Type u} {c : Cardinal.{u}} {n : ℕ}

theorem eventually_lift {H T : Set Ω} {p : I} (l : s n < p)
    (h : MemLift M H p) (v : ∃ a, ∀ x ∈ H, a < x → x ∈ T) : MemLift M T p := by
  obtain ⟨a,w⟩ := v
  have k : konst M a < s n := (arity_le_lt_seed M (k:=0) fun _ => a).trans_le
    ((seed_strictMono M).monotone (Nat.zero_le n))
  have b := (lt_iff_ae _ _).mp (lt_trans k l)
  refine lift_ae.mpr (((lift_ae.mp h).inter (b.inter (val_konst a))).mono ?_)
  rintro t ⟨m,u,e⟩
  exact w _ m (lt_of_eq_of_lt (Eq.symm e) u)

theorem gap_partition (A : α → Set (Set Ω)) (m : #α < gapSize M n)
    (u : ∀ i, ∀ T ∈ A i, T ∈ M.U) (r : ¬ Hits M n (⋃ i, A i)) (b : c < gapSize M n) :
    ∃ i, ∃ H ∈ M.U, Many c (A i) H := by
  classical
  haveI := infinite_base M
  let d := max (#Ω) (max (#α) c)
  have l : #Ω ≤ d := le_max_left _ _
  have v : #α ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have k : c ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have t : d < gapSize M n := max_lt
    ((selector_bounds M).1.trans_le (gap_bounds M n).1) (max_lt m b)
  have inf := (aleph0_le_mk Ω).trans l
  choose H h p using fun i => ramsey M (frequent d (A i))
  let R (i : α) := A i \ frequent d (A i)
  let B := Set.range H ∪ ⋃ i, R i
  have small : #B < gapSize M n := by
    have g : #(⋃ i, R i) ≤ d := (mk_iUnion_le R).trans
      (mul_le_of_le inf v (ciSup_le' fun i => rare_le l (A i)))
    exact (mk_union_le _ _).trans_lt ((add_le_of_le inf (mk_range_le.trans v) g).trans_lt t)
  have large : ∀ T ∈ B, T ∈ M.U := by
    rintro T (⟨i,rfl⟩|q)
    · exact h i
    obtain ⟨i,z⟩ := Set.mem_iUnion.mp q
    exact u i T z.1
  obtain ⟨y,g,j,w⟩ := hits_small M small large
  by_contra f
  apply r
  refine ⟨y,g,j,fun T a => ?_⟩
  obtain ⟨i,z⟩ := Set.mem_iUnion.mp a
  by_cases e : T ∈ frequent d (A i)
  · have q : Uniform M (frequent d (A i)) (H i) := (p i).resolve_left fun sh =>
      f ⟨i,H i,h i,fun L x y w m => k.trans_lt (many_of_frequent sh L x y w m)⟩
    obtain ⟨a,o⟩ := q T (fun _ => ⟨T,e,fun _ _ => Iff.rfl⟩)
    exact eventually_lift g (w _ (.inl (Set.mem_range_self i)))
      ⟨a,fun _ t l => (o _ t l).mpr (u i _ z)⟩
  exact w _ (.inr (Set.mem_iUnion.mpr ⟨i,z,e⟩))

theorem gap_partition_sharp (M : NormalMeasure Ω) (n : ℕ) :
    ∃ (α : Type u) (A : α → Set (Set Ω)), #α = gapSize M n ∧
      (∀ i, ∀ T ∈ A i, T ∈ M.U) ∧ ¬ Hits M n (⋃ i, A i) ∧
      ∀ i, ∀ H ∈ M.U, ¬ Shatters (A i) H := by
  obtain ⟨B,b,u,r⟩ := (gap_least M n).1
  let A (i : B) := ({i.val} : Set (Set Ω))
  have e : (⋃ i, A i) = B := by
    ext T
    simp [A]
  refine ⟨B,A,b,?_,e.symm ▸ r,?_⟩
  · rintro i _ rfl
    exact u _ i.property
  intro i H t q
  obtain ⟨x,m⟩ := M.U.nonempty_of_mem t
  have a : ∀ y ∈ [x], y ∈ H := by simpa using m
  obtain ⟨S,h,w⟩ := q [x] (by simp) a [true] rfl
  obtain ⟨T,k,v⟩ := q [x] (by simp) a [false] rfl
  have y : S = T := (show S = i.val from h).trans (show i.val = T from Eq.symm k)
  rw [y,v] at w
  contradiction

end Traces

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.eventually_lift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.gap_partition
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.gap_partition_sharp
