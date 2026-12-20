import LogicUnity.CrossRepo.JointPinsCardinalFirstCuts

/-!
# Leaving room below the next shift

Within every lower cut of sufficiently large cofinality, choose a
point of ground cofinality above the prescribed data. The first
shift sends that point to one of cofinality at least the first gap
bound. This large cofinality persists under further shifts.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))
local notation "R" => up M


theorem higher (t : Ω → I) (a : StrictMono t) (l : ∀ i, t i < x)
    (e : ∀ y < x, ∃ i, y < t i) : Wide (R x) := by
  classical
  intro F h u
  have w (z : F) (i : Ω) : ∃ j : Ω, slice z.val i < x → slice z.val i < t j := by
    by_cases m : slice z.val i < x
    · obtain ⟨j,k⟩ := e _ m
      exact ⟨j,fun _ => k⟩
    exact ⟨i,fun y => (m y).elim⟩
  choose f d using w
  obtain ⟨g,b⟩ := unary_bound h f
  obtain ⟨y,m⟩ := assemble (t ∘ g)
  refine ⟨y,lt_up.mpr (Filter.mem_of_superset m (fun i q => Eq.trans_lt q (l _))),?_⟩
  intro z k
  let r : F := ⟨z,k⟩
  refine slice_lt_iff.mpr (Filter.mem_of_superset
    (M.U.inter_mem (M.U.inter_mem (lt_up.mp (u k)) (unary_lt.mp (b r))) m) ?_)
  rintro i ⟨⟨s',h'⟩,q⟩
  exact ((d r i s').trans (a h')).trans_eq (Eq.symm q)

theorem Wide.up (a : Wide x) : Wide (R x) := by
  intro F h u
  let S := {p : F × Ω | slice p.1.val p.2 < x}
  let f (p : S) := slice p.val.1.val p.val.2
  have b : #(F × Ω) < δ := by
    rw [mk_prod,lift_id,lift_id]
    haveI := infinite_base M
    have t : ℵ₀ ≤ max (#F) (#Ω) := (aleph0_le_mk Ω).trans (le_max_right _ _)
    exact (mul_le_of_le t (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt h (base_lt M))
  obtain ⟨z,l,e⟩ := a (Set.range f) (Small.range _ ((mk_set_le _).trans_lt b)) (by
    rintro _ ⟨p,rfl⟩
    exact p.property)
  refine ⟨R z,up_strict l,fun y m => lt_up.mpr ?_⟩
  exact Filter.mem_of_superset (lt_up.mp (u m)) (fun i k =>
    e _ (Set.mem_range_self (f:=f) ⟨(⟨y,m⟩,i),k⟩))

theorem Loose.ladder (a : Loose K) (b : Small F) (d : F ⊆ K) :
    ∃ t : Ω → I, StrictMono t ∧ ∀ i, t i ∈ K ∧ ∀ x ∈ F, x < t i := by
  have step (i : Ω) (prev : ∀ j, j < i → K) :
      ∃ z : K, (∀ x ∈ F, x < z.val) ∧ ∀ j, ∀ l : j < i, (prev j l).val < z.val := by
    let f (j : Set.Iio i) := (prev _ j.property).val
    obtain ⟨z,m,e⟩ := a _ (b.union (Small.range f ((mk_set_le _).trans_lt (base_lt M))))
      (Set.union_subset d (by rintro _ ⟨j,rfl⟩; exact (prev _ j.property).property))
    exact ⟨⟨z,m⟩,fun _ h => e _ (.inl h),fun j h => e _ (.inr ⟨⟨j,h⟩,rfl⟩)⟩
  choose f hf using step
  let t : Ω → K := wellFounded_lt.fix f
  have eq (i : Ω) : t i = f i (fun j _ => t j) := wellFounded_lt.fix_eq _ _
  refine ⟨fun i => (t i).val,?_,fun i => ⟨(t i).property,?_⟩⟩
  · intro i j h
    change (t i).val < (t j).val
    rw [eq j]
    exact (hf _ _).2 _ h
  change ∀ x ∈ F, x < (t i).val
  rw [eq i]
  exact (hf _ _).1

theorem Loose.buffer (a : Loose K) (b : Small F) (d : F ⊆ K)
    (down : ∀ y ∈ K, ∀ z ≤ y, z ∈ K) :
    ∃ x ∈ K, (∀ y ∈ F, y < x) ∧ Wide (R x) := by
  obtain ⟨t,h,l⟩ := a.ladder b d
  obtain ⟨z,m,e⟩ := a _ (Small.range t (base_lt M)) (by
    rintro _ ⟨i,rfl⟩
    exact (l i).1)
  let S := {x | ∀ i, t i ≤ x}
  have w : z ∈ S := fun i => (e _ (Set.mem_range_self i)).le
  have ne : S.Nonempty := ⟨_,w⟩
  let x := wellFounded_lt.min S ne
  have s' : x ∈ S := wellFounded_lt.min_mem S ne
  have u (i) : t i < x := by
    obtain ⟨j,_,k⟩ := M.above Filter.univ_mem i
    exact (h k).trans_le (s' j)
  obtain ⟨i⟩ := nonempty_of_normalMeasure M
  refine ⟨x,down z m x (wellFounded_lt.min_le w),
    fun y f => ((l i).2 _ f).trans (u i),higher t h u ?_⟩
  intro y v
  by_contra! j
  exact wellFounded_lt.not_lt_min S (show y ∈ S from j) v

end First
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.higher
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Wide.up
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Loose.ladder
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Loose.buffer
