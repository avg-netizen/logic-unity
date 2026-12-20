import LogicUnity.CrossRepo.JointPinsCardinalFusion

/-!
# An independence obstruction with arbitrarily many old points

The old points have no effect on the number of changing entries.
Allow fewer than the second gap number of thin families outside
the old range. An earlier failure on such a set forces the ordinary
finite-tuple independence property in one fixed ground formula or row.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
local notation "D" => Set.Iio (s 1)
namespace Traces.Tuple
variable {F : Set (IterUlt M)}

def MovingCover (F : Set I) :=
  ∃ A : Set (Set I), #A < gapSize M 2 ∧ (∀ U ∈ A, Thin U) ∧
    F ⊆ Set.range (kShift M) ∪ ⋃₀ A

theorem large_gap (M : NormalMeasure Ω) : ℵ₀ < gapSize M 2 := by
  haveI := infinite_base M
  exact (aleph0_le_mk Ω).trans_lt ((selector_bounds M).1.trans_le (gap_bounds M 2).1)

theorem cover_of_small {U W : Set I} (t : Thin U) (w : #W < gapSize M 2)
    (e : F ⊆ Set.range (kShift M) ∪ (U ∪ W)) : MovingCover F := by
  let A := insert U ((fun p => ({p} : Set I)) '' W)
  have l := large_gap M
  have a : #A < gapSize M 2 := by
    have m := le_max_left ℵ₀ (#W)
    exact (mk_insert_le.trans (add_le_of_le m (mk_image_le.trans (le_max_right _ _))
      (one_le_aleph0.trans m))).trans_lt (max_lt l w)
  refine ⟨A,a,?_,?_⟩
  · rintro _ (rfl|⟨p,_,rfl⟩)
    · exact t
    haveI := infinite_base M
    apply thin_small
    simpa using one_le_aleph0.trans (aleph0_le_mk Ω)
  intro x m
  rcases e m with q|q|q
  · exact .inl q
  · exact .inr ⟨U,.inl rfl,q⟩
  exact .inr ⟨{x},.inr ⟨x,q,rfl⟩,rfl⟩

theorem covered (h : ¬ IP Ω) (b : #F < Order.cof D) (w : MovingCover F) : Signed F := by
  classical
  haveI := infinite_base M
  obtain ⟨A,m,t,e⟩ := w
  choose Y l u using fun i : A => t _ i.property
  let Z (L : Finset A) := insert (s 0) (⋃ i : L, Y i.val)
  have small (L : Finset A) : #(Z L) ≤ #Ω := by
    apply small_insert
    exact (mk_iUnion_le (fun i : L => Y i.val)).trans
      (mul_le_of_le (aleph0_le_mk Ω) ((lt_aleph0_of_finite _).le.trans (aleph0_le_mk Ω))
        (ciSup_le' fun i => l i.val))
  have inc {L K : Finset A} (r : L ⊆ K) : Z L ⊆ Z K := by
    apply Set.insert_subset_insert
    exact Set.iUnion_subset fun i => Set.subset_iUnion (fun j : K => Y j.val) ⟨i.val,r i.property⟩
  have point (p : F) : ∃ L, {a | slice p.val a ∈ Z L ∪ Set.range (up M)} ∈ M.U := by
    rcases e p.property with ⟨z,q⟩|⟨B,k,r⟩
    · refine ⟨∅,?_⟩
      rw [←q]
      exact Filter.mem_of_superset (slice_k z) fun _ v => .inr ⟨_,Eq.symm v⟩
    let i : A := ⟨B,k⟩
    refine ⟨{i},Filter.mem_of_superset (u i _ r) fun a y => ?_⟩
    exact .inl (.inr (Set.mem_iUnion.mpr ⟨⟨i,Finset.mem_singleton_self _⟩,y⟩))
  choose L good using point
  obtain ⟨G,inv,v⟩ := coordinate_returns M
  choose H big d using fun K => stable h (small K) (.inl rfl) inv v
  let idx (B : Finset F) := B.biUnion L
  have lim : #(Set.range (H ∘ idx)) < gapSize M 2 := by
    have r : #(Finset A) < gapSize M 2 := by
      rcases finite_or_infinite A with p|p
      · exact (lt_aleph0_of_finite _).trans (large_gap M)
      exact (mk_finset_of_infinite _).trans_lt m
    exact (mk_le_mk_of_subset (Set.range_comp_subset_range idx H)).trans_lt (mk_range_le.trans_lt r)
  refine by_tails b inv (H ∘ idx) (fun _ => big _) lim fun B => ?_
  let J := B.image (Subtype.val : F → I)
  let V (a : Ω) := J.image (fun p => slice p a)
  have r := all_countable (M:=M) (fun p : B =>
    {a | slice p.val.val a ∈ Z (L p.val) ∪ Set.range (up M)}) fun p => good p.val
  refine Filter.mem_of_superset (M.U.inter_mem (slice_finite J) r) ?_
  rintro a ⟨g,q⟩
  have j : (V a : Set I) ⊆ Z (idx B) ∪ Set.range (up M) := by
    intro x y
    obtain ⟨p,t,rfl⟩ := Finset.mem_image.mp y
    obtain ⟨p,k,rfl⟩ := Finset.mem_image.mp t
    have f : L p ⊆ idx B := fun _ z => Finset.mem_biUnion.mpr ⟨p,k,z⟩
    exact Set.union_subset_union (inc f) (Set.Subset.refl _) (q ⟨p,k⟩)
  obtain ⟨c,z⟩ := (d (idx B)).finite (.inl (.inl rfl)) _ j
  have g' : DiagramOn (part B) (fun p => slice p a) := by
    simpa only [part,J,Set.mem_setOf_eq,Finset.coe_image] using g
  refine ⟨c,fun y k t => g'.comp (z y k t) ?_⟩
  intro p hp
  have lp : p ∈ J := by simpa only [part,J,Finset.mem_image,Set.mem_image,Finset.mem_coe] using hp
  exact Finset.mem_image.mpr ⟨_,lp,rfl⟩

theorem moving_failure (b : #F < Order.cof D) (n : ¬ Signed F) :
    IP Ω ∨ ¬ MovingCover F :=
  or_iff_not_imp_left.mpr fun h t => n (covered h b t)

theorem many_moving (h : ¬ IP Ω) (b : #F < Order.cof D) (n : ¬ Signed F)
    {U : Set I} (t : Thin U) : gapSize M 2 ≤ #(F \ (Set.range (kShift M) ∪ U) : Set I) := by
  refine le_of_not_gt fun w => n (covered h b (cover_of_small t w ?_))
  intro x m
  by_cases l : x ∈ Set.range (kShift M) ∪ U
  · exact l.imp_right Or.inl
  exact .inr (.inr ⟨m,l⟩)

end Traces.Tuple

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Tuple.cover_of_small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Tuple.covered
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Tuple.moving_failure
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Tuple.many_moving
