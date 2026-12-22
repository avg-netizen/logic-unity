import LogicUnity.CrossRepo.ImageCoreCrossingRestore

/-!
# Global descent of terminal facts from any roof past a cut
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T

include reg in
/-- Unless the original roof already equals the cut, every nontrivial
row lies strictly inside one earlier component. -/
theorem interior_of_cut (C : Cut x) (xz : x < z) (lo : ∀ t ∈ xs, t < x)
    (h : Fact (xs ++ [z]) l) (n : l < xs.length) :
    ∃ b c, NextCut b c ∧ c ≤ x ∧ ∀ t ∈ xs, stepUp reg b ≤ t ∧ t < c := by
  have m : 0 < xs.length := by omega
  have i := lo _ (List.getElem_mem m)
  obtain ⟨b,B⟩ := cut_base (xs[0]'m)
  obtain ⟨c,cx,J⟩ := next_cut B.cut C (B.le.trans_lt i)
  have ac : xs[0] < c := lt_of_not_ge fun u => J.lt.not_ge (B.greatest _ J.right u)
  have len : l + 2 ≤ (xs ++ [z]).length := by simp;omega
  have w : b < xs[0] := by
    rcases B.le.eq_or_lt with e|e
    · have s := Cut.sparse B.cut
      rw [e] at s
      have k := (sparse_row h len List.getLast?_concat
        (by rwa [List.getElem_append_left m])).2
      rw [List.getElem_append_left n] at k
      exact (k.2 (lo _ (List.getElem_mem n)) xz).elim
    exact e
  have high := J.right h len ⟨_,List.mem_append_left _ (List.getElem_mem m),ac⟩
  rw [List.dropLast_concat] at high
  refine ⟨b,c,J,cx,fun t j => ⟨?_,high _ j⟩⟩
  obtain ⟨u,o,rfl⟩ := List.mem_iff_getElem.mp j
  have k := low_of_at (List.pairwise_append.mp (fact_shape h).1).1 o (Nat.zero_le _) le_rfl
  exact le_of_not_gt ((cov_step reg b).2 (w.trans_le k))

include reg in
theorem down_to_cut (ih : ∀ y, y < z → MonotoneBelow y)
    (C : Cut x) (xz : x ≤ z) (lo : ∀ t ∈ xs, t < x)
    (h : Fact (xs ++ [z]) l) : Fact (xs ++ [x]) l := by
  rcases xz.eq_or_lt with e|e
  · rwa [e]
  rcases lt_or_ge l xs.length with u|u
  · obtain ⟨b,c,B,cx,v⟩ := interior_of_cut reg C e lo h u
    exact (B.restore reg C cx e ih).down B.right cx v h
  exact (fact_iff_shape_of_len_lt (by simp;omega)).mpr (shape_smaller (fact_shape h) lo)

include reg in
theorem monotone_below (z : Ω) : MonotoneBelow z := by
  induction z using (show WellFounded ((· < ·) : Ω → Ω → Prop) from wellFounded_lt).induction with
  | h z ih =>
    intro x p C xp pz xs l lo h
    obtain ⟨a,B⟩ := cut_base p
    have k := B.greatest x C xp
    have low (t) (j : t ∈ xs) := (lo _ j).trans_le k
    exact (B.types reg low).mpr (down_to_cut reg ih B.cut (B.le.trans pz) low h)

include reg in
/-- No assumption on the size or reach of the cut, on the number of
crossings, on the intervening labels or on the arity. -/
theorem Cut.descend (C : Cut x) (xp : x ≤ p) (pz : p ≤ z)
    (lo : ∀ t ∈ xs, t < x) (h : Fact (xs ++ [z]) l) : Fact (xs ++ [p]) l :=
  monotone_below reg z C xp pz xs l lo h

include reg in
theorem NewAt.impossible (C : Cut q) (qd : q < d) (N : NewAt q d xs l) : False :=
  N.gone q le_rfl qd (Cut.descend reg C le_rfl qd.le N.lo N.here)

#print axioms interior_of_cut
#print axioms down_to_cut
#print axioms monotone_below
#print axioms Cut.descend
#print axioms NewAt.impossible

end LogicUnity.CrossRepo.ImageCoreCofinalLift
