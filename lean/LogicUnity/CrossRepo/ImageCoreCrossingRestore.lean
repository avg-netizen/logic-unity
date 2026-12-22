import LogicUnity.CrossRepo.ImageCoreCrossingPull

/-!
# Restoring all upper points in reflections between components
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

/-- Earlier instances in the induction use the roof of the output,
which lies strictly below the source roof of the reflection. -/
def MonotoneBelow (z : Ω) : Prop :=
  ∀ {x p : Ω}, Cut x → x ≤ p → p ≤ z → ∀ (xs : List Ω) (l : ℕ),
    (∀ t ∈ xs, t < x) → Fact (xs ++ [z]) l → Fact (xs ++ [p]) l

include reg in
theorem NextCut.restore (B : NextCut b c) (C : Cut x) (cx : c ≤ x) (xz : x < z)
    (ih : ∀ y, y < z → MonotoneBelow y) : Transfers (stepUp reg b) c z x := by
  intro xs l ne lo r F lim
  obtain ⟨A,u,v,w⟩ := B.confined_support reg F
  obtain ⟨G,I,j,k⟩ := track_bases reg C lim
  let H := A ∪ G
  have sa : A ⊆ H := Finset.subset_union_left
  have sg : G ⊆ H := Finset.subset_union_right
  have sf := I.trans sg
  have low (t) (m : t ∈ H) : t < z := (Finset.mem_union.mp m).elim
    (fun i => (u _ i).trans_lt (cx.trans_lt xz)) (fun i => (j _ i).trans_lt xz)
  obtain ⟨g,h,m,e,a,o⟩ := bounded_refl
    (fun _ i => (lo _ i).2.trans (cx.trans_lt xz)) r low
  have Q : PosCopy (stepUp reg b) H g :=
    ⟨m,fun _ i q => e _ i (fun _ s => q.trans_le (lo _ s).1),fun _ _ s t => o _ _ t s⟩
  have fixed := Q.2.1 _ (sa v) (cov_step reg b).1
  have keep := w _ _ (posCopy_mono_subset Q sa) _ B.right (fixed.trans_lt B.lt)
  have J := posCopy_mono_subset Q sg
  obtain ⟨p,cp,px,S⟩ := (k _ _ J).pull J I B.right keep cx C
    (fun _ i t => ((lim _ i).not_ge t).elim)
  have bp := B.lt.le.trans cp
  have bound (y) (i : y ∈ H) (by' : b ≤ y) : b ≤ g y := by
    rcases by'.eq_or_lt with rfl|by'
    · exact fixed.ge
    exact (fixed.symm.trans_lt (m _ (sa v) _ i by')).le
  have M := Cut.preserve_high S.cut B.left bp
    (posCopy_mono_param (cov_step reg b).1.le Q) sf S.low bound
    (fun _ i t ys n l => ih _ (h _ (sf i)) S.cut t (S.high _ i t) ys n (fun _ j => (l _ j).2))
  let f (y : Ω) := if y < p then g y else y
  have small (y) (i : y ∈ F) : f y < x := by
    unfold f
    split
    · next q => exact (S.low _ i q).trans_le px
    exact lim _ i
  refine ⟨f,M.1,?_,?_,fun ys n old s => ⟨M.2.2 _ _ s old.1,?_⟩⟩
  · intro t i w
    have l := List.head_mem ne
    exact (if_pos ((w _ l).trans ((lo _ l).2.trans_le cp))).trans (e _ (sf i) w)
  · intro n a' b' i t j
    exact (if_pos ((lo _ (List.mem_of_getElem? t)).2.trans_le cp)).trans (a _ _ _ i t (sf j))
  intro y i
  obtain ⟨_,j,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? i)
  exact small _ (s _ j)

#print axioms NextCut.restore

end LogicUnity.CrossRepo.ImageCoreCofinalLift
