import LogicUnity.CrossRepo.ImageCoreCrossingSplitFailure

/-!
# One mixed row witnesses failure on an idempotent family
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
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

open Filter ImageCoreSignedRestart
variable {U : Ultrafilter (Ω → Ω)}

def spliceAt (c : Ω) (f g : Ω → Ω) (z : Ω) := if z < c then f z else g z

def Changed (c : Ω) (xs : List Ω) (l : ℕ) (f g : Ω → Ω) : Prop :=
  ¬ (Fact xs l ↔ Fact (xs.map (spliceAt c f g)) l)

structure SplitRow (F : Finset Ω) (b c : Ω) (xs : List Ω) (l : ℕ) : Prop where
  mem : ∀ z ∈ xs, z ∈ F
  strict : xs.Pairwise (· < ·)
  len : l+2 ≤ xs.length
  low : ∃ z ∈ xs, b ≤ z ∧ z < c
  upper : ∃ z ∈ xs, c ≤ z

theorem DeniedStep.error (n : DeniedStep reg a b F) (bc : b < c) (cs : c < S)
    (k : Copy b F f) (w : ∀ z ∈ F, f z < S) (p : ∀ z ∈ F, c ≤ z → c ≤ f z) :
    ∃ xs l, SplitRow F b c xs l ∧ Changed c xs l id f := by
  by_contra! h
  let L := F.filter (· < c)
  let R := F.filter (c ≤ ·)
  have lo (x) (i : x ∈ L) := (Finset.mem_filter.mp i).2
  have hi (x) (i : x ∈ R) := (Finset.mem_filter.mp i).2
  have eq : L ∪ R = F := by ext x; simp [L,R,← and_or_left,lt_or_ge x c]
  have m : MixedFactPreserved c f L R := by
    intro xs l t r u _ v
    rw [eq] at t
    by_cases j : ∃ z ∈ xs, b ≤ z ∧ z < c
    · exact not_not.mp (h xs l ⟨t,r,u,j,v⟩)
    have e (z) (i : z ∈ xs) : (if z < c then z else f z) = f z := by
      split
      next g => exact (k.2.1 z (t _ i) (lt_of_not_ge fun z' => j ⟨_,i,z',g⟩)).symm
      rfl
    rw [List.map_congr_left (f:=fun z => if z < c then z else f z) e]
    exact k.2.2 _ _ t
  have g := copy_splice_of_mixedFactPreserved lo hi (copy_mono_subset k (Finset.filter_subset ..))
    (fun _ i _ j => (lo _ i).trans_le (p _ (Finset.mem_filter.mp j).1 (hi _ j))) m
  rw [eq] at g
  apply n.2.2 _ (copy_param g (le_of_not_gt fun l => (cov_step reg _).2 bc l))
  intro z i
  split
  next l => exact l.trans cs
  exact w z i

theorem BlockSplit.event_high (u : BlockSplit reg b c U) (F : Finset Ω) :
    ∀ᶠ f in U.toFilter, ∀ z ∈ F, c ≤ z → c ≤ f z := by
  apply (eventually_all_finset F).mpr
  intro z _
  by_cases h : c ≤ z
  · exact (u.high z h).mono fun _ k _ => k
  exact Eventually.of_forall fun _ l => (h l).elim

omit [WellFoundedLT Ω] in
theorem SplitRow.finite (s : SplitRow F b c xs l) :
    (xs,l) ∈ (F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card+1) := by
  have k := sorted_test s.strict s.mem
  have h := (List.mem_sublists.mp (List.mem_toFinset.mp k)).length_le
  rw [Finset.length_sort] at h
  exact Finset.mem_product.mpr ⟨k,Finset.mem_range.mpr
    (show l < F.card+1 from by have := s.len;omega)⟩

theorem BlockSplit.uniform (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (n : DeniedStep reg a b F) :
    ∃ xs l, SplitRow F b c xs l ∧ ∀ᶠ f in U.toFilter, Changed c xs l id f := by
  by_contra! e
  let A := (F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card+1)
  have t : ∀ᶠ f in U.toFilter, ∀ i ∈ A, SplitRow F b c i.1 i.2 → ¬Changed c i.1 i.2 id f := by
    refine (eventually_all_finset A).mpr ?_
    intro i _
    by_cases h : SplitRow F b c i.1 i.2
    · exact (e _ _ h).mono fun _ k _ => k
    exact Eventually.of_forall fun _ j => (h j).elim
  obtain ⟨f,⟨k,w⟩,p,z⟩ := ((v F).and ((u.event_high reg F).and t)).exists
  obtain ⟨xs,l,r,h⟩ := n.error reg u.lt u.internal k w p
  exact z (xs,l) r.finite r h

#print axioms DeniedStep.error
#print axioms BlockSplit.event_high
#print axioms SplitRow.finite
#print axioms BlockSplit.uniform

end LogicUnity.CrossRepo.ImageCoreCofinalLift
