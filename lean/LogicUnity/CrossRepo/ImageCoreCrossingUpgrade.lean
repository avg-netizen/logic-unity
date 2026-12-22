import LogicUnity.CrossRepo.ImageCoreCrossingHit

/-!
# Preserving all lower parameters at a loss limit by induction on the upper support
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

/-- Positive terminal information at d eventually holds below d
on every fixed finite lower support. -/
def EventuallyBelow (d : Ω) : Prop :=
  ∀ F : Finset Ω, (∀ x ∈ F, x < d) → ∃ b < d, ∀ t, b < t → t < d → Tests F d t

/-- The upper part is copied first. At each of its entries the induction
hypothesis gives agreement of all terminal facts with d. -/
theorem LossLimit.paste (L0 : LossLimit reg d) (C : Cut d) (E : EventuallyBelow d)
    (dx : d ≤ x) (V : Local T d x) (ih : ∀ t, d ≤ t → t < x → Reach d t) :
    Reach d x := by
  classical
  refine ⟨dx,?_⟩
  intro A lim
  let F := A.filter (· < d)
  let G := A.filter (d ≤ ·)
  have I : A ⊆ F ∪ G := by
    intro z j
    simp [F,G,j,lt_or_ge z d]
  have lo (z) (j : z ∈ F) := (Finset.mem_filter.mp j).2
  have hi (z) (j : z ∈ G) := (Finset.mem_filter.mp j).2
  obtain ⟨p,k,m⟩ := E F lo
  let R := insert p F
  have ne : R.Nonempty := Finset.insert_nonempty _ _
  have jd : R.max' ne < d := (Finset.mem_insert.mp (R.max'_mem ne)).elim
    (fun w => w.trans_lt k) (lo _)
  obtain ⟨q,a,l,U⟩ := L0 _ jd
  obtain ⟨H,s,i,u⟩ := U.guard reg
  have J : ∀ t ∈ H ∪ G, t < x := by
    intro t j
    exact (Finset.mem_union.mp j).elim (fun w => ((s _ w).trans_lt l).trans_le dx)
      (fun w => lim _ (Finset.mem_filter.mp w).1)
  obtain ⟨f,Q,y⟩ := V _ J
  have sub : G ⊆ H ∪ G := Finset.subset_union_right
  have r : q ≤ f q := u f (posCopy_mono_subset Q Finset.subset_union_left)
  have high (t) (j : t ∈ G) : R.max' ne < f t :=
    (a.trans_le r).trans (Q.1 _ (Finset.mem_union_left _ i) _ (sub j) (l.trans_le (hi _ j)))
  have low (t) (j : t ∈ G) := y _ (sub j)
  have S := posCopy_mono_subset Q sub
  have A' : PosCopy d G f := ⟨S.1,fun _ j v => (v.not_ge (hi _ j)).elim,S.2.2⟩
  have Z (t) (j : t ∈ G) : Tests F t (f t) := by
    have e := C.low_type lo (ih t (hi _ j) (J _ (sub j))) (hi _ j) le_rfl
    rw [Tests,e]
    exact m (f t) ((R.le_max' _ (Finset.mem_insert_self ..)).trans_lt (high _ j)) (low _ j)
  have h := C.paste lo hi
    (fun _ j _ i => (R.le_max' _ (Finset.mem_insert_of_mem j)).trans_lt (high _ i)) A' Z
  refine ⟨_,posCopy_mono_subset h I,?_⟩
  intro z j
  split
  · assumption
  · exact low _ (Finset.mem_filter.mpr ⟨j,le_of_not_gt (by assumption)⟩)

theorem LossLimit.upgrade (K : LossLimit reg d) (C : Cut d) (E : EventuallyBelow d)
    (dx : d ≤ x) (V : Local T d x) : Reach d x := by
  induction x using (show WellFounded ((· < ·) : Ω → Ω → Prop) from wellFounded_lt).induction with
  | h x ih =>
    exact K.paste reg C E dx V (fun _ t l => ih _ l t (V.mono le_rfl le_rfl l.le))

theorem LossLimit.core (K : LossLimit reg d) (C : Cut d) (E : EventuallyBelow d)
    (m : PosCovers T d) : PosCoreI d := by
  intro F
  let G := insert d F
  have n : G.Nonempty := Finset.insert_nonempty _ _
  have k := cov_step reg (G.max' n)
  have h := (G.le_max' _ (Finset.mem_insert_self ..)).trans_lt k.1
  exact (K.upgrade reg C E h.le (Local.of_covers m)).2 F
    (fun _ j => (G.le_max' _ (Finset.mem_insert_of_mem j)).trans_lt k.1)

#print axioms LossLimit.paste
#print axioms LossLimit.upgrade
#print axioms LossLimit.core

end LogicUnity.CrossRepo.ImageCoreCofinalLift
