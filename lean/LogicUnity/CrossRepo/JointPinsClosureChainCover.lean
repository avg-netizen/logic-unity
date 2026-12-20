import LogicUnity.CrossRepo.JointPinsClosureRootRowRegion

/-!
# Finite tests for an interval covered by reaches of varying lengths
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

/-- In addition to keeping p above itself, copies can move the lower
start d anywhere through p. -/
def AnchorTest (d p z b : Ω) :=
  ∃ A : Finset Ω, (∀ v ∈ A, v ≤ b) ∧ ∀ ⦃F s f⦄, A ⊆ F → PosCopy s d F f →
    f d ≤ p → p ≤ f p → z ≤ f z

def AnchoredBefore (d p z j : Ω) := ∃ b, b < j ∧ AnchorTest d p z b

theorem AnchorTest.base (d p : Ω) : AnchorTest d p p p :=
  ⟨∅,by simp,fun {_ _ _} _ _ _ => id⟩

theorem AnchorTest.trans (T : AnchorTest d p u a) (G : AnchorTest d u v b)
    (h : p ≤ u) : AnchorTest d p v (max a b) := by
  classical
  obtain ⟨A,L,M⟩ := T
  obtain ⟨B,N,K⟩ := G
  refine ⟨A ∪ B,?_,?_⟩
  · intro _ m
    exact (Finset.mem_union.mp m).elim (fun z => (L _ z).trans (le_max_left _ _))
      (fun z => (N _ z).trans (le_max_right _ _))
  intro F s f I P D H
  exact K (fun _ m => I (Finset.mem_union_right _ m)) P (D.trans h)
    (M (fun _ m => I (Finset.mem_union_left _ m)) P D H)

theorem RelativeBlock.anchor (T : RelativeBlock p u b) (d : Ω) : AnchorTest d p u b := by
  obtain ⟨A,L,M⟩ := T
  refine ⟨A,L,?_⟩
  intro F s f I P _ G
  exact M F I _ _ _ P G

theorem AnchoredBefore.trans (T : AnchoredBefore d p u j) (G : AnchorTest d u v b)
    (h : p ≤ u) (V : b < j) : AnchoredBefore d p v j := by
  obtain ⟨_,L,M⟩ := T
  exact ⟨_,max_lt L V,M.trans G h⟩

/-- The endpoint z provides a lower bound for crossing pairs.
Inside the interval ending at z, higher rows already agree. -/
def ChainCover (d p x j δ : Ω) :=
  ∃ z, x ≤ z ∧ z < j ∧ AnchoredBefore d p z j ∧
    ∀ ⦃n : ℕ⦄ ⦃X Y : ℕ → Ω⦄ ⦃i : ℕ⦄, E n X Y → Y n < δ →
      i < n → x ≤ X i → Y i ≤ z → z < Y n → X i = Y i

theorem ChainCover.self (T : AnchoredBefore d p u j) (h : u < j) :
    ChainCover d p u j δ :=
  ⟨u,le_rfl,h,T,fun {_ _ _ _} e _ s g b _ => (e.shape.le _ s.le).antisymm (b.trans g)⟩

theorem ChainCover.next (T : ChainCover d p u j δ) (H : u ⋖ v) (G : v < j) (L : p ≤ u) :
    ChainCover d p v j δ := by
  obtain ⟨z,k,r,M,Q⟩ := T
  rcases k.eq_or_lt with rfl|k
  · have W := ((RelativeBlock.base _).enlarge H.le).next H le_rfl
    exact .self (M.trans (W.anchor _) L G) G
  exact ⟨z,le_of_not_gt (H.2 k),r,M,
    fun {_ _ _ _} e V s g => Q e V s (H.le.trans g)⟩

/-- A test below the current roof c. When the image of d reaches a
particular output u, the test puts that image at or below p. -/
def ChainStop (d p u c : Ω) :=
  ∃ A : Finset Ω, (∀ v ∈ A, v < c) ∧ ∀ ⦃F s f⦄, A ⊆ F → PosCopy s d F f →
    Reach (f d) u → f d ≤ p

theorem ChainStop.base (d p c : Ω) : ChainStop d p p c := by
  refine ⟨∅,by simp,?_⟩
  intro F s f _ _ h
  exact reach_le h

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.AnchorTest.trans
#print axioms LogicUnity.CrossRepo.JointPinsClosure.AnchoredBefore.trans
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainCover.next
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainStop.base
