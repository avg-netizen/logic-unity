import LogicUnity.CrossRepo.JointPinsClosureSourceStop

/-!
# Protecting a pinned input when it lies above intermediate reach predecessors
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

/-- The responding copy may raise the origin b. If the tested
input then fell, the raised origin would itself be a pinned
moving accumulation strictly below that input. -/
theorem ClearLimits.stamp (G : ClearLimits (o) d j)
    (N : PinInitial (o) d j) (M : AnyMotion (o) d b) (P : PinnedFrom d b v)
    (K : v ⋖ k) (B : v < j) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ k) ∧ ∀ ⦃F s a f⦄, A ⊆ F → PosCopy s a F f →
      b ≤ f b → ∀ w, Reach (f b) w → v ≤ w → v ≤ f v := by
  classical
  have Y := P.pin.choose_spec.pull (reach_refl _) P.lt K
  obtain ⟨A,L,T⟩ := stamp_below hreg (N _ (P.lt.trans B) M) B Y P.lt K
  refine ⟨{b,v,k} ∪ A,?_,?_⟩
  · intro z i
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with (rfl|rfl|rfl)|i
    exacts [P.lt.le.trans K.le,K.le,le_rfl,L _ i]
  intro F s a f I R H w W X
  rcases H.eq_or_lt with e|e
  · exact T (fun _ m => I (by simp [m])) R e.symm
  have b' : b ∈ F := I (by simp)
  have v' : v ∈ F := I (by simp)
  have Q := (Y.map R b' v' (I (by simp))).cofinal (R.mono _ b' _ v' P.lt)
  apply le_of_not_gt
  intro fv
  have h := (R.mono _ b' _ v' P.lt).trans fv
  have U := P.trim hreg e (W.lower h.le X)
  exact G _ (h.trans B) (U.active hreg M) Q ⟨_,U⟩

theorem ClearLimits.mark (G : ClearLimits (o) d j)
    (N : PinInitial (o) d j) (M : AnyMotion (o) d b) (P : PinnedFrom d b v)
    (K : v ⋖ k) (B : v < j) (e : E n x y) (s : i < n)
    (g : v ≤ x i) (R : Reach b (y i)) (W : k < y n)
    (L : Marked (Response n x y E E) (y n) b b) :
    Marked (Response n x y E E) (y n) v v := by
  classical
  obtain ⟨A,H,T⟩ := G.stamp hreg N M P K B
  obtain ⟨D,Q,Y⟩ := L
  let F' := {b,y i} ∪ (A ∪ D)
  refine ⟨F',?_,?_⟩
  · intro a m
    simp only [F',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m|m
    exacts [P.lt.trans (K.lt.trans W),e.shape.right _ _ s le_rfl,(H _ m).trans_lt W,Q _ m]
  intro F f V I
  have Z : PosCopy (x n) (x 0) F f := ⟨V.mono,V.fix,V.bound,V.keep⟩
  have J : y i ∈ F := I (by simp [F'])
  have U : Reach (f b) (f (y i)) := V.keep _ _ _ R
    (fun _ _ => ⟨I (by simp [F']),J⟩)
  exact T (fun _ m => I (by simp [F',m])) Z
    (Y _ _ V (fun _ m => I (by simp [F',m]))) _ U (g.trans_eq (V.pin _ s.le J).symm)

theorem SpineTests.source_child (U : QuietObstruction q d t δ) (D : GuardTail d b t δ)
    (T : SpineTests d p b c) (M : AnyMotion (o) d b)
    (G : ClearLimits (o) d c) (N : PinInitial (o) d c)
    (P : PinnedFrom d b v) : AnchoredBefore d p v c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
  have X (z) (R : Reach b z) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans D.low).le D.bound) R)
  obtain ⟨l,V⟩ := bounded_reach_top X
  have L := T.low V.1
  have B := le_of_not_gt (K.2 (D.taller hreg U M P.pin.choose_spec P.lt V))
  have r := K.lt.trans_le B |>.trans L
  obtain ⟨A,A₁,A₂⟩ := G.stamp hreg N M P K r
  obtain ⟨a,W,G₀,H,Y⟩ := T.unrestricted hreg U D M
  obtain ⟨z,R,B₀,Q,Z⟩ := T.last hreg U D M V
  let F' := {b,l} ∪ (G₀ ∪ (B₀ ∪ A))
  apply ClusterBound.anchor _ (K.lt.trans (B.trans_lt L))
  refine ⟨F',?_,?_⟩
  · intro x i
    simp only [F',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with (rfl|rfl)|i|i|i
    exacts [T.low (reach_refl _),L,(H _ i).trans_lt W,(Q _ i).trans_lt R,
      (A₁ _ i).trans_lt (B.trans_lt L)]
  intro F s f I P' fd fp
  have fb := Y (fun _ i => I (by simp [F',i])) P' fd fp
  have fl := Z (fun _ i => I (by simp [F',i])) P' fd fp
  have U' : Reach (f b) (f l) := P'.keep _ _ _ (show Reach b l from V.1)
    (fun _ _ => ⟨I (by simp [F']),I (by simp [F'])⟩)
  exact A₂ (fun _ i => I (by simp [F',i])) P' fb _ U' (K.le.trans (B.trans fl))

#print axioms ClearLimits.stamp
#print axioms ClearLimits.mark
#print axioms SpineTests.source_child

end LogicUnity.CrossRepo.JointPinsClosure
