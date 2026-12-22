import LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorTop

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitLeftClosure
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlanFixed DotJointPinsReachLimitAllOriginFloor DotJointPinsReachLimitPlainRows
open DotJointPinsReachLimitRestoreOrigin
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ a w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

/-- Both movement and the entire positive row structure survive taking a
limit of inputs to the same successor-roof target, if the inputs reach
the limit. Arbitrary finite tests are fixed below the new input. -/
theorem direct_pin_left_closed (D : o < a) (W : a < w) (K : w ⋖ k)
    (C : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ DirectPin b w k) :
    DirectPin a w k := by
  have A : PinnedFrom (o) a w := DotJointPinsReachLimitOrigins.origins_closed K W D (by
    intro z Z
    obtain ⟨b,H,B,R,P⟩ := C _ Z
    exact ⟨b,H,B,(botElem_le hreg _).trans_lt H,B.trans W,_,P⟩)
  exact A.pin.choose_spec.pull (reach_refl _) W K

/-- If a nontrivial inner coordinate is the first point marked at a
cofinal root, a failed mark at the root supplies cofinally many genuine
origins pinning to the coordinate's *fixed image*. This produces a
second direct pin at that image whenever the image is above the root. -/
theorem image_of_first_mark_receives_pin
    (M : AnyMotion (o) d a) (_e : E n x y) (s : i < n)
    (K : (y i) ⋖ k) (KL : k < y n) (P : DirectPin a (y i) k)
    (W : a < y i) (X : a < x i)
    (Marks : ∀ z, PinnedFrom d z a → Marked (Response n x y E E) (y n) z z)
    (Co : ∀ z < a, ∃ b, z < b ∧ PinnedFrom d b a)
    (N : ¬Marked (Response n x y E E) (y n) a a)
    {p : Ω} (Kx : x i ⋖ p) :
    DirectPin a (x i) p := by
  classical
  have da := M.choose_spec.1
  apply direct_pin_left_closed hreg ((botElem_le hreg _).trans_lt da) X Kx
  intro z Z
  obtain ⟨b,H,T⟩ := Co _ Z
  obtain ⟨J,JL,JT⟩ := Marks _ T
  let F := {a,b,y i,k} ∪ J
  have LF (z) (m : z ∈ F) : z < y n := by
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl)|m
    exacts [W.trans (K.lt.trans KL),T.lt.trans (W.trans (K.lt.trans KL)),K.lt.trans KL,KL,JL _ m]
  have N' := N
  unfold Marked at N'
  push Not at N'
  obtain ⟨G,f,B',I,Fa⟩ := N' F LF
  have Pos : PosCopy (x n) (x 0) G f := ⟨B'.mono,B'.fix,B'.bound,B'.keep⟩
  have aG : a ∈ G := I (by simp [F])
  have bG : b ∈ G := I (by simp [F])
  have yG : y i ∈ G := I (by simp [F])
  have fB := JT _ _ B' (fun _ m => I (by simp [F,m]))
  have Fb := fB.trans_lt (Pos.mono _ bG _ aG T.lt)
  have Map := P.map Pos aG yG (I (by simp [F]))
  have Fy := B'.pin _ s.le yG
  rw [Fy] at Map
  have Fxa := Map.reach.lower Fa.le X.le
  exact ⟨f a,H.trans Fb,Fa,Fxa,Map.pull (reach_refl _) (Fa.trans X) Kx⟩

#print axioms direct_pin_left_closed
#print axioms image_of_first_mark_receives_pin
end LogicUnity.CrossRepo.DotJointPinsReachLimitLeftClosure
