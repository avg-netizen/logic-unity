import LogicUnity.CrossRepo.DotJointPinsReachLimitLocalFixedStamp

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitLocalCover
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitLocalOriginCap DotJointPinsReachLimitLocalFixedStamp
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d p q t δ j b r a : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
theorem pin_with_local_marker (U : QuietObstruction q d t δ) (e : E n x y)
    (V : y n < δ) (s : i < n) (h : d ≤ y i) (v : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (P : LocalMarker d p n x y)
    (S' : ChainStop d p (x i) (y n))
    (T : AnchorTest d p b a) (g : a < y n)
    {F : Finset Ω} (L : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ b ≤ f b := by
  classical
  obtain ⟨A,H,J⟩ := S'
  obtain ⟨B,K,W⟩ := T
  obtain ⟨D,Y,Q⟩ := P
  let G := {d,y i} ∪ (A ∪ (B ∪ (D ∪ F)))
  have Z : y i ∈ G := by simp [G]
  have I : F ⊆ G := fun _ m => by simp [G,m]
  have c := e.shape.right _ _ s le_rfl
  obtain ⟨f,N,R,_⟩ := U.local_respond e V s h v M G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m|m|m|m
    exacts [h.trans_lt c,c,H _ m,(K _ m).trans_lt g,Y _ m,L _ m])
  have X : Reach (f d) (f (y i)) := R.keep _ _ _ ((U.limit.reach hreg U.lt.le).2.lower h v)
    (fun _ _ => ⟨by simp [G],Z⟩)
  rw [N.pin _ s.le Z] at X
  have A' := J (fun _ m => by simp [G,m]) R X
  have P' := Q N R (fun _ m => by simp [G,m])
  have R' := R.restrict I
  exact ⟨f,⟨R'.mono,fun _ m => N.fix _ (I m),fun _ a m => N.pin _ a (I m),R'.bound,R'.keep⟩,
    W (fun _ m => by simp [G,m]) R A' P'⟩

include hreg in
theorem chain_cover_fixed_local (U : QuietObstruction q d t δ) (e : E n x y) (V : y n < δ)
    (H : j ≤ y n) (s : i < n)
    (D : ChainCover d p (x i) j δ) (S₀ : ChainStop d p (x i) (y n))
    (g : d ≤ p) (b : p ≤ x i) (k : x i < j) (v : j ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (P : LocalMarker d p n x y) : x i = y i := by
  classical
  obtain ⟨z,L,B,⟨a,G,T⟩,Q⟩ := D
  rcases le_or_gt (y i) z with r|r
  · exact Q e V s le_rfl r (B.trans_le H)
  have X := g.trans b
  have Y := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans X) (k.le.trans v)
  obtain ⟨f,R,Z⟩ := pin_with_local_marker hreg U e V s (X.trans (e.shape.le _ s.le)) Y M P
    S₀ T (G.trans_le H) (F:={z,y i}) (by
      intro a m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      exact m.elim (fun c => c.trans_lt (B.trans_le H))
        (fun c => c.trans_lt (e.shape.right _ _ s le_rfl)))
  exact (L.not_gt (Z.trans_lt ((R.mono _ (by simp) _ (by simp) r).trans_eq
    (R.pin _ s.le (by simp))))).elim

def RemoteStampSupply (d p j : Ω) :=
  ∀ ⦃c r⦄, SourcePivot d p c r → c ≤ j → p < r →
    ∀ k, r ⋖ k → ∃ b ≤ p, PinnedFrom d b r ∧ RelativeStamp b p r k

theorem local_remote_marker_from_supply
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (Supply : RemoteStampSupply d p j)
    (Pivot : SourcePivot d p c r) (CJ : c ≤ j)
    (e : E n x y) (V : y n < δ) (s : i < n) (Rx : r ≤ x i) (Xj : x i < j)
    (Y : y i ≤ t) (R : Reach p (y i)) (Remote : ¬Reach r (y i))
    (C : j ≤ y n) (N : j < y n ∨ ¬Step j)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Mark : SourceMark d p n x y) :
    LocalMarker d r n x y := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases Pivot.low.eq_or_lt with rfl|Pr
  · exact ordinary_mark_implies_local Mark.here
  have RY := (Rx.trans (e.shape.le _ s.le)).lt_of_ne fun h => Remote (h ▸ reach_refl _)
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder r
  obtain ⟨b,BP,Pin,St⟩ := Supply Pivot CJ Pr k K
  exact pivot_local_marker_of_fixed_stamp hreg U A D B Earlier Rows BP Pr Rx Xj Pin K
    (le_of_not_gt (K.2 RY)) St e V s R Y C N Md Mark

#print axioms pin_with_local_marker
#print axioms chain_cover_fixed_local
#print axioms local_remote_marker_from_supply
end LogicUnity.CrossRepo.DotJointPinsReachLimitLocalCover
