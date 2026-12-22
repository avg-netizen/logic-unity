import LogicUnity.CrossRepo.JointPinsClosureSourceRow

/-!
# Bounding a response from every relevant origin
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

include hreg in
theorem ChainCover.fixed (U : QuietObstruction q d t δ) (e : E n x y) (V : y n < δ)
    (H : j ≤ y n) (s : i < n)
    (D : ChainCover d p (x i) j δ) (S₀ : ChainStop d p (x i) (y n))
    (g : d ≤ p) (b : p ≤ x i) (k : x i < j) (v : j ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (P : Marked (Response n x y E E) (y n) p p) : x i = y i := by
  classical
  obtain ⟨z,L,B,⟨a,G,T⟩,Q⟩ := D
  rcases le_or_gt (y i) z with r|r
  · exact Q e V s le_rfl r (B.trans_le H)
  have X := g.trans b
  have Y := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans X) (k.le.trans v)
  obtain ⟨f,R,Z⟩ := ChainStop.pin hreg U e V s (X.trans (e.shape.le _ s.le)) Y M P
    S₀ T (G.trans_le H) (F:={z,y i}) (by
      intro a m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      exact m.elim (fun c => c.trans_lt (B.trans_le H))
        (fun c => c.trans_lt (e.shape.right _ _ s le_rfl)))
  exact (L.not_gt (Z.trans_lt ((R.mono _ (by simp) _ (by simp) r).trans_eq
    (R.pin _ s.le (by simp))))).elim

theorem SourcePivot.mark (D : SourcePivot d p c r) (B : c ≤ j)
    (G : ClearLimits (o) d j) (N : PinInitial (o) d j) (Y : ChainActive (o) d p)
    (e : E n x y) (s : i < n) (g : r ≤ x i) (R : Reach p (y i))
    (H : j ≤ y n) (Z : j < y n ∨ ¬Step j) (M : SourceMark d p n x y) :
    Marked (Response n x y E E) (y n) r r := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases D.site with rfl|⟨b,L,P⟩
  · exact M.here
  have X := D.high.trans_le B
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder r
  have V := le_of_not_gt (K.2 X)
  have l := V.eq_or_lt.elim (fun e => e.trans_lt (Z.resolve_right (fun r => r ⟨_,e ▸ K⟩)))
    (fun h => h.trans_le H)
  have A := P.start hreg Y L D.low
  refine G.mark hreg N A P K X e s g (reach_trans (P.reach.lower L D.low) R) l ?_
  rcases L.eq_or_lt with rfl|L
  · exact M.here
  exact M.prior _ (P.trim hreg L (R.lower D.low (g.trans (e.shape.le _ s.le))))

def SourceMarkers (d p j : Ω) :=
  ∀ ⦃c r⦄, SourcePivot d p c r → c ≤ j →
    ∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄ ⦃i : ℕ⦄, E n x y → i < n → r ≤ x i → Reach p (y i) →
      j ≤ y n → (j < y n ∨ ¬Step j) → SourceMark d p n x y →
      Marked (Response n x y E E) (y n) r r

structure SourceBefore (z d p j δ : Ω) : Prop where
  markers : SourceMarkers d p j
  active : ChainActive z d p
  cover : ∀ x, p ≤ x → x < j → ∃ b v, b ≤ j ∧ SourcePivot d p b v ∧ v ≤ x ∧
    ChainCover d v x j δ
  stop : ∀ u, p ≤ u → u < j → ∀ c, j ≤ c → (j < c ∨ ¬Step j) → ChainStop d p u c
  right_before : ∀ r, SourcePivot d p j r → ChainBefore d r j δ

variable (U : QuietObstruction q d t δ) (D : SourceBefore (botElem hreg) d p j δ)
include U D hreg

theorem SourceBefore.fixed (e : E n x y) (V : y n < δ)
    (H : j ≤ y n) (N : j < y n ∨ ¬Step j) (s : i < n)
    (g : d ≤ p) (b : p ≤ x i) (k : x i < j) (v : j ≤ t) (R : Reach p (y i))
    (M : Marked (Response n x y E E) (y n) d d) (P : SourceMark d p n x y) :
    x i = y i := by
  obtain ⟨c,a,Y,F,g₀,W⟩ := D.cover _ b k
  exact W.fixed hreg U e V H s ((D.stop _ b k _ H N).raise_target F.low)
    (g.trans F.low) g₀ k v M (D.markers F Y e s g₀ R H N P)

#print axioms ChainCover.fixed
#print axioms SourcePivot.mark
#print axioms SourceBefore.fixed

end LogicUnity.CrossRepo.JointPinsClosure
