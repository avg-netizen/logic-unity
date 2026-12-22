import LogicUnity.CrossRepo.JointPinsClosureSourceWindow

/-!
# Anchoring both a nested input and an independent child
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

variable (U : QuietObstruction q d t δ) (D : SourceWindow (botElem hreg) d p j t δ)
variable (E : SourcePivot d p c r)
include U D E hreg

theorem SourceWindow.anchor (C₀ : c ≤ j) (G : r ≤ v) (L : v < c)
    (M : ChainActive (o) d v ∨ ∃ u, p ≤ u ∧ ChainActive (o) d u ∧ ReachParent u v)
    (N : ¬Step v) : AnchoredBefore d r v j := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    have K := L.trans_le C₀
    rcases G.eq_or_lt with rfl|g
    · exact ⟨_,K,AnchorTest.base _ _⟩
    have g₀ := E.low.trans_lt g
    have R := D.parent.reach.lower g₀.le K.le
    have aux (u) (H : r < u) (B : u ≤ v) (Z : AnyMotion (o) d u)
        (W : ReachCofinal u u) : GuardTail d u t δ ∧ SpineTests d r u j := by
      have k := B.trans_lt K
      refine ⟨D.supply.guards _ k Z W,D.active.low.trans E.low,H,?_,?_⟩
      · intro w T
        exact lt_of_not_ge fun h => D.parent.gap _ (E.low.trans_lt H) k (T.lower k.le h)
      intro b f h T
      exact ih _ (h.trans_le B) f.le (h.trans (B.trans_lt L))
        (.inl (ChainActive.before hreg (.inr Z) T (D.active.low.trans (E.low.trans f.le))))
        (no_step_of_reach T h)
    by_cases Q : ReachCofinal v v
    · rcases M with M|⟨_,_,_,A⟩
      · have X := M.resolve_left (D.active.low.trans_lt g₀).ne'
        obtain ⟨H,T⟩ := aux v g le_rfl X Q
        exact T.unrestricted hreg U H X
      exact (A.no_cofinal Q).elim
    have AA : ∃ u, p ≤ u ∧ ChainActive (o) d u ∧ ReachParent u v := M.elim (fun H => by
      obtain ⟨u,h,A⟩ := reach_parent_of_gap hreg R g₀ Q
      exact ⟨u,h,H.before hreg A.reach (D.active.low.trans h),A⟩) id
    obtain ⟨u,h,Y,A⟩ := AA
    obtain ⟨l,B,V⟩ := D.node hreg N K Y A h
    have F₀ := D.clear hreg U
    have pin (a) (s : r < a) (f : u ≤ a) (k : a ≤ v)
        (b) (H : b ≤ u) (P : PinnedFrom d b a) : AnchoredBefore d r a j := by
      have W := E.source hreg F₀ D.active C₀ P s (k.trans_lt L)
      have Z := P.start hreg Y H f
      obtain ⟨H',T⟩ := aux b W (H.trans A.lt.le) Z P.cofinal
      exact D.supply.pinned T H' Z P
    by_cases T' : IncomingPin d v
    case neg =>
      have F := B.test.resolve_right T'
      rcases le_or_gt u r with z|z
      · exact ⟨_,V,F _ (E.change_parent hreg F₀ D.active C₀ h z g L.le)⟩
      obtain ⟨b,T⟩ := F₀.pivot hreg (fun _ l Z => D.supply.last_plain _ l Z _ K T') Y A.lt K.le A.reach
      suffices X : AnchoredBefore d r b j from X.trans (F _ T) (z.le.trans T.low) V
      rcases T.site with rfl|⟨a,s,P⟩
      · exact ih _ A.lt z.le (A.lt.trans L) (.inl Y) (no_step_of_reach A.reach A.lt)
      exact pin _ (z.trans_le T.low) T.low T.high.le a s P
    obtain ⟨b,P⟩ := T'
    have H := le_of_not_gt fun q => A.gap _ q P.lt P.reach
    exact pin _ g A.lt.le le_rfl b H P

#print axioms SourceWindow.anchor

end LogicUnity.CrossRepo.JointPinsClosure
