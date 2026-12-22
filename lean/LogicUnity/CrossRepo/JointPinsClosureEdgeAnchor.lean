import LogicUnity.CrossRepo.JointPinsClosureEdgeWindow

/-!
# Anchoring children on the upper side of a pivot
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

theorem Pivot.under (D : Pivot z' d p j r) (h : p < u) (g : r < v)
    (A : ReachParent u v) : r ≤ u := by
  rcases D.at_pin with rfl|⟨_,B,_⟩
  · exact h.le
  exact le_of_not_gt fun k => B.gap _ h k (A.reach.lower k.le g.le)

theorem Pivot.cluster_base (D : Pivot (o) d p j r) (N : EarlierClear (o) d j)
    (R : Reach p j) (G : r ≤ v) (K : v < j) (M : AnyMotion (o) d v)
    (Q : ReachCofinal v v) : r = p := by
  rcases G.eq_or_lt with rfl|G
  · rcases D.at_pin with H|⟨_,A,_⟩
    · exact H
    obtain ⟨w,b,k,X⟩ := Q _ A.lt
    exact (A.gap _ b k X).elim
  exact D.no_cluster hreg N R G K M Q

variable (U : QuietObstruction q d t δ) (D : EdgeWindow (botElem hreg) d p j t δ)
variable (E : Pivot (botElem hreg) d p j r)
include U D E hreg

theorem EdgeWindow.anchor (G : r ≤ v) (K : v < j)
    (M : ChainActive (o) d v ∨ ∃ u, p ≤ u ∧ ChainActive (o) d u ∧ ReachParent u v)
    (N : ¬Step v) : AnchoredBefore d r v j := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases G.eq_or_lt with rfl|g
    · exact ⟨_,K,AnchorTest.base _ _⟩
    have g₀ := E.low.trans_lt g
    have R := D.parent.reach.lower g₀.le K.le
    have aux (u) (G : p < u) (B : r ≤ u) (L : u ≤ v) (Z : AnyMotion (o) d u)
        (W : ReachCofinal u u) : GuardTail d u t δ ∧ SpineTests d r u j := by
      have k := L.trans_lt K
      have H : r < u := B.lt_of_ne (by
        intro e
        subst u
        rcases E.at_pin with rfl|⟨_,A,_⟩
        · exact lt_irrefl _ G
        exact A.no_cofinal W)
      refine ⟨D.earlier.tail hreg D.bound k.le Z W,D.active.low.trans E.low,H,?_,?_⟩
      · intro w T
        exact lt_of_not_ge fun h => D.parent.gap _ G k (T.lower k.le h)
      intro b f h T
      exact ih _ (h.trans_le L) f.le (h.trans k)
        (.inl (ChainActive.before hreg (.inr Z) T (D.active.low.trans (E.low.trans f.le))))
        (no_step_of_reach T h)
    by_cases Q : ReachCofinal v v
    · rcases M with M|⟨_,_,_,A⟩
      · have X := M.resolve_left (D.active.low.trans_lt g₀).ne'
        obtain ⟨H,T⟩ := aux v g₀ g.le le_rfl X Q
        exact T.unrestricted hreg U H X
      obtain ⟨b,h,k,T⟩ := Q _ A.lt
      exact (A.gap _ h k T).elim
    have AA : ∃ u, p ≤ u ∧ ChainActive (o) d u ∧ ReachParent u v := M.elim (fun H => by
      obtain ⟨u,h,A⟩ := reach_parent_of_gap hreg R g₀ Q
      exact ⟨u,h,H.before hreg A.reach (D.active.low.trans h),A⟩) id
    obtain ⟨u,h,Y,A⟩ := AA
    obtain ⟨l,B,V⟩ := D.node hreg N K Y A h
    have pin (a) (L : u < a) (b : a ≤ v) (Z : AnyMotion (o) d u)
        (k) (P : DirectPin u a k) (W : a ⋖ k) (c : r < a) :
        AnchoredBefore d r a j := by
      have H : p < u := h.lt_of_ne (by
        intro e
        subst u
        exact c.not_ge (E.last _ L (b.trans_lt K) Z k P))
      obtain ⟨H',T⟩ := aux u H (E.under H g A) A.lt.le Z (P.cofinal L)
      exact T.sibling_child hreg U H' Z (D.ends _ (A.lt.trans K) Z) P L W
    rcases B.test with ⟨_,F⟩|⟨Z,k,P,W⟩
    · rcases h.eq_or_lt with rfl|h
      · exact ⟨_,V,F _ (E.lower g K.le)⟩
      have H := E.under h g A
      have I : EarlierSiblings (o) d v := fun _ b => D.ends _ (b.trans K)
      obtain ⟨b,T⟩ := I.pivot hreg A.lt
      suffices X : AnchoredBefore d r b j from X.trans (F _ T) (H.trans T.low) V
      rcases T.at_pin with rfl|⟨Z,P,k,Q,W⟩
      · exact ih _ A.lt H (A.lt.trans K) (.inl Y) (no_step_of_reach A.reach A.lt)
      exact pin _ P.lt T.high.le Z k Q W (H.trans_lt P.lt)
    exact pin _ A.lt le_rfl Z k P W g

#print axioms Pivot.cluster_base
#print axioms EdgeWindow.anchor

end LogicUnity.CrossRepo.JointPinsClosure
