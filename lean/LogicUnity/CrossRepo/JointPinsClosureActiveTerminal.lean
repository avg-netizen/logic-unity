import LogicUnity.CrossRepo.JointPinsClosureActiveLast

/-!
# Terminal movements reduced to active proper movements

An exact image supplied by the floor dichotomy gives a last proper
coordinate. Both its input and output belong to the predecessor-closed
support, so after restoring the augmented row the extra pin can be dropped.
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


open JointPinsSuccInsertInduction (insertAt insertAt_lt insertAt_self insertAt_gt
  E_dropAt dropAt_lt dropAt_ge)
variable {r z' v : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

theorem ActiveCopy.moved_pin (B : ActiveCopy (o) q p d c r F f)
    (D : OpenSlide (o) q p a) (R : EntryRule (o) q p d)
    (e : E n x y) (M : On F n x y) (j : i < n)
    (U : ActivePin (o) q (x i)) (k : x i < y i) :
    E n (activeReset (o) q f ∘ x) (activeReset (o) q f ∘ y) := by
  by_cases Y : ActivePin (o) q (y i)
  · exact B.moving hreg D R e M (D.moving hreg e j Y.1 k) Y
  exact B.outgoing hreg D e M j U Y

theorem ActiveCopy.exact_last (B : ActiveCopy (o) q p d c r F f)
    (D : OpenSlide (o) q p a) (R : EntryRule (o) q p d)
    (e : E n x y) (M : On F n x y) (O : OutsideActive (o) q n x y)
    (U : ActivePin (o) q (x n)) (j : 0 < n)
    (l : x n ≤ z') (w : z' ⋖ y n) (g : q ≤ v) (h : v < x n)
    (A : ExactImage n x y v z') :
    E n (activeReset (o) q f ∘ x) (activeReset (o) q f ∘ y) := by
  have L (i) (k : i < n) : x i < v := (lt_of_not_ge fun m =>
    (O _ k).1 (U.lower m (e.shape.left _ _ k le_rfl).le)).trans_le g
  have k := h.trans_le l
  have E' := insert_last e j h L k.le w.lt (by
    intro T low
    obtain ⟨g,H,Z⟩ := A T low
    exact ⟨g,H,fun _ => Z⟩)
  have V := U.lower g h.le
  have T := Nat.lt_succ_self n
  have W : On F (n+1) (insertAt n v x) (insertAt n z' y) := by
    intro i m
    rcases m.eq_or_lt with rfl|m
    · rw [insertAt_gt T,insertAt_gt T]
      exact M _ le_rfl
    rcases (Nat.le_of_lt_succ m).eq_or_lt with rfl|s
    · rw [insertAt_self,insertAt_self]
      exact ⟨B.closed.interval U.1 (M _ le_rfl).1 g h.le,B.closed _ (M _ le_rfl).2 _ w⟩
    rw [insertAt_lt s,insertAt_lt s]
    exact M _ s.le
  have K := B.moved_pin hreg D R E' W T (by simpa using V) (by simpa using k)
  have Z := E_dropAt K j le_rfl
  refine Z.congr ?_ ?_ <;> intro i m <;> rcases m.eq_or_lt with rfl|m
  · simp
  · simp [m]
  · simp
  simp [m]

theorem ActiveCopy.terminal (B : ActiveCopy (o) q p d c r F f)
    (D : OpenSlide (o) q p a) (R : EntryRule (o) q p d)
    (e : E n x y) (M : On F n x y) (O : OutsideActive (o) q n x y) :
    E n (activeReset (o) q f ∘ x) (activeReset (o) q f ∘ y) := by
  let g := activeReset (o) q f
  have J (u : g (x n) = f (x n)) :
      E n (g ∘ x) (g ∘ y) := B.toRootMap.last_active e M O (by
    rw [show activeReset (o) q f (x n) = (f ∘ x) n from u,Function.update_eq_self]
    exact B.copy.keep _ _ _ e M)
  by_cases U : ActivePin (o) q (x n)
  case neg => exact J (active_out U)
  rcases U.1.le.eq_or_lt with z|k
  · exact J ((active_in U).trans (z.symm.trans
      ((congrArg f z.symm).trans B.fixed).symm))
  rcases (e.shape.le _ le_rfl).eq_or_lt with h|h
  · exact B.equal_last hreg D e M O (h ▸ U) h
  have j : 0 < n := by
    by_contra! l
    obtain rfl := Nat.eq_zero_of_le_zero l
    exact U.1.no_reach k h (e.congr
      (by intro i m; interval_cases i; rfl) (by intro i m; interval_cases i; rfl))
  rcases (D.floor hreg).terminal hreg U.1 e h with V|⟨z,v,l,w,u,h,A⟩
  · have W := image_shape e.shape (active_order (o) B.toRootMap) M
    refine B.toRootMap.last_active e M O ?_
    rw [active_in U]
    exact restore_compressed_end e k V B.copy M B.root B.fixed
      (((active_in U).ge.trans (W.le _ le_rfl)).trans
        (B.toRootMap.active_le (o) (M _ le_rfl).2))
  exact B.exact_last hreg D R e M O U j l w u h A

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ActiveCopy.terminal
