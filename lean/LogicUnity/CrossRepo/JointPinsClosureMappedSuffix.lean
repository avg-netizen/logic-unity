import LogicUnity.CrossRepo.JointPinsClosureProperCut

/-!
# Moving a fixed lower anchor to a restoring position

A suffix may be mapped after dropping its fixed prefix.
To restore that prefix it suffices to get responses fixing
the cut on the resulting suffix. If the image anchor already
lies above the cut, those responses need no further change.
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



variable {F : Finset Ω} {f : Ω → Ω} {r : Ω}

theorem through_head (e : E n x y) (A : x 0 = y 0) (l : b ≤ x 0) :
    FixThrough b n x y := by
  intro F low
  obtain ⟨g,H⟩ := e.respond F low
  refine ⟨g,H,?_⟩
  intro z m k
  rcases (k.trans l).eq_or_lt with h|h
  · have p := h.trans A
    exact (congrArg g p).trans ((H.pin _ (Nat.zero_le _) (p ▸ m)).trans h.symm)
  exact H.fix _ m h

include hreg in
theorem mapped_suffix (P : PosCopy a r F f)
    (e : E n x y) (m : On F n x y) (T : FixThrough d n x y)
    (D' : d ∈ F) (B : b ∈ F) (h' : d ≤ b) (w' : b ≤ f b)
    (k : b < x n) (L0 : x 0 ≤ b) (D : ∀ i < n, x i ≤ b → x i = y i)
    (I : ∀ m X Y, E m X Y → X 0 = f d → Y 0 = f d →
      X m = f (x n) → Y m = f (y n) → FixThrough b m X Y) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder b
  obtain ⟨s,j,lo,hi⟩ := first_high e (le_of_not_gt (w.2 k))
  have h : s+(n-s) = n := by omega
  have J := T.suffix e j (h'.trans_lt (w.lt.trans_le (hi _ le_rfl j)))
  have W : E (n-s+1) (cons (f d) (fun i => f (x (s+i)))) (cons (f d) (fun i => f (y (s+i)))) := by
    have A := P.keep _ _ _ J (by
      rintro (_|i) l
      · exact ⟨D',D'⟩
      exact m _ (show s+i ≤ n by omega))
    refine A.congr ?_ ?_ <;> rintro (_|i) l <;> rfl
  have O := restore_order P.mono B w'
  refine unfold_E.mpr ⟨image_shape e.shape O m,?_⟩
  intro G low
  have l := k.trans_le (e.shape.le _ le_rfl)
  have x' : restoreThrough b f (x n) = f (x n) := if_neg k.not_ge
  have y' : restoreThrough b f (y n) = f (y n) := if_neg l.not_ge
  have X : cons (f d) (fun i => f (x (s+i))) (n-s+1) = f (x n) := by simp only [cons,h]
  have Y : cons (f d) (fun i => f (y (s+i))) (n-s+1) = f (y n) := by simp only [cons,h]
  obtain ⟨g,H,K⟩ := I _ _ _ W rfl rfl X Y G
    (fun _ j => (low _ j).trans_eq (y'.trans Y.symm))
  refine ⟨g,H.mono,?_,?_,?_,H.keep⟩
  · intro z i u
    change z < restoreThrough b f (x 0) at u
    rw [show restoreThrough b f (x 0) = x 0 from if_pos L0] at u
    exact K _ i (u.le.trans L0)
  · intro i k n'
    have k' := k.lt_of_ne fun l => (low _ n').ne (congrArg (restoreThrough b f ∘ y) l)
    change restoreThrough b f (y i) ∈ G at n'
    change g (restoreThrough b f (y i)) = restoreThrough b f (x i)
    rcases lt_or_ge i s with r|r
    · have b' := w.le_of_lt (lo _ r)
      have v := D _ k' b'
      rw [← v,show restoreThrough b f (x i) = x i from if_pos b'] at n' ⊢
      exact K _ n' b'
    have a' := w.lt.trans_le (hi _ r k)
    have b' := a'.trans_le (e.shape.le _ k)
    rw [show restoreThrough b f (y i) = f (y i) from if_neg b'.not_ge] at n' ⊢
    rw [show restoreThrough b f (x i) = f (x i) from if_neg a'.not_ge]
    have t : s+(i-s) = i := by omega
    have p := H.pin (i-s+1) (by omega) (by simpa only [cons,t] using n')
    simpa only [cons,t] using p
  exact fun _ m => (H.bound _ m).trans_eq (X.trans x'.symm)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.mapped_suffix
