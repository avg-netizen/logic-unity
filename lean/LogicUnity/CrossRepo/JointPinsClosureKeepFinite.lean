import LogicUnity.CrossRepo.JointPinsClosureFixLayer

/-!
# Restoring a row with a finite proper pin

A copied anchor supplies responses fixing the entire finite layer.
They also serve the target row, since every changed proper pin is a
fixed pair in that layer. The two terminal entries remain unchanged.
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


variable {F : Finset Ω} {f : Ω → Ω} {i : ℕ} {X Y : ℕ → Ω}

theorem FixLayer.exchange (D : FixLayer q n X Y) (h : Shape n x y)
    (L : x n = X n) (U : y n = Y n)
    (k : x 0 ≤ X 0 ∨ NearLayer q (x 0))
    (J : ∀ j < n, x j = X j ∧ y j = Y j ∨ x j = y j ∧ NearLayer q (y j)) :
    E n x y := by
  refine unfold_E.mpr ⟨h,?_⟩
  intro F low
  obtain ⟨f,H,M⟩ := D F (fun _ m => (low _ m).trans_eq U)
  refine ⟨f,H.mono,?_,?_,fun _ m => (H.bound _ m).trans_eq L.symm,H.keep⟩
  · intro z m e
    exact k.elim (fun v => H.fix _ m (e.trans_le v)) (fun h => M _ m (h.down e.le))
  intro j r m
  have d := r.lt_of_ne fun e => (low _ m).ne (congrArg y e)
  rcases J _ d with ⟨a,b⟩|⟨a,b⟩
  · rw [b,a]
    exact H.pin _ r (b ▸ m)
  exact (M _ m b).trans a.symm

include hreg in
theorem Based.keep_finite (B : Based q a F f) (D : LongRigid (o) q)
    (A : AnchorThrough q a) (J : ∀ r < a, ResetsAt q r)
    (e : E n x y) (M : On F n x y) (v : ¬NearLayer q (y n))
    (j : i < n) (U : FiniteLayer q (y i)) :
    E n (backTo q f ∘ x) (backTo q f ∘ y) := by
  classical
  obtain ⟨s,k,P,L,N⟩ := D.anchor hreg e j U v
  have K {r} (d : r ≤ n) := anchor_unmoved k L N d
  have t : ¬NearLayer q (x n) := by
    have b := (P.le.trans_eq L.symm).trans_lt (e.shape.left _ _ k le_rfl)
    intro h
    exact v ((K le_rfl (h.resolve_left b.not_gt)) ▸ h)
  have W := B.copy.keep _ _ _ N (by
    intro r h
    by_cases d : r = s
    · simp [d,B.root]
    rw [Function.update_of_ne d,Function.update_of_ne d]
    exact M _ h)
  let X := f ∘ Function.update x s q
  let Y := f ∘ Function.update y s q
  have Y' : Y n = f (y n) := by simp [Y,k.ne']
  have X' : X n = f (x n) := by simp [X,k.ne']
  have l := Y'.trans_lt (B.copy.bound _ (M _ le_rfl).2)
  have H := A.finite hreg D W k (by simp [B.fixed]) (by simp [B.fixed]) l
    (J _ ((W.shape.le _ le_rfl).trans_lt l))
  refine H.exchange (image_shape e.shape B.mono M) ((back_high t).trans X'.symm)
    ((back_high v).trans Y'.symm) ?_ ?_
  · by_cases z : NearLayer q (x 0)
    · exact .inr (by simpa only [Function.comp_apply,back_low z])
    have r : 0 ≠ s := fun b => z (by rw [b,L]; exact .inr P)
    exact .inl (by simp [back_high z,r])
  intro b u
  by_cases d : FiniteLayer q (y b)
  · right
    have Z := K u.le (D.pass hreg e u d)
    have r : NearLayer q (y b) := .inr d
    simp only [Function.comp_apply,Z,back_low r,true_and]
    exact r
  have a : b ≠ s := fun h => d (h.symm ▸ P)
  have x' : backTo q f (x b) = f (x b) :=
    B.eq (M _ u.le).1 (fun _ r => (d ((K u.le r) ▸ r)).elim)
  have y' : backTo q f (y b) = f (y b) := B.eq (M _ u.le).2 (fun _ r => (d r).elim)
  left
  simp [x',y',a]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Based.keep_finite
