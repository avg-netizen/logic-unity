import LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorTail
import LogicUnity.CrossRepo.DotJointPinsReachLimitOriginReset

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitChildKeep
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitPlainRows DotJointPinsReachLimitRestoreOrigin
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d q t δ v l k c : Ω}
variable {F : Finset Ω} {f : Ω → Ω} {s' : Ω}
variable {n i : ℕ} {x y : ℕ → Ω}

/-- Singleton origin plus noncofinality is enough for the marked row
step at a child, with no restriction on limits earlier on its branch. -/
theorem singleton_child_agreement (P : OneOrigin d b v)
    (W : ¬ReachCofinal v v) (K : v ⋖ k) (R : SourceRow (o) d v t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (H : Reach v (y i)) (B : y i ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Mb : Marked (Response n x y E E) (y n) b b) :
    Marked (Response n x y E E) (y n) v v ∧ ∀ m ≤ n, x m ≤ k → x m = y m := by
  obtain ⟨J,S⟩ := (R e V s (reach_le H) B H Md).resolve_right (by
    intro E
    obtain ⟨a,h,Q,N⟩ := E.unmarked
    have A := h.lt_of_ne fun e => W (e ▸ Q.cofinal)
    obtain rfl := P.one _ (Q.trim hreg A H)
    exact N Mb)
  refine ⟨J.here,?_⟩
  intro m r L
  rcases le_or_gt (x m) v with h|h
  · exact S _ r h
  exact marked_finite e J.here r (((FiniteLayer.base v).next K).lower h.le L)

theorem singleton_child_keep (U : QuietObstruction q d t δ) (D : GuardTail d b t δ)
    (A : SourceRowsBefore (o) d b t δ) (Act : AnyMotion (o) d b)
    (Pin : OneOrigin d b v) (NC : ¬ReachCofinal v v) (RS : SourceRow (o) d v t δ)
    (K : v ⋖ k) (R : Reach v l) (B : l ≤ t) (P : PosCopy s' b F f)
    (D₀ : d ∈ F) (B₀ : b ∈ F) (K₀ : k ∈ F) (V₀ : v ∈ F)
    (Fb : f b = b) (Fv : v ≤ f v)
    (e : E n x y) (m : On F n x y) (Y : y n ≤ l) (V : f (y n) ≤ l) (W : y n < c)
    (Fix : TwinFix d b v k c) : E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  classical
  have FK : k ≤ f k := le_of_not_gt (K.2 (Fv.trans_lt (P.mono _ V₀ _ K₀ K.lt)))
  rcases le_or_gt (y n) k with h|h
  · have Y (i) (g : i ≤ n) : y i ≤ k := g.eq_or_lt.elim
      (fun z => (congrArg y z).le.trans h) (fun z => (e.shape.right _ _ z le_rfl).le.trans h)
    exact e.congr (fun _ g => (show restoreThrough k f _ = _ from
      if_pos ((e.shape.le _ g).trans (Y _ g))).symm)
      (fun _ g => (show restoreThrough k f _ = _ from if_pos (Y _ g)).symm)
  by_cases G : ∃ i < n, v ≤ y i
  · obtain ⟨i,s,g⟩ := G
    have yT := Y.trans B
    have yi := (e.shape.right _ _ s le_rfl).le.trans Y
    have eps := yT.trans_lt U.base.bound
    have Fy := V.trans B
    have Ri := R.lower g yi
    have Rb := reach_trans Pin.pin.reach Ri
    have Mv : ¬AnyMotion (o) d k := QuietObstruction.safe_succ hreg U (Pin.pin.active hreg Act) K (h.le.trans yT)
    by_cases Md : Marked (Response n x y E E) (y n) d d
    · by_cases Mb : Marked (Response n x y E E) (y n) b b
      · have X := (singleton_child_agreement hreg Pin NC K RS e eps s Ri (yi.trans B) Md Mb).2
        exact keep_root_pin hreg e m P K₀ FK h X (Fix e h W s g Md Mb)
      obtain ⟨H,E⟩ := exception_from_earlier_rows hreg U D A Act e eps s
        (Pin.pin.lt.le.trans g) (yi.trans B) Rb Md Mb
      have Du := D.pin hreg U Act E.motion H (yi.trans B) Rb
      have C := Du.map P B₀ (m _ s.le).2 (m _ le_rfl).2
      rw [Fb] at C
      have fB := Fb.symm.trans_lt (P.mono _ B₀ _ (m _ s.le).2 E.motion.1)
      have S := source_row_forces_pin_step hreg U C D.low.le fB Fy
        (source_row_from_plain_tail hreg U D A Act)
      have wk := (H.le_of_lt h).lt_of_ne (fun e => Mv (e ▸ Du.active hreg Act E.motion.1))
      exact E.restore s e m P.mono K₀ FK (Pin.pin.lt.le.trans K.le) wk S C
    have E := QuietObstruction.exceptional hreg U e eps s
      (D.low.le.trans (Pin.pin.lt.le.trans g)) (yi.trans B) Md
    have H := U.immediate hreg E.motion
    have Fd := P.fix _ D₀ D.low
    have Du := (QuietObstruction.direct hreg U E.motion yT).map P D₀ (m _ s.le).2 (m _ le_rfl).2
    rw [Fd] at Du
    have fd := Fd.symm.trans_lt (P.mono _ D₀ _ (m _ s.le).2 E.motion.1)
    have S := U.immediate hreg (Du.motion ((botElem_le hreg _).trans_lt U.limit.1) fd)
    have wk := (H.le_of_lt h).lt_of_ne (fun e => Mv ⟨_,e ▸ E.motion⟩)
    exact E.restore s e m P.mono K₀ FK ((D.low.trans Pin.pin.lt).le.trans K.le) wk S Du
  push Not at G
  have H := FK.trans_lt (P.mono _ K₀ _ (m _ le_rfl).2 h)
  exact restore_lower ((FiniteLayer.base v).next K) e m h G
    (R.lower (K.le.trans h.le) Y) (R.lower (K.le.trans H.le) V) H
    (restore_order P.mono K₀ FK) (P.keep _ _ _ e m) K₀ FK P.mono

#print axioms singleton_child_agreement
#print axioms singleton_child_keep

end LogicUnity.CrossRepo.DotJointPinsReachLimitChildKeep

