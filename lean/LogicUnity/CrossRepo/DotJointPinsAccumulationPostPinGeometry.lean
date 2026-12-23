import LogicUnity.CrossRepo.DotJointPinsAccumulationPostPinHistory

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPostPinGeometry

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsRoom (next_iff Age)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitPlainRows
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationCappedPocket
open DotJointPinsAccumulationShellTransition
open DotJointPinsAccumulationCappedAncestry DotJointPinsAccumulationCappedSeedDescent
open DotJointPinsAccumulationCappedNarrow DotJointPinsAccumulationCappedPlateauTransfer
open DotJointPinsAccumulationPostPinHistory

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a w k h c s : Ω}

/-- A row at the pinned child is ordinary off the literal pin roof, or
on any tested input strictly beyond the child. -/
theorem post_pin_row_above (U : QuietObstruction q d t δ)
    (da : d < a) (ac : a ≤ c) (ct : c ≤ t) (Pr : CappedPrior d a c t δ)
    (NP : ¬IncomingPin d a) (Pa : ReachParent a w) (K : w ⋖ k)
    (Pin : PinnedFrom d a w) (Unique : ∀ b, PinnedFrom d b w → b = a)
    (S : SourceGeometry (o) d a w t δ h)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (R : Reach w (y i)) (yt : y i ≤ t) (Md : Marked (Response n x y E E) (y n) d d)
    (Above : w < y i ∨ k < y n) :
    Marked (Response n x y E E) (y n) w w ∧ ∀ m ≤ n, x m ≤ w → x m = y m := by
  obtain ⟨Mark,Fix⟩ := (S.row e V si (reach_le R) yt R Md).resolve_right (by
    rintro ⟨Step',_,b,bw,Pb,_⟩
    rcases bw.eq_or_lt with E | bw
    · exact Pa.no_cofinal ((E ▸ Pb).cofinal)
    have ba := Unique b (Pb.trim hreg bw R)
    have E := capped_plateau_pin_unique hreg U da ac ct Pr (ba ▸ Pb) Pin
    exact Above.elim (fun L => L.ne E.symm) (fun L => Step'.2 (E.symm ▸ K.lt) L))
  exact ⟨Mark.here,Fix⟩

/-- A proper cut strictly past the literal roof has an ordinary new root,
even though the older two distinguished roots did not both have one. -/
theorem post_pin_cut_plain (U : QuietObstruction q d t δ)
    (da : d < a) (hc : h < c) (ct : c ≤ t) (Pr : CappedPrior d a c t δ)
    (NP : ¬IncomingPin d a) (K : w ⋖ k) (Pin : PinnedFrom d a w)
    (S : SourceGeometry (o) d a w t δ h)
    (P : CappedPocket d w s c δ) (ks : k < s) (sh : s < h) :
    PlainAnchor d s t δ := by
  have Ac := Pin.lt.le.trans (S.longer.le.trans hc.le)
  have Pa := narrow_pin_parent hreg U da Ac ct Pr Pin
  have Unique (b : Ω) (Q : PinnedFrom d b w) : b = a := by
    rcases lt_trichotomy b a with L | E | L
    · exact (NP ⟨b,Q.trim hreg L Pa.reach⟩).elim
    · exact E
    exact (Pa.gap _ L Q.lt Q.reach).elim
  have Ps := capped_inside_shell_parent hreg (Shell.of_geometry S) P sh.le
  have No : ¬IncomingPin d s := by
    rintro ⟨b,T⟩
    rcases lt_trichotomy b w with bw | E | wb
    · have ba := Unique b (T.trim hreg bw Ps.reach)
      exact P.low.ne (capped_plateau_pin_unique hreg U da Ac ct Pr Pin (ba ▸ T))
    · exact Pa.no_cofinal ((E ▸ T).cofinal)
    exact (lt_irrefl s) (P.closed wb T.lt T.reach)
  refine ⟨?_,No⟩
  intro n x y i e V si sy yt R Md
  have Rw := reach_trans Ps.reach R
  have yc := (S.top.2 Rw).trans_lt hc
  have Roof := sy.trans_lt (e.shape.right _ _ si le_rfl)
  obtain ⟨Mw,Fixw⟩ := post_pin_row_above hreg U da Ac ct Pr NP Pa K Pin Unique S e V si Rw yt Md
    (.inr (ks.trans Roof))
  have Xi : s ≤ x i := le_of_not_gt fun X => by
    have E : x i = y i := by
      rcases le_or_gt (x i) w with L | L
      · exact Fixw _ si.le L
      exact P.fixed e V Roof.le Md si L.le X yc
    exact X.not_ge (sy.trans_eq E.symm)
  have Ms := Ps.mark e si Xi R Mw
  refine ⟨Ms,fun m mi xm => ?_⟩
  rcases xm.eq_or_lt with E | X
  · exact marked_finite e Ms mi (E.symm ▸ FiniteLayer.base _)
  have mI : m < i := lt_of_not_ge fun I => by
    have Y : x i ≤ x m := I.eq_or_lt.elim (fun E => (congrArg x E).le)
      (fun L => (e.shape.left _ _ L mi).le)
    exact X.not_ge (Xi.trans Y)
  have yc' := (e.shape.right _ _ mI si.le).trans yc
  rcases le_or_gt (x m) w with L | L
  · exact Fixw _ mi L
  exact P.fixed e V Roof.le Md (mI.trans si) L.le X yc'

#print axioms post_pin_row_above
#print axioms post_pin_cut_plain
end LogicUnity.CrossRepo.DotJointPinsAccumulationPostPinGeometry
