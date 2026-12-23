import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauExactRoof
import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalTransfer
import LogicUnity.CrossRepo.JointPinsClosurePinShortMark

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalResidual

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le)
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationFrameRestore
open DotJointPinsAccumulationFrameShield DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsAccumulationPlateauExactRoof DotJointPinsAccumulationPlateauTerminalTransfer

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r a w h : Ω}

/-- With terminal stops supplied, a surviving marked-row motion must
start strictly between the plateau and its unique pinned child. -/
theorem terminal_motion_starts_inside (U : QuietObstruction q d t δ)
    (Mr : AnyMotion (o) d r) (ra : r < a) (ht : h ≤ t)
    (Top : IsGreatest {v | Reach a v} h) (C : ReachCofinal a a) (Ma : AnyMotion (o) d a)
    (Pr : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (aw : a < w) (K : w ⋖ h) (Pin : DirectPin a w h) (Outside : OutsideGuard d a h δ)
    (Stops : h < t → FrameStops d a h)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (hy : h < y n) (si : i < n)
    (Md : Marked (Response n x y E E) (y n) d d) (ax : a ≤ x i) (xh : x i ≤ h)
    (Move : x i < y i) : a < x i ∧ x i < w ∧ y i ≤ h := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have da := Mr.choose_spec.1.trans ra
  have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (da.le.trans ax)) (xh.trans ht)
  have yh : y i ≤ h := by
    by_contra! Y
    have lt := Y.trans_le yt
    obtain ⟨j,J⟩ := exists_covBy_of_noMaxOrder h
    have jy := le_of_not_gt (J.2 Y)
    have jY := jy.trans_lt (e.shape.right _ _ si le_rfl)
    obtain ⟨F,FL,FT⟩ := Stops lt ax xh J.lt jY
    obtain ⟨A,AL,AT⟩ := no_lift_terminal_plateau hreg U Mr ra ht Top Pr aw K Pin
      J.lt (jy.trans yt) jY
    have Fix : FixThrough d n x y := by
      by_contra N
      obtain ⟨s,S⟩ := exists_covBy_of_noMaxOrder r
      have sa := le_of_not_gt (S.2 ra)
      have D := QuietObstruction.direct hreg U (Mr.choose_spec.trim S)
        (sa.trans ((reach_le Top.1).trans ht))
      let B : Finset Ω := {d,r,s,y i} ∪ (F ∪ A)
      have yY := e.shape.right _ _ si le_rfl
      have Sub : F ∪ A ⊆ B := Finset.subset_union_right
      obtain ⟨f,_,Q,df,_,R,Fy⟩ := rising_replies hreg U e V si
        (da.trans (aw.trans (K.lt.trans Y))) yt Md N B (by
          intro z m
          simp only [B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
          rcases m with (rfl|rfl|rfl|rfl)|m|m
          exacts [da.trans (aw.trans (K.lt.trans (Y.trans yY))),
            ra.trans (aw.trans (K.lt.trans (Y.trans yY))),
            sa.trans_lt (aw.trans (K.lt.trans (Y.trans yY))),yY,
            FL _ m,AL _ m])
      have Fa := FT (Finset.subset_union_left.trans Sub) Q R
      have Fa' := Fa.lt_of_ne (AT (Finset.subset_union_right.trans Sub) Q)
      have An := Pr _ df Fa' (R.lower Fa'.le ax)
      have Pin' := D.map Q (by simp [B]) (by simp [B]) (by simp [B])
      have Fr := Q.mono _ (by simp [B]) _ (by simp [B]) Mr.choose_spec.1
      have Fh := ((Q.mono _ (by simp [B]) _ (by simp [B])
        (ra.trans (aw.trans (K.lt.trans Y)))).trans_eq Fy).trans_le xh
      exact plain_root_has_no_outpin hreg U df An Fr Fh ht Pin'.reach ⟨df,Fr,_,Pin'⟩
    exact Outside e V si ax xh Y Md Fix
  have R : Reach a (y i) := (show Reach a h from Top.1).lower (ax.trans (e.shape.le _ si.le)) yh
  obtain ⟨M,Fix⟩ := (plateau_row_or_literal_roof hreg U Top ht C Ma Pr NP Good aw K Pin
    e V si R yt Md).resolve_right (fun H => hy.ne H.1.symm)
  have AX := ax.lt_of_ne fun Eq => Move.ne (Fix i si.le Eq.symm.le)
  refine ⟨AX,?_,yh⟩
  by_contra! wx
  have Single : SinglePin a := by
    intro w₁ k₁ w₂ k₂ Hp L Hq L'
    exact plateau_pin_unique hreg U da ((reach_le Top.1).trans ht) Pr
      ⟨da,L,_,Hp⟩ ⟨da,L',_,Hq⟩
  have MarkW := Single.mark hreg Pin aw K e si wx R hy M
  have Fin : FiniteLayer w (x i) := ((FiniteLayer.base w).next K).lower wx xh
  exact Move.ne (marked_finite e MarkW si.le Fin)

#print axioms terminal_motion_starts_inside
end LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalResidual
