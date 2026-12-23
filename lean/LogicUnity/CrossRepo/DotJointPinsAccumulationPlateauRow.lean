import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauCompress

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauRow

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le)
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOutgoingHorizon
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationFrameRestore
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationFrameTransition
open DotJointPinsAccumulationPlateauCompress

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a h : Ω}

/-- The first-mark alternative at the unpinned moving accumulation uses
only earlier reach sources: the cofinal frames supply plain repair plans. -/
theorem plateau_row_iff (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (ht : h ≤ t)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (P : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
    (Co : ∀ z < a, ∃ s, z < s ∧ s < a ∧ BadFrame hreg q d t δ s h) :
    RowGuard d a t δ ↔ ¬∃ w k, a < w ∧ w < h ∧ w ⋖ k ∧ k < δ ∧ DirectPin a w k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  constructor
  · intro A ⟨w,k,aw,wh,K,kδ,Pin⟩
    have Md : Marked (Response 1 (cons a (fun _ => k)) (cons w (fun _ => k)) E E) k d d := by
      refine ⟨{d},fun z m => ?_,fun _ _ V I => (V.fix _ (I (by simp)) M.choose_spec.1).ge⟩
      obtain rfl := Finset.mem_singleton.mp m
      exact M.choose_spec.1.trans (aw.trans K.lt)
    have W := A Pin kδ (i:=0) (by decide) aw.le (wh.le.trans ht) Pin.reach Md
    exact aw.ne (W.2 0 (by decide) le_rfl)
  · intro No n x y i e V si ay yt R Md
    have Origins : ∀ a', PinnedFrom d a' a → Marked (Response n x y E E) (y n) a' a' :=
      fun _ T => (NP ⟨_,T⟩).elim
    obtain ⟨Floor,Fix⟩ := cofinal_origin_floor hreg C U M
      (PlainPrior.source_rows hreg P) e V si R yt Md Origins
    have Land : Marked (Response n x y E E) (y n) a (y i) :=
      ⟨{y i}, by simpa using e.shape.right _ _ si le_rfl,
        fun _ _ H S => Floor.trans_eq (H.pin _ si.le (S (Finset.mem_singleton_self _))).symm⟩
    obtain ⟨w,⟨aw,W⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
      {w | a ≤ w ∧ Marked (Response n x y E E) (y n) a w} ⟨y i,ay,Land⟩
    have wy : w ≤ y i := le_of_not_gt (Min _ ⟨ay,Land⟩)
    rcases aw.eq_or_lt with rfl | aw
    · refine ⟨W,fun m sm xm => ?_⟩
      rcases xm.eq_or_lt with E | L
      · exact marked_finite e W sm (E.symm ▸ FiniteLayer.base _)
      exact Fix _ sm L
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder w
    have Roof := wy.trans_lt (e.shape.right _ _ si le_rfl)
    have kδ := (le_of_not_gt (K.2 Roof)).trans_lt V
    have Good (z : Ω) (za : z < a) :
        ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b := by
      obtain ⟨b,zb,ba,F⟩ := Co z za
      obtain ⟨p,G⟩ := F.geometry
      exact ⟨b,zb,ba,(show Reach b h from G.top.1).lower ba.le (reach_le Top.1),
        G.parent.no_cofinal,F.plain.no_incoming⟩
    have Pin := plateau_first_mark_pin hreg C M U (PlainPrior.source_rows hreg P)
      Good e V le_rfl si R yt aw wy K Md Origins W (fun z az zw Z => Min _ ⟨az,Z⟩ zw)
    have Rk := quiet_outgoing_roof_reached hreg U C M ((reach_le Top.1).trans ht) Pin aw K
    exact (No ⟨w,k,aw,K.lt.trans_le (Top.2 Rk),K,kδ,Pin⟩).elim

/-- If the plateau's accumulation has an ordinary row, its successor is
a genuine relative seed, even though the accumulation has no reach parent. -/
theorem plateau_seed_if_row (U : QuietObstruction q d t δ)
    (ah : a < h) (ht : h ≤ t) (T : Reach a h)
    (P : PlainPrior d a t δ) (Outer : OutsideGuard d a h δ)
    (Co : ∀ z < a, ∃ s, z < s ∧ s < a ∧ BadFrame hreg q d t δ s h)
    (da : d < a) (Row : RowGuard d a t δ) {k : Ω} (K : a ⋖ k) :
    PocketBelow d a k h δ := by
  classical
  refine ⟨K.lt,le_of_not_gt (K.2 ah),?_,?_,?_,?_⟩
  · exact fun _ _ au uk _ => (au.not_ge (K.le_of_lt uk)).elim
  · exact fun _ _ uk => ⟨a,K.le_of_lt uk,K.lt,PrefixLevel.base _⟩
  · exact fun _ _ _ au uk _ _ => (le_antisymm (K.le_of_lt uk) au) ▸ ChainStop.base d a _
  intro n i x y e V ky Md si ax xk
  have X := le_antisymm (K.le_of_lt xk) ax
  refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun N => ?_
  have Y := X.symm.trans_lt N
  rcases le_or_gt (y i) h with yh | hy
  · have A := Row e V si Y.le (yh.trans ht) (T.lower Y.le yh) Md
    exact N.ne (A.2 i si.le X.le)
  have Fx : FixThrough d n x y := by
    by_contra NF
    obtain ⟨r,dr,ra,F⟩ := Co d da
    haveI : NoMaxOrder Ω := hreg.noMaxOrder
    obtain ⟨s,S⟩ := exists_covBy_of_noMaxOrder r
    have sa := le_of_not_gt (S.2 ra)
    have Pin := QuietObstruction.direct hreg U (F.moves.choose_spec.trim S) (sa.trans (ah.le.trans ht))
    let A : Finset Ω := {d,r,s,y i}
    have yY := e.shape.right _ _ si le_rfl
    have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (da.le.trans X.ge)) (X.trans_le (ah.le.trans ht))
    obtain ⟨f,_,W,df,fx,R,Fy⟩ := rising_replies hreg U e V si (da.trans Y) yt Md NF A (by
      intro z m
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl | rfl | rfl | rfl
      exacts [da.trans (Y.trans yY),ra.trans (Y.trans yY),sa.trans_lt (Y.trans yY),yY])
    have Aa := P _ df (fx.trans_eq X) (X ▸ R)
    have Pm := Pin.map W (by simp [A]) (by simp [A]) (by simp [A])
    have Fr := W.mono _ (by simp [A]) _ (by simp [A]) dr
    have Fh := (W.mono _ (by simp [A]) _ (by simp [A]) (ra.trans Y)).trans_eq (Fy.trans X)
    exact plain_root_has_no_outpin hreg U df Aa Fr Fh (ah.le.trans ht) Pm.reach ⟨df,Fr,_,Pm⟩
  exact Outer e V si ax (X.trans_le ah.le) hy Md Fx

#print axioms plateau_row_iff
#print axioms plateau_seed_if_row
end LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauRow
