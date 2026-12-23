import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedTerminal
import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedNarrow
import LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedChildGeometry

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPinnedGeometry

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsRoom (next_iff Age)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitPlainRows
open DotJointPinsAccumulationCappedTerminal DotJointPinsAccumulationCappedPlateauTransfer
open DotJointPinsAccumulationCappedAncestry DotJointPinsAccumulationCappedNarrow
open DotJointPinsAccumulationCappedSeedDescent
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationPlateauExactRoof DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsAccumulationCappedPocket DotJointPinsAccumulationCappedTerminalCover

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a w h k c : Ω}

theorem capped_plateau_source_row_with_pin (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (hc : h < c) (ct : c ≤ t)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (Pr : CappedPrior d a c t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (aw : a < w) (K : w ⋖ k) (Pin : DirectPin a w k) :
    SourceRow (o) d a t δ := by
  classical
  intro n x y i e V si Ay yt R Md
  have Yc := (Top.2 R).trans_lt hc
  have Origins : ∀ b, PinnedFrom d b a → Marked (Response n x y E E) (y n) b b :=
    fun _ H => (NP ⟨_,H⟩).elim
  by_cases Ma : Marked (Response n x y E E) (y n) a a
  · have Fix (m : ℕ) (sm : m ≤ n) (xm : x m < a) : x m = y m := by
      obtain ⟨s,Z,S,R'⟩ := C _ (max_lt xm M.choose_spec.1)
      have A := Pr _ ((le_max_right _ _).trans_lt Z) S R'
      exact (A.row e V si Yc yt (reach_trans R' R) Md).2 _ sm ((le_max_left _ _).trans Z.le)
    refine .inl ⟨⟨Ma,Origins⟩,fun m sm xm => ?_⟩
    rcases xm.eq_or_lt with E | L
    · exact marked_finite e Ma sm (E.symm ▸ FiniteLayer.base _)
    exact Fix _ sm L
  obtain ⟨Ew,Ek⟩ := (capped_row_or_literal_roof hreg U Top hc ct C M Pr NP Good aw K Pin
    e V si R Yc Md).resolve_left (fun H => Ma H.1)
  exact .inr ⟨Ek.symm ▸ (Ew.symm ▸ K),Ek.symm ▸ Pin.active hreg M aw,
    a,le_rfl,Ek.symm ▸ (show PinnedFrom d a w from ⟨M.choose_spec.1,aw,k,Pin⟩),Ma⟩

/-- The full capped left cover supplies the signed child source row.
Its only possible escape is still the original literal short pin. -/
theorem capped_pinned_child_source_row (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (hc : h < c) (ct : c ≤ t) (wt : w ≤ t)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (Pr : CappedPrior d a c t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (NoExact : ∀ u, a < u → NoLift d a u) (aw : a < w) (K : w ⋖ k)
    (Pin : DirectPin a w k) (P : CappedPocket d a w w δ) :
    SourceRow (o) d w t δ := by
  classical
  have A := capped_plateau_source_row_with_pin hreg U Top hc ct C M Pr NP Good aw K Pin
  have Wc : w < c := (Top.2 Pin.reach).trans_lt hc
  have B : RowBelowCap d a w t δ := by
    intro n i x y e V si yw yt R Md
    exact (capped_row_or_literal_roof hreg U Top hc ct C M Pr NP Good aw K Pin
      e V si R (yw.trans Wc) Md).resolve_right (fun H => yw.ne H.2)
  have da := M.choose_spec.1
  have Ac := (reach_le Top.1).trans hc.le
  have PinP : PinnedFrom d a w := ⟨da,aw,k,Pin⟩
  intro n x y i e V si Wy yt R Md
  have R' := reach_trans Pin.reach R
  rcases A e V si (aw.le.trans Wy) yt R' Md with ⟨Ma,Hold⟩ | Esc
  · have Fix (m : ℕ) (sm : m < n) (xw : x m < w) : x m = y m := by
      rcases lt_or_ge (x m) a with L | L
      · exact Hold _ sm.le L.le
      exact covered_left_with_capped_ancestry hreg U M aw Wc.le ct Pin.reach Pr B NoExact P
        e V (Wy.trans (e.shape.right _ _ si le_rfl).le) sm Md Ma.here L xw
    have Xi : w ≤ x i := le_of_not_gt fun X => X.not_ge (Wy.trans_eq (Fix _ si X).symm)
    have yY := e.shape.right _ _ si le_rfl
    have Ky := le_of_not_gt (K.2 (Wy.trans_lt yY))
    have MarkW : Marked (Response n x y E E) (y n) w w := by
      rcases Ky.eq_or_lt with E | L
      · have Wi := le_antisymm Wy (K.le_of_lt (yY.trans_eq E.symm))
        exact ⟨{y i},by simpa using yY,fun _ _ H I =>
          Wi ▸ Xi.trans_eq (H.pin _ si.le (I (Finset.mem_singleton_self _))).symm⟩
      have Single : SinglePin a := by
        intro b u c' v Pb Ab Pc Ac'
        exact capped_plateau_pin_unique hreg U da Ac ct Pr ⟨da,Ab,_,Pb⟩ ⟨da,Ac',_,Pc⟩
      exact Single.mark hreg Pin aw K e si Xi R' L Ma.here
    refine .inl ⟨⟨MarkW,fun b Pb => ?_⟩,fun m sm xm => ?_⟩
    · have Pa := narrow_pin_parent hreg U da Ac ct Pr PinP
      rcases lt_trichotomy b a with ba | E | ab
      · exact (NP ⟨b,Pb.trim hreg ba Pa.reach⟩).elim
      · exact E.symm ▸ Ma.here
      exact ((Pa.gap _ ab Pb.lt Pb.reach)).elim
    rcases xm.eq_or_lt with E | L
    · exact marked_finite e MarkW sm (E.symm ▸ FiniteLayer.base _)
    rcases sm.eq_or_lt with E | S
    · exact (L.not_ge (E ▸ Xi.trans (e.shape.left _ _ si le_rfl).le)).elim
    exact Fix _ S L
  · exact .inr ⟨Esc.step,Esc.active,by
      obtain ⟨b,ba,Pb,N⟩ := Esc.unmarked
      exact ⟨b,ba.trans aw.le,Pb,N⟩⟩

theorem capped_pinned_child_geometry (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (hc : h < c) (ct : c ≤ t) (wt : w ≤ t)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (Pr : CappedPrior d a c t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (NoExact : ∀ u, a < u → NoLift d a u) (aw : a < w) (K : w ⋖ k)
    (Pin : DirectPin a w k) (P : CappedPocket d a w w δ) (NS : ¬Step w) :
    ∃ l, SourceGeometry (o) d a w t δ l ∧ l ≤ h ∧ PrefixLevel a l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have da := M.choose_spec.1
  have Ac := (reach_le Top.1).trans hc.le
  have ht := hc.le.trans ct
  have Pa := narrow_pin_parent hreg U da Ac ct Pr
    (show PinnedFrom d a w from ⟨da,aw,k,Pin⟩)
  have Wc := (Top.2 Pin.reach).trans_lt hc
  have B : RowBelowCap d a w t δ := by
    intro n i x y e V si yw yt R Md
    exact (capped_row_or_literal_roof hreg U Top hc ct C M Pr NP Good aw K Pin
      e V si R (yw.trans Wc) Md).resolve_right (fun H => yw.ne H.2)
  have Flat := capped_cut_flat hreg U da wt Pa B P NS
  have Row := capped_pinned_child_source_row hreg U Top hc ct wt C M Pr NP Good NoExact aw K Pin P
  have Bound (z : Ω) (R : Reach w z) := Top.2 (reach_trans Pa.reach R)
  obtain ⟨l,T⟩ := bounded_reach_top Bound
  have lh := Bound _ T.1
  have wl := K.lt.trans_le (T.2 ((next_iff K).mpr (Flat.recurrent_of_limit aw Pa.reach NS)))
  have D : SourceGeometry (o) d a w t δ l := ⟨Pa,NS,Row,Flat,wl,T,lh.trans ht⟩
  have Early := capped_plateau_source_row_with_pin hreg U Top hc ct C M Pr NP Good aw K Pin
  have Cδ := ct.trans_lt U.base.bound
  have SB : SourceRowsBefore (o) d w t c := by
    intro b bw Mb R
    rcases lt_trichotomy b a with ba | E | ab
    · exact CappedAncestor.source_rows hreg (Pr _ Mb.choose_spec.1 ba (R.lower ba.le aw.le)) Cδ.le
    · subst b
      intro n x y i e V si A B R Md
      exact Early e (V.trans Cδ) si A B R Md
    exact (Pa.gap _ ab bw R).elim
  have DC : SourceGeometry (o) d a w t c l := by
    refine ⟨D.parent,D.nonstep,?_,D.flat,D.longer,D.top,D.bound⟩
    intro n x y i e V si Y Yt R Md
    exact D.row e (V.trans Cδ) si Y Yt R Md
  have NoAge : ∀ v, l < v → ¬Age a w v := fun _ L =>
    thin_skip_parent_child_no_age hreg U (.inr M) DC (lh.trans_lt hc)
      SB (fun _ av vw => P.level av.le vw) L
  obtain ⟨j,J⟩ := exists_covBy_of_noMaxOrder l
  have Lev := (prefix_level_iff (aw.trans wl) J).mpr fun H =>
    NoAge _ J.lt (E.comp ((show Reach w l from T.1).param aw) H)
  exact ⟨l,D,lh,Lev⟩


#print axioms capped_plateau_source_row_with_pin
#print axioms capped_pinned_child_geometry
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPinnedGeometry
