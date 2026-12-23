import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedTerminalCover
import LogicUnity.CrossRepo.JointPinsClosurePinShortMark

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedChild

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationPlateauExactRoof DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsAccumulationCappedPocket DotJointPinsAccumulationCappedTerminalCover

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a w h k : Ω}

/-- A capped cover and the plateau mark forbid any motion starting in
the open left wing, even if the distinguished output crosses the cap. -/
theorem capped_cover_fixes_left_with_plateau_mark (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d a) (aw : a < w) (wt : w ≤ t) (Rw : Reach a w)
    (Pr : PlainPrior d a t δ) (B : RowBelowCap d a w t δ)
    (NoExact : ∀ u, a < u → NoLift d a u) (P : CappedPocket d a w w δ)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (wy : w ≤ y n) (si : i < n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Ma : Marked (Response n x y E E) (y n) a a)
    (ax : a ≤ x i) (xw : x i < w) : x i = y i := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases lt_or_ge (y i) w with Y | Y
  · exact P.fixed e V wy Md si ax xw Y
  have da := M.choose_spec.1
  obtain ⟨c,xc,cw,Lev⟩ := P.level ax xw
  by_cases ac : a = c
  · have E : x i = a := le_antisymm (xc.trans_eq ac.symm) ax
    exact marked_finite e Ma si.le (E.symm ▸ FiniteLayer.base _)
  have ac' := (ax.trans xc).lt_of_ne ac
  have cy := cw.trans_le Y
  have yY := e.shape.right _ _ si le_rfl
  have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (da.le.trans ax)) (xw.le.trans wt)
  have Fix : FixThrough d n x y := by
    by_contra N
    obtain ⟨A,AL,AT⟩ := P.stop ax xw le_rfl (.inl (Y.trans_lt yY))
    obtain ⟨L,LL,LT⟩ := NoExact _ (aw.trans (Y.trans_lt yY))
    obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder a
    have uw := le_of_not_gt (K.2 aw)
    have D := QuietObstruction.direct hreg U (M.choose_spec.trim K) (uw.trans wt)
    let T := {d,a,u,y i} ∪ (A ∪ L)
    have Sub : A ∪ L ⊆ T := Finset.subset_union_right
    obtain ⟨f,_,Q,df,_,R,Fy⟩ := rising_replies hreg U e V si
      (da.trans (aw.trans_le Y)) yt Md N T (by
        intro z m
        simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with (rfl|rfl|rfl|rfl)|m|m
        exacts [da.trans (aw.trans (Y.trans_lt yY)),aw.trans (Y.trans_lt yY),
          uw.trans_lt (Y.trans_lt yY),yY,AL _ m,LL _ m])
    have Fa := (AT (Finset.subset_union_left.trans Sub) Q R).lt_of_ne
      (LT (Finset.subset_union_right.trans Sub) Q)
    have An := Pr _ df Fa (R.lower Fa.le ax)
    have Pin := D.map Q (by simp [T]) (by simp [T]) (by simp [T])
    have Fd := Q.mono _ (by simp [T]) _ (by simp [T]) da
    have Fw := ((Q.mono _ (by simp [T]) _ (by simp [T]) (aw.trans_le Y)).trans_eq Fy).trans xw
    exact plain_root_has_no_outpin hreg U df An Fd Fw wt Pin.reach ⟨df,Fd,_,Pin⟩
  exact (capped_marked_crossing_impossible hreg U da B (Rw.lower ac'.le cw.le) cw
    (cw.le.trans wt) M ac' Lev e si xc cy Ma Fix).elim

theorem plateau_source_row_with_pin (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (ht : h ≤ t)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (Pr : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (aw : a < w) (K : w ⋖ k) (Pin : DirectPin a w k) :
    SourceRow (o) d a t δ := by
  classical
  intro n x y i e V si Ay yt R Md
  have Origins : ∀ b, PinnedFrom d b a → Marked (Response n x y E E) (y n) b b :=
    fun _ H => (NP ⟨_,H⟩).elim
  by_cases Ma : Marked (Response n x y E E) (y n) a a
  · obtain ⟨_,Fix⟩ := cofinal_origin_floor hreg C U M (PlainPrior.source_rows hreg Pr)
      e V si R yt Md Origins
    refine .inl ⟨⟨Ma,Origins⟩,fun m sm xm => ?_⟩
    rcases xm.eq_or_lt with E | L
    · exact marked_finite e Ma sm (E.symm ▸ FiniteLayer.base _)
    exact Fix _ sm L
  obtain ⟨Ew,Ek⟩ := (plateau_row_or_literal_roof hreg U Top ht C M Pr NP Good aw K Pin
    e V si R yt Md).resolve_left (fun H => Ma H.1)
  exact .inr ⟨Ek.symm ▸ (Ew.symm ▸ K),Ek.symm ▸ Pin.active hreg M aw,
    a,le_rfl,Ek.symm ▸ (show PinnedFrom d a w from ⟨M.choose_spec.1,aw,k,Pin⟩),Ma⟩

/-- The full capped left cover supplies the signed child source row.
Its only possible escape is still the original literal short pin. -/
theorem pinned_child_source_row (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (ht : h ≤ t) (wt : w ≤ t)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (Pr : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (NoExact : ∀ u, a < u → NoLift d a u) (aw : a < w) (K : w ⋖ k)
    (Pin : DirectPin a w k) (P : CappedPocket d a w w δ) :
    SourceRow (o) d w t δ := by
  classical
  have A := plateau_source_row_with_pin hreg U Top ht C M Pr NP Good aw K Pin
  have B := plateau_row_inside_cap hreg U Top ht C M Pr NP Good aw K Pin
  have da := M.choose_spec.1
  have at' := (reach_le Top.1).trans ht
  have PinP : PinnedFrom d a w := ⟨da,aw,k,Pin⟩
  intro n x y i e V si Wy yt R Md
  have R' := reach_trans Pin.reach R
  rcases A e V si (aw.le.trans Wy) yt R' Md with ⟨Ma,Hold⟩ | Esc
  · have Fix (m : ℕ) (sm : m < n) (xw : x m < w) : x m = y m := by
      rcases lt_or_ge (x m) a with L | L
      · exact Hold _ sm.le L.le
      exact capped_cover_fixes_left_with_plateau_mark hreg U M aw wt Pin.reach Pr B NoExact P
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
        intro b u c v Pb Ab Pc Ac
        exact plateau_pin_unique hreg U da at' Pr ⟨da,Ab,_,Pb⟩ ⟨da,Ac,_,Pc⟩
      exact Single.mark hreg Pin aw K e si Xi R' L Ma.here
    refine .inl ⟨⟨MarkW,fun b Pb => ?_⟩,fun m sm xm => ?_⟩
    · have E := plateau_pin_only_origin hreg U da at' Pr NP PinP Pb
      exact E.symm ▸ Ma.here
    rcases xm.eq_or_lt with E | L
    · exact marked_finite e MarkW sm (E.symm ▸ FiniteLayer.base _)
    rcases sm.eq_or_lt with E | S
    · exact (L.not_ge (E ▸ Xi.trans (e.shape.left _ _ si le_rfl).le)).elim
    exact Fix _ S L
  · exact .inr ⟨Esc.step,Esc.active,by
      obtain ⟨b,ba,Pb,N⟩ := Esc.unmarked
      exact ⟨b,ba.trans aw.le,Pb,N⟩⟩

#print axioms capped_cover_fixes_left_with_plateau_mark
#print axioms plateau_source_row_with_pin
#print axioms pinned_child_source_row
end LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedChild
