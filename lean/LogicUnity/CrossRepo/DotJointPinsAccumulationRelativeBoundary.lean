import LogicUnity.CrossRepo.DotJointPinsAccumulationPocketBelow
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeBoundary
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsRoom (next_iff Age)
open DotJointPinsReachLimitPlainRows
open DotJointPinsReachLimitGeometryWindow DotJointPinsAccumulationPocketBelow
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h a b k : Ω}

theorem source_after_relative_cut
    (PB : ThinProtectedBelow (o) d r t δ) (P : PocketBelow d r s h δ)
    (sa : s ≤ a) (db : d < b) (R : Reach b a) : b = r ∨ s ≤ b := by
  have rb := PB.source_above (P.low.le.trans sa) db R
  rcases rb.eq_or_lt with E | L
  · exact .inl E.symm
  exact .inr (le_of_not_gt fun bs => sa.not_gt (P.closed L bs R))

theorem relative_cut_parent (P : PocketBelow d r s h δ)
    (G : SourceGeometry (o) d d r t δ h) : ReachParent r s :=
  ⟨P.low,(show Reach r h from G.top.1).lower P.low.le P.bound,
    fun _ ru us R => (lt_irrefl s) (P.closed ru us R)⟩

theorem relative_cut_not_cofinal (P : PocketBelow d r s h δ) :
    ¬ReachCofinal s s := by
  intro H
  obtain ⟨u, ru, us, R⟩ := H _ P.low
  exact (lt_irrefl s) (P.closed ru us R)

/-- A pin can always be shortened to the next point over its image:
the requested finite support then has no entries above that image. -/
theorem pin_shorten_to_successor (P : DirectPin r a b) (K : a ⋖ k) : DirectPin r a k := by
  have ab := P.shape.right 0 1 (by decide) le_rfl
  have ra := P.shape.le 0 (by decide)
  have rk := ra.trans_lt K.lt
  refine unfold_E.mpr ⟨?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · intro i j w z
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      exact rk
    · intro i j w z
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      exact K.lt
    · intro i z
      interval_cases i
      exacts [ra, le_rfl]
  intro F low
  classical
  let T := insert a F
  have sub : F ⊆ T := Finset.subset_insert _ _
  have aT : a ∈ T := Finset.mem_insert_self _ _
  obtain ⟨f,H⟩ := P.respond T (by
    intro z m
    rcases Finset.mem_insert.mp m with rfl | m
    · exact ab
    exact (K.le_of_lt (low _ m)).trans_lt ab)
  have fa := H.pin 0 (by decide) aT
  refine ⟨f, fun _ z _ w L => H.mono _ (sub z) _ (sub w) L,
    fun _ z L => H.fix _ (sub z) L, ?_, ?_, ?_⟩
  · intro i j m
    interval_cases i
    exacts [H.pin 0 (by decide) (sub m), (lt_irrefl k (low _ m)).elim]
  · intro z m
    rcases (K.le_of_lt (low _ m)).eq_or_lt with E | L
    · exact ((congrArg f E).trans fa).trans_lt rk
    exact ((H.mono _ (sub m) _ aT L).trans_eq fa).trans rk
  exact fun _ _ _ E I => H.keep _ _ _ E (fun _ j => ⟨sub (I _ j).1,sub (I _ j).2⟩)

theorem no_pin_from_enclosing_root (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (ra : r < a) (ah : a < h) : ¬PinnedFrom d r a := by
  intro W
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder a
  have kt := (le_of_not_gt (K.2 ah)).trans G.bound
  have P := pin_shorten_to_successor W.pin.choose_spec K
  have Md : Marked (Response 1 (cons r (fun _ => k)) (cons a (fun _ => k)) E E) k d d := by
    classical
    refine ⟨{d}, fun z m => ?_, fun _ _ R T => (R.fix _ (T (by simp)) PB.low).ge⟩
    obtain rfl := Finset.mem_singleton.mp m
    exact PB.low.trans (ra.trans K.lt)
  have R := (show Reach r h from G.top.1).lower ra.le ah.le
  have X := (G.row.plain hreg PB.no_incoming PB.no_cofinal) P
    (kt.trans_lt U.base.bound) (i:=0) (by decide) ra.le (ah.le.trans G.bound) R Md
  exact ra.ne (X.2 0 (by decide) le_rfl)

theorem relative_cut_no_incoming (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (sh : s < h) : ¬IncomingPin d s := by
  rintro ⟨b,B⟩
  rcases source_after_relative_cut hreg PB P le_rfl B.low B.reach with E | H
  · exact no_pin_from_enclosing_root hreg U PB G P.low sh (E ▸ B)
  exact B.lt.not_ge H


/-- The relative cut already has its whole source row. The exceptional
enclosing root supplies the mark at r; the relative cut supplies agreement. -/
theorem relative_cut_row (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (sh : s < h) : SourceRow (o) d s t δ := by
  intro n x y i e V si sy yt R Md
  have Rr := reach_trans (relative_cut_parent hreg P G).reach R
  have yh := G.top.2 Rr
  obtain ⟨Mr, Fixr⟩ := (G.row.plain hreg PB.no_incoming PB.no_cofinal) e V si
    (P.low.le.trans sy) yt Rr Md
  have roof := sy.trans_lt (e.shape.right _ _ si le_rfl)
  have Low : ∀ m < n, x m < s → x m = y m := by
    intro m mi xs
    rcases le_or_gt (x m) r with xr | rx
    · exact Fixr _ mi.le xr
    exact P.fixed e V roof.le Md mi rx.le xs
  have sx := le_of_not_gt fun X => X.not_ge (sy.trans_eq (Low _ si X).symm)
  have Ms := (relative_cut_parent hreg P G).mark e si sx R Mr
  refine .inl ⟨⟨Ms, fun _ B => (relative_cut_no_incoming hreg U PB G P sh ⟨_,B⟩).elim⟩,?_⟩
  intro m mi xs
  rcases xs.eq_or_lt with E | X
  · exact marked_finite e Ms mi (E.symm ▸ FiniteLayer.base _)
  rcases mi.eq_or_lt with E | M
  · exact (X.not_ge (E ▸ sx.trans (e.shape.left _ _ si le_rfl).le)).elim
  exact Low _ M X

theorem relative_cut_flat (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (N : ¬Step s) : FlatRoof r s := by
  intro n x y e X Y i si ry m mi
  have yt := ((e.shape.right _ _ si le_rfl).trans_eq Y).le.trans (P.bound.trans G.bound)
  have V := Y.trans_lt (P.bound.trans_lt (G.bound.trans_lt U.base.bound))
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra M
    have D := QuietObstruction.exceptional hreg U e V si (PB.low.le.trans ry) yt M
    exact N ⟨_, Y ▸ U.immediate hreg D.motion⟩
  have R := (show Reach r h from G.top.1).lower ry
    (((e.shape.right _ _ si le_rfl).trans_eq Y).le.trans P.bound)
  obtain ⟨_, Fix⟩ := (G.row.plain hreg PB.no_incoming PB.no_cofinal) e V si ry yt R Md
  rcases mi.eq_or_lt with rfl | m'
  · exact X.trans Y.symm
  rcases le_or_gt (x m) r with xr | xr
  · exact Fix _ mi xr
  exact P.fixed e V Y.ge Md m' xr.le ((e.shape.left _ _ m' le_rfl).trans_eq X)

theorem relative_cut_geometry (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (sh : s < h) (N : ¬Step s) :
    ∃ l, SourceGeometry (o) d r s t δ l ∧ l ≤ h := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have A := relative_cut_parent hreg P G
  have B := relative_cut_flat hreg U PB G P N
  have H (z) (R : Reach s z) := G.top.2 (reach_trans A.reach R)
  obtain ⟨l, T⟩ := bounded_reach_top H
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder s
  have kl := T.2 ((next_iff K).mpr (B.recurrent_of_limit A.lt A.reach N))
  have lh := H _ T.1
  exact ⟨l, ⟨A, N, relative_cut_row hreg U PB G P sh, B, K.lt.trans_le kl, T, lh.trans G.bound⟩, lh⟩

theorem relative_cut_prior_rows
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) :
    SourceRowsBefore (o) d s t δ := by
  intro b bs Mb R
  rcases source_after_relative_cut hreg PB P le_rfl Mb.choose_spec.1 R with E | H
  · exact E.symm ▸ G.row
  exact (bs.not_ge H).elim

/-- The first relative level through a nonstep relative cut is again
its exact greatest reach, with the original base replaced only in the
prefix test. No recursive construction of pockets is assumed. -/
theorem relative_cut_exact_level (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (sh : s < h) (N : ¬Step s)
    (Mr : AnyMotion (o) d r) :
    ∃ l, SourceGeometry (o) d r s t δ l ∧ l ≤ h ∧
      IsLeast {v | s ≤ v ∧ PrefixLevel r v} l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨l, S, lh⟩ := relative_cut_geometry hreg U PB G P sh N
  have NoAge : ∀ v, l < v → ¬Age r s v := fun _ lv =>
    thin_skip_parent_child_no_age hreg U (.inr Mr) S (lh.trans_lt (G.bound.trans_lt U.base.bound))
      (relative_cut_prior_rows hreg PB G P) (fun _ rv vs => P.level rv.le vs) lv
  have R : Reach s l := S.top.1
  refine ⟨l, S, lh, ⟨⟨S.longer.le, ?_⟩, ?_⟩⟩
  · obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder l
    exact (prefix_level_iff (P.low.trans S.longer) K).mpr fun H =>
      NoAge _ K.lt (E.comp (R.param P.low) H)
  · intro v V
    change s ≤ v ∧ PrefixLevel r v at V
    apply le_of_not_gt
    intro vl
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
    exact (prefix_level_iff (P.low.trans_le V.1) K).mp V.2
      (age_part hreg (R.param P.low) V.1 K.le (le_of_not_gt (K.2 vl)))

/-- A nonstep relative boundary admits no pin-based escape in any
marked row, because it is plain and has no incoming origins. -/
theorem relative_cut_plain (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (sh : s < h) :
    RowGuard d s t δ :=
  (relative_cut_row hreg U PB G P sh).plain hreg (relative_cut_no_incoming hreg U PB G P sh)
    (relative_cut_not_cofinal P)

#print axioms relative_cut_parent
#print axioms relative_cut_not_cofinal
#print axioms pin_shorten_to_successor
#print axioms relative_cut_no_incoming
#print axioms relative_cut_row
#print axioms relative_cut_flat
#print axioms relative_cut_geometry
#print axioms relative_cut_exact_level
#print axioms relative_cut_plain
end LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeBoundary
