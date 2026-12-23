import LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeThrough
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationEndpointTest
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open DotJointPinsAccumulationHorizon
open JointPinsRoom (Age)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open DotJointPinsReachLimitGeometryWindow DotJointPinsAccumulationGlue
open DotJointPinsAccumulationRelativeThrough
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r h : Ω}

def NoLift (d a l : Ω) : Prop :=
  ∃ A : Finset Ω, (∀ z ∈ A, z < l) ∧
    ∀ ⦃F s f⦄, A ⊆ F → PosCopy s d F f → f d ≠ a

def PocketsCofinal (d r h δ : Ω) : Prop :=
  ∀ v, r ≤ v → v < h → ∃ c, v ≤ c ∧ PocketThrough d r c h δ

/-- There is no second endpoint test to supply: preserving the original
reach to the point immediately above h excludes the image h itself. -/
theorem no_lift_horizon (U : QuietObstruction q d t δ)
    (G : SourceGeometry (o) d d r t δ h) {s l : Ω}
    (hs : h < s) (st : s ≤ t) (sl : s < l) : NoLift d h l := by
  classical
  have dh := G.parent.lt.trans G.longer
  refine ⟨{d,s}, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl | rfl
    exacts [dh.trans (hs.trans sl), sl]
  intro F a f I Q D
  have R := (U.limit.reach hreg U.lt.le).2.lower (dh.trans hs).le st
  have Rf : Reach (f d) (f s) := Q.keep _ _ _ R (fun _ _ => ⟨I (by simp), I (by simp)⟩)
  rw [D] at Rf
  have hf := (Q.mono _ (I (by simp)) _ (I (by simp)) (dh.trans hs))
  rw [D] at hf
  exact hf.not_ge (G.top.2 (reach_trans G.top.1 Rf))

theorem moved_base_at_horizon (PB : ThinProtectedBelow (o) d r t δ)
    (Cof : PocketsCofinal d r h δ) {b : Ω} (rh : r ≤ h)
    (db : d < b) (R : Reach b h) : b = r ∨ b = h := by
  have rb := PB.source_above rh db R
  rcases rb.eq_or_lt with e | rb
  · exact .inl e.symm
  rcases (reach_le R).eq_or_lt with e | bh
  · exact .inr e
  obtain ⟨c, bc, Pc⟩ := Cof b rb.le bh
  exact (Pc.high.not_ge (Pc.closed rb bc R)).elim

theorem horizon_stops_of_one_test (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (Cof : PocketsCofinal d r h δ) {j₀ l₀ : Ω} (hj₀ : h ⋖ j₀) (jl₀ : j₀ ⋖ l₀)
    (ht : h < t) (Test : NoLift d r l₀) : HorizonStops d r h := by
  classical
  intro v j l rv vh hj jl
  have jj := le_of_not_gt (hj₀.2 hj)
  have ll := le_of_not_gt (jl₀.2 (jj.trans_lt jl))
  obtain ⟨A, AL, AT⟩ := Test
  rcases vh.eq_or_lt with rfl | vh
  · obtain ⟨B, BL, BT⟩ := no_lift_horizon hreg U G hj₀.lt (le_of_not_gt (hj₀.2 ht)) jl₀.lt
    refine ⟨A ∪ B, fun x m => ((Finset.mem_union.mp m).elim (AL x) (BL x)).trans_le ll, ?_⟩
    intro F s f I Q R
    by_contra! df
    exact (moved_base_at_horizon hreg PB Cof G.longer.le df R).elim
      (AT (Finset.subset_union_left.trans I) Q) (BT (Finset.subset_union_right.trans I) Q)
  obtain ⟨c, vc, Pc⟩ := Cof v rv vh
  obtain ⟨B, BL, BT⟩ := Pc.stop rv vc (Pc.high.trans hj) jl
  refine ⟨A ∪ B, fun x m => (Finset.mem_union.mp m).elim (fun z => (AL _ z).trans_le ll) (BL x), ?_⟩
  intro F s f I Q R
  by_contra! df
  exact AT (Finset.subset_union_left.trans I) Q
    (le_antisymm (BT (Finset.subset_union_right.trans I) Q R) (PB.source_above rv df R))


theorem horizon_fixed_of_one_test (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (Cof : PocketsCofinal d r h δ) (Level : PrefixLevel d h)
    (Test : h = t ∨ ∃ j l, h ⋖ j ∧ j ⋖ l ∧ NoLift d r l) :
    HorizonFixed d r h δ := by
  classical
  intro n i x y e V hY Md si rx xh
  rcases xh.eq_or_lt with E | xh
  · have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (PB.low.le.trans rx)) (E.le.trans G.bound)
    rcases Test with HT | ⟨j,l,J,L,T⟩
    · exact (e.shape.le _ si.le).antisymm (yt.trans_eq (E.trans HT).symm)
    by_contra NE
    have m := (e.shape.le _ si.le).lt_of_ne NE
    have hy := E.symm.trans_lt m
    have yY := e.shape.right _ _ si le_rfl
    have N : ¬FixThrough d n x y := by
      intro H
      obtain ⟨A, AL, AT⟩ := Level
      let F := {h,y i} ∪ A
      obtain ⟨f, P, Z⟩ := H F (by
        intro z b
        simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at b
        rcases b with (rfl | rfl) | b
        exacts [hY,yY,(AL _ b).trans_lt hY])
      have Q : PosCopy (x n) d F f := ⟨P.mono,fun _ b z => Z _ b z.le,P.bound,P.keep⟩
      have Fh := AT F Finset.subset_union_right _ _ _ Q Z
      exact (E.le.not_gt (Fh.trans_lt ((Q.mono _ (by simp [F]) _ (by simp [F]) hy).trans_eq
        (P.pin _ si.le (by simp [F])))))
    obtain ⟨A, AL, AT⟩ := T
    have ll := le_of_not_gt (L.2 ((le_of_not_gt (J.2 hy)).trans_lt yY))
    obtain ⟨f, _, Q, df, fx, R, _⟩ := rising_replies hreg U e V si (PB.low.trans (G.longer.trans hy))
      yt Md N A (fun _ b => (AL _ b).trans_le ll)
    have R' : Reach (f d) h := E ▸ R
    have FX := (moved_base_at_horizon hreg PB Cof G.longer.le df R').resolve_right
      (fun F => (fx.trans_le E.le).ne F)
    exact AT (Finset.Subset.refl _) Q FX
  obtain ⟨c, xc, Pc⟩ := Cof (x i) rx xh
  exact Pc.fixed e V (Pc.high.trans hY) Md si rx xc

/-- The actual short pin into a moving first boundary excludes lifting
the old base to that boundary. Its mapped pin would violate the plain
source row at r. -/
theorem no_lift_boundary (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (Mr : AnyMotion (o) d r) {r' s l : Ω}
    (Kr : r ⋖ r') (hs : h < s) (st : s ≤ t) (sl : s < l) : NoLift d r l := by
  classical
  have r'h := le_of_not_gt (Kr.2 G.longer)
  have rs := G.longer.trans hs
  have r's := r'h.trans_lt hs
  have Pin := QuietObstruction.direct hreg U (Mr.choose_spec.trim Kr) (r'h.trans G.bound)
  refine ⟨{d,r,r',s}, ?_, ?_⟩
  · intro u m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl
    exacts [PB.low.trans (rs.trans sl), rs.trans sl, r's.trans sl, sl]
  intro F a f I Q Fd
  have dF : d ∈ F := I (by simp)
  have rF : r ∈ F := I (by simp)
  have pF : r' ∈ F := I (by simp)
  have sF : s ∈ F := I (by simp)
  have R := (U.limit.reach hreg U.lt.le).2.lower (PB.low.trans rs).le st
  have Rf : Reach r (f s) := Fd ▸ Q.keep _ _ _ R (fun _ _ => ⟨dF,sF⟩)
  have fh := G.top.2 Rf
  have ff := (Q.mono _ dF _ rF PB.low).trans_eq (rfl : f r = f r)
  rw [Fd] at ff
  have fr' := (Q.mono _ pF _ sF r's).trans_le fh
  have fr := (Q.mono _ rF _ pF Kr.lt).trans fr'
  have L : DirectPin r (f r) (f r') := Fd ▸ Pin.map Q dF rF pF
  have W : Marked (Response 1 (cons r (fun _ => f r')) (cons (f r) (fun _ => f r')) E E)
      (f r') d d := by
    refine ⟨{d}, ?_, ?_⟩
    · intro z m
      obtain rfl := Finset.mem_singleton.mp m
      exact PB.low.trans (ff.trans (Q.mono _ rF _ pF Kr.lt))
    intro A g P T
    exact (P.fix _ (T (Finset.mem_singleton_self d)) PB.low).ge
  have RR := (show Reach r h from G.top.1).lower ff.le fr.le
  have X := (G.row.plain hreg PB.no_incoming PB.no_cofinal) L
    (fr'.trans (G.bound.trans_lt U.base.bound)) (i := 0) (by decide)
    ff.le (fr.le.trans G.bound) RR W
  exact ff.ne (X.2 0 (by decide) le_rfl)

/-- Completion of the cofinal-pocket strategy requires only the
cofinal coverage, not a separate absolute endpoint hypothesis. -/
theorem maximal_horizon_not_pockets_cofinal
    (U : QuietObstruction q d t δ) (PB : ThinProtectedBelow (o) d r t δ)
    (G : SourceGeometry (o) d d r t δ h) (Mr : AnyMotion (o) d r)
    (Max : ∀ s, ThinProtectedBelow (o) d s t δ → s ≤ r)
    (NoAge : ∀ z, h < z → ¬Age d r z) :
    ¬PocketsCofinal d r h δ := by
  intro Cof
  have Lev := (first_fixed_base_level_at_horizon hreg G NoAge).1.2
  have Ob := maximal_horizon_obstruction hreg U PB G Max Lev
  rcases G.bound.eq_or_lt with E | ht
  · have Fix := horizon_fixed_of_one_test hreg U PB G Cof Lev (.inl E)
    exact (Ob.resolve_left (not_not_intro Fix)).1.ne E
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r', Kr⟩ := exists_covBy_of_noMaxOrder r
  obtain ⟨j, J⟩ := exists_covBy_of_noMaxOrder h
  obtain ⟨l, L⟩ := exists_covBy_of_noMaxOrder j
  have Test := no_lift_boundary hreg U PB G Mr Kr J.lt (le_of_not_gt (J.2 ht)) L.lt
  have Fix := horizon_fixed_of_one_test hreg U PB G Cof Lev (.inr ⟨j,l,J,L,Test⟩)
  have Stops := horizon_stops_of_one_test hreg U PB G Cof J L ht Test
  exact (Ob.resolve_left (not_not_intro Fix)).2 Stops

#print axioms no_lift_horizon
#print axioms moved_base_at_horizon
#print axioms horizon_stops_of_one_test
#print axioms horizon_fixed_of_one_test
#print axioms no_lift_boundary
#print axioms maximal_horizon_not_pockets_cofinal
end LogicUnity.CrossRepo.DotJointPinsAccumulationEndpointTest
