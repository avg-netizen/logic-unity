import LogicUnity.CrossRepo.DotJointPinsAccumulationEndpointTest
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPocketBelow
open JointPins JointPinsClosure JointPinsCoreLocation
open DotJointPinsAccumulationRelativeThrough DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationGlue DotJointPinsAccumulationHorizon
open DotJointPinsReachLimitGeometryWindow
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le)
open JointPinsRoom (Age)
open JointPinsSlidingDichotomy (PosCopy)
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {d r c s h δ : Ω}

/-- Half-open relative protection, retaining a single exempt root r.
This invariant is closed under accumulation without an active-level test. -/
structure PocketBelow (d r s h δ : Ω) : Prop where
  low : r < s
  bound : s ≤ h
  closed : ∀ ⦃u z⦄, r < u → u < s → Reach u z → z < s
  level : ∀ ⦃v⦄, r ≤ v → v < s → ∃ c, v ≤ c ∧ c < s ∧ PrefixLevel r c
  stop : ∀ ⦃v j l⦄, r ≤ v → v < s → s ≤ j →
    (j < l ∨ (j = l ∧ ¬Step j)) → ChainStop d r v l
  fixed : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → s ≤ y n →
    Marked (Response n x y E E) (y n) d d →
    i < n → r ≤ x i → x i < s → x i = y i

theorem PocketBelow.of_through (P : PocketThrough d r c h δ) (K : c ⋖ s) :
    PocketBelow d r s h δ where
  low := P.low.trans K.lt
  bound := le_of_not_gt (K.2 P.high)
  closed := fun _ _ ru us R => (P.closed ru (K.le_of_lt us) R).trans_lt K.lt
  level := fun _ _ vs => ⟨c, K.le_of_lt vs, K.lt, P.level⟩
  stop := fun _ _ l rv vs sj JL => by
    have sl : s < l := by
      rcases JL with jl | ⟨rfl, N⟩
      · exact sj.trans_lt jl
      · exact sj.lt_of_ne fun e => N ⟨c, e ▸ K⟩
    exact P.stop rv (K.le_of_lt vs) K.lt sl
  fixed := fun _ _ _ _ e V sy Md si rx xs =>
    P.fixed e V (K.lt.trans_le sy) Md si rx (K.le_of_lt xs)

theorem PocketBelow.of_limit
    (NE : ∃ s', s' < s ∧ PocketBelow d r s' h δ)
    (Lim : ∀ x < s, ∃ s', x < s' ∧ s' < s ∧ PocketBelow d r s' h δ)
    (B : s ≤ h) : PocketBelow d r s h δ where
  low := by
    obtain ⟨s', l, P⟩ := NE
    exact P.low.trans l
  bound := B
  closed := fun _ _ ru us R => by
    obtain ⟨s', us', s's, P⟩ := Lim _ us
    exact (P.closed ru us' R).trans s's
  level := fun _ rv vs => by
    obtain ⟨s', vs', s's, P⟩ := Lim _ vs
    obtain ⟨c, vc, cs', L⟩ := P.level rv vs'
    exact ⟨c, vc, cs'.trans s's, L⟩
  stop := fun _ j l rv vs sj JL => by
    obtain ⟨s', vs', s's, P⟩ := Lim _ vs
    have L : s' < l := by
      rcases JL with jl | ⟨rfl, _⟩
      · exact s's.trans (sj.trans_lt jl)
      · exact s's.trans_le sj
    exact P.stop rv vs' le_rfl (.inl L)
  fixed := fun _ _ _ _ e V sy Md si rx xs => by
    obtain ⟨s', xs', s's, P⟩ := Lim _ xs
    exact P.fixed e V (s's.le.trans sy) Md si rx xs'


theorem PocketBelow.exists_max (NE : ∃ s, PocketBelow d r s h δ) :
    ∃ s, PocketBelow d r s h δ ∧ ∀ s', PocketBelow d r s' h δ → s' ≤ s := by
  classical
  let U : Set Ω := {s | ∀ s', PocketBelow d r s' h δ → s' ≤ s}
  obtain ⟨s, H, M⟩ := (@wellFounded_lt Ω _ _).has_min U
    ⟨h, fun _ P => P.bound⟩
  by_cases Mem : PocketBelow d r s h δ
  · exact ⟨s, Mem, H⟩
  have Lim : ∀ b < s, ∃ u, b < u ∧ u < s ∧ PocketBelow d r u h δ := by
    intro b bs
    have Z : ¬∀ u, PocketBelow d r u h δ → u ≤ b := fun K => M b K bs
    push Not at Z
    obtain ⟨u, P, bu⟩ := Z
    exact ⟨u, bu, (H _ P).lt_of_ne (fun e => Mem (e ▸ P)), P⟩
  obtain ⟨u, P⟩ := NE
  have us := (H _ P).lt_of_ne (fun e => Mem (e ▸ P))
  exact ⟨s, PocketBelow.of_limit ⟨u, us, P⟩ Lim
    (le_of_not_gt (M h fun _ T => T.bound)), H⟩

variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q t : Ω}

theorem PocketBelow.not_horizon (P : PocketBelow d r h h δ)
    (U : QuietObstruction q d t δ) (PB : ThinProtectedBelow (o) d r t δ)
    (G : SourceGeometry (o) d d r t δ h) (Mr : AnyMotion (o) d r)
    (Max : ∀ s, ThinProtectedBelow (o) d s t δ → s ≤ r)
    (NoAge : ∀ z, h < z → ¬Age d r z) : False := by
  classical
  have Lev := (first_fixed_base_level_at_horizon hreg G NoAge).1.2
  have Ob := maximal_horizon_obstruction hreg U PB G Max Lev
  have Mh {b : Ω} (db : d < b) (R : Reach b h) : b = r ∨ b = h := by
    rcases (PB.source_above G.longer.le db R).eq_or_lt with E | rb
    · exact .inl E.symm
    rcases (reach_le R).eq_or_lt with E | bh
    · exact .inr E
    exact (lt_irrefl h (P.closed rb bh R)).elim
  have Tail : ∀ {n i : ℕ} {x y : ℕ → Ω}, E n x y → y n < δ → h < y n →
      Marked (Response n x y E E) (y n) d d →
      i < n → r ≤ x i → x i < h → x i = y i :=
    fun e V H Md i rx X => P.fixed e V H.le Md i rx X
  rcases G.bound.eq_or_lt with H | ht
  · have Fix : HorizonFixed d r h δ := by
      intro n i x y e V hy Md si rx xh
      rcases xh.eq_or_lt with E | X
      · exact (e.shape.le _ si.le).antisymm
          ((U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (PB.low.le.trans rx))
            (E.le.trans G.bound)).trans_eq (E.trans H).symm)
      exact Tail e V hy Md si rx X
    exact (Ob.resolve_left (not_not_intro Fix)).1.ne H
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r', Kr⟩ := exists_covBy_of_noMaxOrder r
  obtain ⟨j, J⟩ := exists_covBy_of_noMaxOrder h
  obtain ⟨l, L⟩ := exists_covBy_of_noMaxOrder j
  have jt := le_of_not_gt (J.2 ht)
  obtain ⟨A, AL, AT⟩ := no_lift_boundary hreg U PB G Mr Kr J.lt jt L.lt
  obtain ⟨B, BL, BT⟩ := no_lift_horizon hreg U G J.lt jt L.lt
  have Stops : HorizonStops d r h := by
    intro v j' l' rv vh hj' jl'
    have ll := le_of_not_gt (L.2 ((le_of_not_gt (J.2 hj')).trans_lt jl'))
    rcases vh.eq_or_lt with rfl | vh
    · refine ⟨A ∪ B, fun x m => ((Finset.mem_union.mp m).elim (AL x) (BL x)).trans_le ll, ?_⟩
      intro F s f I Q R
      by_contra! df
      exact (Mh df R).elim (AT (Finset.subset_union_left.trans I) Q) (BT (Finset.subset_union_right.trans I) Q)
    obtain ⟨T, TL, TT⟩ := P.stop rv vh hj'.le (.inl jl')
    refine ⟨A ∪ T, fun x m => (Finset.mem_union.mp m).elim (fun z => (AL _ z).trans_le ll) (TL x), ?_⟩
    intro F s f I Q R
    by_contra! df
    exact AT (Finset.subset_union_left.trans I) Q
      (le_antisymm (TT (Finset.subset_union_right.trans I) Q R) (PB.source_above rv df R))
  have Fix : HorizonFixed d r h δ := by
    intro n i x y e V hy Md si rx xh
    rcases xh.eq_or_lt with E | X
    · by_contra NE
      have m := (e.shape.le _ si.le).lt_of_ne NE
      have hy' := E.symm.trans_lt m
      have yY := e.shape.right _ _ si le_rfl
      have jy := le_of_not_gt (J.2 hy')
      have S := Stops rx xh J.lt (jy.trans_lt yY)
      have N : ¬FixThrough d n x y := by
        intro Fix
        obtain ⟨A, AL, AT⟩ := Lev
        let F := {h,y i} ∪ A
        obtain ⟨f, Q, Z⟩ := Fix F (by
          intro z b
          simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at b
          rcases b with (rfl | rfl) | b
          exacts [hy,yY,(AL _ b).trans_lt hy])
        have C : PosCopy (x n) d F f := ⟨Q.mono,fun _ b z => Z _ b z.le,Q.bound,Q.keep⟩
        have Fh := AT F Finset.subset_union_right _ _ _ C Z
        exact E.le.not_gt (Fh.trans_lt ((Q.mono _ (by simp [F]) _ (by simp [F]) hy').trans_eq
          (Q.pin _ si.le (by simp [F]))))
      obtain ⟨T, TL, TT⟩ := S
      have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (PB.low.le.trans rx)) (xh.trans G.bound)
      obtain ⟨_, _, Q, df, _, R, _⟩ := rising_replies hreg U e V si (PB.low.trans (G.longer.trans hy'))
        yt Md N T TL
      exact df.not_ge (TT (Finset.Subset.refl _) Q R)
    exact Tail e V hy Md si rx X
  exact (Ob.resolve_left (not_not_intro Fix)).2 Stops

theorem maximal_proper_pocket_cut
    (U : QuietObstruction q d t δ) (PB : ThinProtectedBelow (o) d r t δ)
    (G : SourceGeometry (o) d d r t δ h) (Mr : AnyMotion (o) d r)
    (Max : ∀ s, ThinProtectedBelow (o) d s t δ → s ≤ r)
    (NoAge : ∀ z, h < z → ¬Age d r z) (P : PocketThrough d r c h δ) :
    ∃ s, c < s ∧ s < h ∧ PocketBelow d r s h δ ∧
      ∀ u, PocketBelow d r u h δ → u ≤ s := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨j, K⟩ := exists_covBy_of_noMaxOrder c
  have Seed := PocketBelow.of_through P K
  obtain ⟨s, W, M⟩ := PocketBelow.exists_max ⟨j, Seed⟩
  have H : s < h := W.bound.lt_of_ne fun E =>
    PocketBelow.not_horizon hreg (E ▸ W) U PB G Mr Max NoAge
  exact ⟨s, K.lt.trans_le (M _ Seed), H, W, M⟩

#print axioms PocketBelow.of_through
#print axioms PocketBelow.of_limit
#print axioms PocketBelow.exists_max
#print axioms PocketBelow.not_horizon
#print axioms maximal_proper_pocket_cut
end LogicUnity.CrossRepo.DotJointPinsAccumulationPocketBelow
