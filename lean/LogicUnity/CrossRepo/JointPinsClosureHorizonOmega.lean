import LogicUnity.CrossRepo.JointPinsClosureHorizonLayer
import LogicUnity.CrossRepo.JointPinsClosureSourceRow

/-!
# Climbing ω layer-ends above a far roof

Starting from `gap_beyond_first_layer` (`d < r < a < w ⋖ k ⋖ c < j < l ≤ t < δ`),
we climb through an infinite sequence of layer ends `c = j 0 < j 1 < j 2 < ...`
below the horizon `l`:
- At every `n ≥ 1`, `j n < l`, `FixedBelow d (j n) δ`, `RowGuard d (j n) t δ`,
  `¬IncomingPin d (j n)`, and `¬FiniteLayer (j n) l`.
- At their supremum `u = sup_n (j n)`, we have `j 1 < u < l`,
  `FixedBelow d u δ`, `FlatRoof d u`, `CofinalCover (o) d u`, `SpineStop d u`,
  `¬IncomingPin d u`, and `∀ v, c < v → v < u → ¬ReachCofinal v v`.
- Moreover, either `ReachCofinal u u` (in which case `GuardTail d u t δ` and
  `AnyMotion (o) d u → SourceRow (o) d u t δ` hold), or `¬ReachCofinal u u`
  (in which case `RowGuard d u t δ` holds).
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
  JointPinsFiniteGapRigidity JointPinsClosureFiniteRankAdvance JointPinsClosureStuckLimit
  JointPinsClosureLimitHorizon SubtleOmega
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ z₀ : Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitCoreReduction
  DotJointPinsReachLimitRestoreOrigin
variable {n i : ℕ} {x y : ℕ → Ω} {m u : Ω}

/-- A cofinal point cannot be a successor. -/
theorem not_step_of_reachCofinal (C : ReachCofinal v v) : ¬Step v := by
  rintro ⟨b, K⟩
  obtain ⟨z, bz, zv, _⟩ := C b K.lt
  exact K.2 bz zv

omit [WellFoundedLT Ω] in
/-- A point strictly above `c` in a finite layer over `c` is a successor. -/
theorem step_of_finiteLayer_lt (F : FiniteLayer c v) (cv : c < v) : Step v := by
  obtain ⟨m, H⟩ := F
  cases m with
  | zero => exact (cv.ne (iterSucc_zero.mp H)).elim
  | succ m =>
    obtain ⟨b, _, K⟩ := H
    exact ⟨b, K⟩

/-- Finite witness forcing `u ≤ f u` on any `PosCopy` fixing `d` and not
lowering `r`, with witness set strictly below any `m > y > u`. -/
def MarkFromRoot (d r u : Ω) : Prop :=
  ∀ ⦃y m : Ω⦄, u < y → y < m →
    ∃ A : Finset Ω, (∀ z ∈ A, z < m) ∧
      ∀ ⦃F s f⦄, A ⊆ F → PosCopy s d F f → f d = d → r ≤ f r → u ≤ f u

namespace MarkFromRoot

theorem of_blockThrough (T : BlockThrough d r u u) : MarkFromRoot d r u := by
  intro y m uy ym
  obtain ⟨A, L, W⟩ := T
  exact ⟨A, fun z hz => (L z hz).trans_lt (uy.trans ym), fun _ _ _ Sub PC fd fr => W _ Sub _ _ PC fd fr⟩

theorem succ (H : MarkFromRoot d r u) {u' : Ω} (K : u ⋖ u') :
    MarkFromRoot d r u' := by
  classical
  intro y m u'y ym
  obtain ⟨A, L, W⟩ := H (K.lt.trans u'y) ym
  refine ⟨{u, u'} ∪ A, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl) | hz
    exacts [(K.lt.trans u'y).trans ym, u'y.trans ym, L z hz]
  intro F s f Sub PC fd fr
  have fu : u ≤ f u := W (Finset.subset_union_right.trans Sub) PC fd fr
  have lt : f u < f u' := PC.mono _ (Sub (by simp)) _ (Sub (by simp)) K.lt
  exact le_of_not_gt fun h => K.2 (fu.trans_lt lt) h

theorem finiteLayer (H : MarkFromRoot d r u) (F : FiniteLayer u v) :
    MarkFromRoot d r v := by
  obtain ⟨k, Hk⟩ := F
  induction k generalizing v with
  | zero =>
    obtain rfl := iterSucc_zero.mp Hk
    exact H
  | succ k ih =>
    obtain ⟨w, Hw, Kw⟩ := Hk
    exact (ih Hw).succ Kw

theorem layerEnd (H : MarkFromRoot d r u) (L : LayerEnd u v)
    {v' : Ω} (K : v ⋖ v') (R : Reach v v') : MarkFromRoot d r v := by
  classical
  intro y m vy ym
  have v'm : v' < m := (le_of_not_gt (K.2 vy)).trans_lt ym
  obtain ⟨A, LA, WA⟩ := H L.lt (vy.trans ym)
  refine ⟨{u, v, v'} ∪ A, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl) | hz
    exacts [L.lt.trans (vy.trans ym), vy.trans ym, v'm, LA z hz]
  intro F s f Sub PC fd fr
  have uF : u ∈ F := Sub (by simp)
  have vF : v ∈ F := Sub (by simp)
  have v'F : v' ∈ F := Sub (by simp)
  have fu : u ≤ f u := WA (Finset.subset_union_right.trans Sub) PC fd fr
  have ufv : u < f v := fu.trans_lt (PC.mono _ uF _ vF L.lt)
  by_contra! fvv
  have Ffv : FiniteLayer u (f v) := (L.all (f v) fvv).resolve_left ufv.not_gt
  have Rfv : Reach (f v) (f v') := PC.keep 0 _ _ R (fun _ _ => ⟨vF, v'F⟩)
  exact no_step_of_reach Rfv (PC.mono _ vF _ v'F K.lt) (step_of_finiteLayer_lt Ffv ufv)

end MarkFromRoot

/-- No point strictly between `r` and `v` is cofinal when `v ≤ u` and no point
in `[j, u)` is cofinal, so `ChainStop d d v m` holds for any `v < m` with
`¬ReachCofinal v v`. -/
theorem chainStop_of_noCofinal_below
    (B : FarRoof (o) d r a w k c l t δ) (P : ReachParent r j)
    (jv : j ≤ v) (noC : ∀ z, j ≤ z → z < v → ¬ReachCofinal z z)
    (nc : ¬ReachCofinal v v) (vm : v < m) : ChainStop d d v m := by
  classical
  obtain ⟨b, br, Q⟩ := B.pin
  obtain ⟨a₀, p₀, _, _, da₀, p₀b, Dp, _, _, _, _, L₀⟩ := Q
  have dr := B.below.low
  have rj := P.lt
  have a₀r : a₀ < r := (reach_le L₀).trans_lt br
  have p₀r : p₀ < r := p₀b.trans_lt br
  refine ⟨{d, a₀, p₀}, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact dr.trans (rj.trans (jv.trans_lt vm))
    · exact a₀r.trans (rj.trans (jv.trans_lt vm))
    · exact p₀r.trans (rj.trans (jv.trans_lt vm))
  intro F s f Sub PC R
  by_contra! df
  have dF : d ∈ F := Sub (by simp)
  have aF : a₀ ∈ F := Sub (by simp)
  have pF : p₀ ∈ F := Sub (by simp)
  have C : ReachCofinal (f d) (f d) :=
    (Dp.map PC dF aF pF).cofinal (PC.mono _ dF _ aF da₀)
  have fv : f d < v := (reach_le R).lt_of_ne fun e => nc (e ▸ C)
  have rf : r < f d := (B.below.source_above (rj.le.trans jv) df R).lt_of_ne
    fun e => B.below.no_cofinal (e.symm ▸ C)
  rcases lt_or_ge (f d) j with fj | jf
  · exact P.gap _ rf fj (R.lower fj.le jv)
  · exact noC _ jf fv C

/-- Same argument gives `SpineStop d u` when no point in `[j, u)` is cofinal. -/
theorem spineStop_of_noCofinal_below
    (B : FarRoof (o) d r a w k c l t δ) (P : ReachParent r j)
    (ju : j ≤ u) (noC : ∀ z, j ≤ z → z < u → ¬ReachCofinal z z) :
    SpineStop d u := by
  classical
  obtain ⟨b, br, Q⟩ := B.pin
  obtain ⟨a₀, p₀, _, _, da₀, p₀b, Dp, _, _, _, _, L₀⟩ := Q
  have dr := B.below.low
  have rj := P.lt
  have a₀r : a₀ < r := (reach_le L₀).trans_lt br
  have p₀r : p₀ < r := p₀b.trans_lt br
  refine ⟨{d, a₀, p₀}, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact dr.trans (rj.trans_le ju)
    · exact a₀r.trans (rj.trans_le ju)
    · exact p₀r.trans (rj.trans_le ju)
  intro F s b' f Sub PC _ fu R
  by_contra! df
  have dF : d ∈ F := Sub (by simp)
  have aF : a₀ ∈ F := Sub (by simp)
  have pF : p₀ ∈ F := Sub (by simp)
  have C : ReachCofinal (f d) (f d) :=
    (Dp.map PC dF aF pF).cofinal (PC.mono _ dF _ aF da₀)
  have rf : r < f d := (B.below.source_above (rj.le.trans ju) df R).lt_of_ne
    fun e => B.below.no_cofinal (e.symm ▸ C)
  rcases lt_or_ge (f d) j with fj | jf
  · exact P.gap _ rf fj (R.lower fj.le ju)
  · exact noC _ jf fu C

/-- `CofinalCover (o) d u` when no point in `[j, u)` is cofinal. -/
theorem cofinalCover_of_noCofinal_below
    (B : FarRoof (o) d r a w k c l t δ) (U : QuietObstruction q d t δ)
    (L : LayerEnd c j) (noC : ∀ z, j ≤ z → z < u → ¬ReachCofinal z z) :
    CofinalCover (o) d u := by
  intro v dv vu C
  rcases lt_or_ge v r with vr | rv
  · exact B.cover v dv vr C
  rcases rv.eq_or_lt with rfl | rv
  · exact (B.below.no_cofinal C).elim
  rcases lt_or_ge v j with vj | jv
  · rcases L.all v vj with vc | F
    · refine ⟨r, c, rv.le, B.roof.immediate hreg U B.below.low, ?_⟩
      intro y R
      have S := B.roof.local_seal hreg U B.below.low
      exact S.test.isolates S.low S.reach rv vc.le R
    · rcases F.le.eq_or_lt with rfl | cv
      · exact (not_step_of_reachCofinal C ⟨k, B.roof.second⟩).elim
      · exact (not_step_of_reachCofinal C (step_of_finiteLayer_lt F cv)).elim
  · exact (noC v jv vu C).elim

/-- Stepping `FixedBelow` across `u ⋖ u'` using `MarkFromRoot d r u` and
`ChainStop d d u`. -/
theorem fixedBelow_succ_of_mark
    (B : FarRoof (o) d r a w k c l t δ) (U : QuietObstruction q d t δ)
    (P : ReachParent r j) (ju : j ≤ u) (ul : u ≤ l)
    (Fu : FixedBelow d u δ) (Mu : MarkFromRoot d r u)
    (noC : ∀ z, j ≤ z → z < u → ¬ReachCofinal z z) (nc : ¬ReachCofinal u u)
    {u' : Ω} (K : u ⋖ u') : FixedBelow d u' δ := by
  classical
  intro n i x y e V u'y Md s dx xu'
  rcases (K.le_of_lt xu').eq_or_lt with hx | xu
  · refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun m => ?_
    have ru : r < u := P.lt.trans_le ju
    have du : d < u := B.below.low.trans ru
    have uy : u < y n := K.lt.trans_le u'y
    have Y := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans dx)
      (hx ▸ ul.trans B.top.bound)
    have Z : FixThrough d n x y := by
      by_contra N
      obtain ⟨A, T, W⟩ := chainStop_of_noCofinal_below hreg B P ju noC nc uy
      obtain ⟨_, _, PC, df, _, R, _⟩ :=
        rising_replies hreg U e V s (dx.trans_lt m) Y Md N A T
      exact df.not_ge (W (Finset.Subset.refl _) PC (hx ▸ R))
    have yl : y i ≤ l :=
      (B.level hreg U).blocks (age_motion (Z.relative_motion e s (hx ▸ du) m)) (hx ▸ ul)
    have ry : r ≤ y i := ru.le.trans (hx ▸ m.le)
    have Mr := (B.guard hreg e V s ry (yl.trans B.top.bound)
      ((show Reach r l from B.top.top.1).lower ry yl) Md).1
    obtain ⟨A, LA, WA⟩ := Mu (hx ▸ m) (e.shape.right _ _ s le_rfl)
    obtain ⟨Pm, LP, WP⟩ := Mr
    let G := {d, r, u, y i} ∪ (A ∪ Pm)
    obtain ⟨f, Resp, Fix⟩ := Z G (by
      intro z hz
      simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with (rfl | rfl | rfl | rfl) | hz | hz
      exacts [du.trans uy, ru.trans uy, uy, e.shape.right _ _ s le_rfl, LA z hz, LP z hz])
    have fd : f d = d := Fix d (by simp [G]) le_rfl
    have PC : PosCopy (x n) d G f :=
      ⟨Resp.mono, fun _ hm hg => Fix _ hm hg.le, Resp.bound, Resp.keep⟩
    have fr : r ≤ f r := WP _ _ Resp (fun _ hm => by simp [G, hm])
    have fu : u ≤ f u := WA (fun _ hm => by simp [G, hm]) PC fd fr
    have yG : y i ∈ G := by simp [G]
    exact fu.not_gt ((Resp.mono _ (by simp [G]) _ yG (hx ▸ m)).trans_eq
      ((Resp.pin _ s.le yG).trans hx))
  · exact Fu e V (K.le.trans u'y) Md s dx xu

/-- Extending `FixedBelow` across a `FiniteLayer u v` when `v ≤ l`,
`MarkFromRoot d r u`, `FixedBelow d u δ`, and no point in `[j, u]` is cofinal. -/
theorem fixedBelow_finiteLayer_succ
    (B : FarRoof (o) d r a w k c l t δ) (U : QuietObstruction q d t δ)
    (P : ReachParent r j) (ju : j ≤ u) (Fu : FixedBelow d u δ) (Mu : MarkFromRoot d r u)
    (noC : ∀ z, j ≤ z → z < u → ¬ReachCofinal z z) (nc : ¬ReachCofinal u u)
    (Fuv : FiniteLayer u v) (vl : v ≤ l) {v' : Ω} (Kv : v ⋖ v') :
    FixedBelow d v' δ := by
  obtain ⟨m, Hm⟩ := Fuv
  induction m generalizing v v' with
  | zero =>
    obtain rfl := iterSucc_zero.mp Hm
    exact fixedBelow_succ_of_mark hreg B U P ju vl Fu Mu noC nc Kv
  | succ m ih =>
    obtain ⟨w, Hw, Kw⟩ := Hm
    have Fw : FiniteLayer u w := ⟨m, Hw⟩
    have Fv : FixedBelow d v δ := ih (Kw.le.trans vl) Kw Hw
    have Mv : MarkFromRoot d r v := Mu.finiteLayer (Fw.next Kw)
    have noCv : ∀ z, j ≤ z → z < v → ¬ReachCofinal z z := by
      intro z jz zv C
      rcases lt_or_ge z u with zu | uz
      · exact noC z jz zu C
      rcases uz.eq_or_lt with rfl | uz
      · exact nc C
      exact not_step_of_reachCofinal C (step_of_finiteLayer_lt ((Fw.next Kw).lower uz.le zv.le) uz)
    have ncv : ¬ReachCofinal v v := fun C => not_step_of_reachCofinal C ⟨w, Kw⟩
    exact fixedBelow_succ_of_mark hreg B U P (ju.trans (Fw.next Kw).le) vl Fv Mv noCv ncv Kv

/-- Extending `FixedBelow` across a `LayerEnd u v` (`v ≤ l`). -/
theorem fixedBelow_layerEnd
    (B : FarRoof (o) d r a w k c l t δ) (U : QuietObstruction q d t δ)
    (P : ReachParent r j) (ju : j ≤ u) (Fu : FixedBelow d u δ) (Mu : MarkFromRoot d r u)
    (noC : ∀ z, j ≤ z → z < u → ¬ReachCofinal z z) (nc : ¬ReachCofinal u u)
    (Luv : LayerEnd u v) (vl : v ≤ l) : FixedBelow d v δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro n i x y e V vy Md s dx xv
  rcases Luv.all (x i) xv with xu | F
  · exact Fu e V (Luv.lt.le.trans vy) Md s dx xu
  · obtain ⟨w, Kw⟩ := exists_covBy_of_noMaxOrder (x i)
    have Fw : NearLayer u w := NearLayer.step (Or.inr F) Kw
    have wv : w < v := NearLayer.apart Fw Luv.out
    exact fixedBelow_finiteLayer_succ hreg B U P ju Fu Mu noC nc F (xv.le.trans vl) Kw
      e V (wv.le.trans vy) Md s dx Kw.lt

/-- Cannot have `FiniteLayer u l` when `u` is reached with `MarkFromRoot`,
`FixedBelow`, and no cofinal points in `[j, u]`. -/
theorem not_finiteLayer_to_horizon
    (X : MaxCofinalCover (o) d r t δ)
    (B : FarRoof (o) d r a w k c l t δ) (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (L : LayerEnd c j) (P : ReachParent r j)
    (jl : j ≤ l) (ju : j ≤ u) (Fu : FixedBelow d u δ) (Mu : MarkFromRoot d r u)
    (noC : ∀ z, j ≤ z → z < u → ¬ReachCofinal z z) (nc : ¬ReachCofinal u u)
    (Ful : FiniteLayer u l) : False := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨l', Kl⟩ := exists_covBy_of_noMaxOrder l
  have Fl' : FixedBelow d l' δ :=
    fixedBelow_finiteLayer_succ hreg B U P ju Fu Mu noC nc Ful le_rfl Kl
  have noCl' : ∀ z, j ≤ z → z < l' → ¬ReachCofinal z z := by
    intro z jz zl' C
    have zl : z ≤ l := Kl.le_of_lt zl'
    rcases lt_or_ge z u with zu | uz
    · exact noC z jz zu C
    rcases uz.eq_or_lt with rfl | uz
    · exact nc C
    exact not_step_of_reachCofinal C (step_of_finiteLayer_lt (Ful.lower uz.le zl) uz)
  have dl : d < l := B.below.low.trans B.top.longer
  have lt_t : l < t := by
    refine B.top.bound.lt_of_ne fun EqTop => ?_
    obtain ⟨n, x, y, i, e, Hy, V, s, G, m, Y⟩ := QuietObstruction.high_witness U
    have W := Hy.trans_le (e.shape.le _ le_rfl)
    have Z := (U.minimal.local_lower hreg U.base e Hy V s (U.limit.1.trans G) m Y).1
    have Md : Marked (Response n x y E E) (y n) d d := by
      by_contra N
      exact (U.immediate hreg (QuietObstruction.exceptional hreg U e V s
        (G.trans m).le Y N).motion).2 Z W
    have l'y : l' ≤ y n := le_of_not_gt (Kl.2 (EqTop.trans_lt W))
    have xl' : x i < l' := ((m.le.trans Y).trans_eq EqTop.symm).trans_lt Kl.lt
    exact m.ne (Fl' e V l'y Md s G.le xl')
  have closed : ∀ ⦃v y⦄, d < v → v ≤ l → Reach v y → y ≤ l := by
    intro v y dv vl R
    rcases lt_or_ge v r with vr | rv
    · exact (B.below.closed dv vr R).le.trans B.top.longer.le
    · exact B.top.top.2 (reach_trans ((show Reach r l from B.top.top.1).lower rv vl) R)
  have stop : ∀ ⦃v m₁ m₂⦄, d ≤ v → v ≤ l → l < m₁ → m₁ < m₂ → ChainStop d d v m₂ := by
    intro v m₁ m₂ dv vl lm₁ m₁m₂
    have lm₂ := lm₁.trans m₁m₂
    rcases lt_or_ge v j with vj | jv
    · exact B.stop_before hreg U J L jl dv vj (jl.trans_lt lm₂).le
    · exact chainStop_of_noCofinal_below hreg B P jv
        (fun z jz zv => noCl' z jz (zv.trans_le (vl.trans Kl.le)))
        (noCl' v jv (vl.trans_lt Kl.lt)) (vl.trans_lt lm₂)
  have fixed_l : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → l < y n →
      Marked (Response n x y E E) (y n) d d → i < n → d ≤ x i → x i ≤ l → x i = y i := by
    intro n i x y e V ly Md s dx xl
    exact Fl' e V (le_of_not_gt (Kl.2 ly)) Md s dx (xl.trans_lt Kl.lt)
  have Cov : CofinalCover (o) d l' := cofinalCover_of_noCofinal_below hreg B U L noCl'
  obtain ⟨b, br, Q⟩ := X.pin
  have Rdl : Reach d l := (U.limit.reach hreg U.lt.le).2.lower dl.le B.top.bound
  have Act : ActiveLevel (o) d l :=
    Cov.active hreg Q (br.trans B.top.longer) Rdl Kl.le
      (B.below.test_last hreg U B.top B.noAge B.active)
  have PTA : ProtectedThroughAct (o) d l t δ :=
    ⟨⟨dl.le, lt_t, B.level hreg U, closed, stop, fixed_l⟩, Act⟩
  exact (B.top.longer.trans Kl.lt).not_ge (X.bounds l' (PTA.to_below Kl) Cov)

/-- Data carried at each finite stage `n ≥ 1` of the ω-layer climb. -/
structure LayerStage (d r j l t δ : Ω) (v : Ω) : Prop where
  ge : j ≤ v
  lt : v < l
  fixed : FixedBelow d v δ
  mark : MarkFromRoot d r v
  row : RowGuard d v t δ
  noC : ∀ z, j ≤ z → z < v → ¬ReachCofinal z z
  nc : ¬ReachCofinal v v
  notFin : ¬FiniteLayer v l

include hreg in
/-- `LayerEnd u v` implies `¬Step v` and `¬ReachCofinal v v`. -/
theorem layerEnd_not_step (Luv : LayerEnd u v) : ¬Step v := by
  rintro ⟨b, Kb⟩
  obtain ⟨z, bz, zv⟩ := Luv.limit hreg Kb.lt
  exact Kb.2 bz zv

theorem layerEnd_not_cofinal (Luv : LayerEnd u v) : ¬ReachCofinal v v := by
  intro C
  obtain ⟨z, uz, zv, R⟩ := C u Luv.lt
  have F : FiniteLayer u z := (Luv.all z zv).resolve_left uz.not_gt
  exact no_step_of_reach R zv (step_of_finiteLayer_lt F uz)

/-- Advancing one layer-end `v → v_next` below `l`. -/
theorem LayerStage.step
    (X : MaxCofinalCover (o) d r t δ)
    (B : FarRoof (o) d r a w k c l t δ) (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (L : LayerEnd c j) (P : ReachParent r j)
    (jl : j ≤ l) (S : LayerStage d r j l t δ v)
    (rows : ∀ p, r ≤ p → p ≤ v → (p = r ∨ j ≤ p) → ¬Step p → RowGuard d p t δ) :
    ∃ v', LayerEnd v v' ∧ LayerStage d r j l t δ v' ∧
      ∀ p, r ≤ p → p ≤ v' → (p = r ∨ j ≤ p) → ¬Step p → RowGuard d p t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨v', v'l, Lvv'⟩ := layer_end (show ¬NearLayer v l from
    fun H => S.notFin (H.resolve_left S.lt.le.not_gt))
  have Fv' : FixedBelow d v' δ :=
    fixedBelow_layerEnd hreg B U P S.ge S.fixed S.mark S.noC S.nc Lvv' v'l
  have nsv' : ¬Step v' := layerEnd_not_step hreg Lvv'
  have ncv' : ¬ReachCofinal v' v' := layerEnd_not_cofinal Lvv'
  obtain ⟨v'', Kv'⟩ := exists_covBy_of_noMaxOrder v'
  have dv' : d < v' := B.below.low.trans (P.lt.trans (S.ge.trans_lt Lvv'.lt))
  have Rv'v'' : Reach v' v'' :=
    Fv'.further hreg U dv' (v'l.trans B.top.bound) nsv' Kv'
  have rv' : r < v' := P.lt.trans (S.ge.trans_lt Lvv'.lt)
  have Rrv' : Reach r v' := (show Reach r l from B.top.top.1).lower rv'.le v'l
  have v'_lt_l : v' < l := Kv'.lt.trans_le (B.top.top.2 (reach_trans Rrv' Rv'v''))
  have Mv' : MarkFromRoot d r v' := S.mark.layerEnd Lvv' Kv' Rv'v''
  have noCv' : ∀ z, j ≤ z → z < v' → ¬ReachCofinal z z := by
    intro z jz zv' C
    rcases lt_or_ge z v with zv | vz
    · exact S.noC z jz zv C
    rcases vz.eq_or_lt with rfl | vz
    · exact S.nc C
    exact not_step_of_reachCofinal C (step_of_finiteLayer_lt ((Lvv'.all z zv').resolve_left vz.not_gt) vz)
  obtain ⟨p, rp, Ppv'⟩ := reach_parent_of_gap hreg Rrv' rv' ncv'
  have nsp : ¬Step p := fun sp => no_step_of_reach Ppv'.reach Ppv'.lt sp
  have pv : p ≤ v := by
    by_contra! vp
    exact nsp (step_of_finiteLayer_lt ((Lvv'.all p Ppv'.lt).resolve_left vp.not_gt) vp)
  have hp : p = r ∨ j ≤ p := by
    rcases rp.eq_or_lt with rfl | rltp
    · exact .inl rfl
    · right
      by_contra! pj
      exact P.gap p rltp pj (Ppv'.reach.lower pj.le (S.ge.trans Lvv'.lt.le))
  have Wv' : RowGuard d v' t δ := Fv'.row Ppv' (rows p rp pv hp nsp) (B.below.low.le.trans rp)
  have notFin' : ¬FiniteLayer v' l := fun F =>
    not_finiteLayer_to_horizon hreg X B U J L P jl (S.ge.trans Lvv'.lt.le) Fv' Mv' noCv' ncv' F
  have rows' : ∀ p, r ≤ p → p ≤ v' → (p = r ∨ j ≤ p) → ¬Step p → RowGuard d p t δ := by
    intro p rp pv' hp' nsp'
    rcases pv'.eq_or_lt with rfl | pv'_lt
    · exact Wv'
    rcases le_or_gt p v with pv | vp
    · exact rows p rp pv hp' nsp'
    exact (nsp' (step_of_finiteLayer_lt ((Lvv'.all p pv'_lt).resolve_left vp.not_gt) vp)).elim
  exact ⟨v', Lvv', ⟨S.ge.trans Lvv'.lt.le, v'_lt_l, Fv', Mv', Wv', noCv', ncv', notFin'⟩, rows'⟩

/-- At a cofinal limit `u` with `GuardTail d u t δ` and `SpineStop d u`,
activity yields `SourceRow (o) d u t δ`. -/
theorem sourceRow_of_guardTail_spineStop (D : GuardTail d u t δ)
    (U : QuietObstruction q d t δ) (X : SpineStop d u)
    (M : AnyMotion (o) d u) : SourceRow (o) d u t δ := by
  intro n x y i e V s g v R A
  by_cases B : Marked (Response n x y E E) (y n) u u
  · refine Or.inl ⟨⟨B, ?_⟩, ?_⟩
    · intro b P
      exact (D.no_cross hreg U P.pin.choose_spec P.low P.lt (reach_refl _)).elim
    intro m r h
    rcases h.eq_or_lt with t | t
    · exact marked_finite e B r (t.symm ▸ FiniteLayer.base _)
    exact D.before e V s g v R A r t
  obtain ⟨K, H⟩ := (D.dichotomy hreg U X e V s g v R A).resolve_left B
  have T := D.pin hreg U M H K v R
  exact Or.inr ⟨K, T.active hreg M H.1, _, le_rfl, ⟨D.low, H.1, _, T⟩, B⟩

/-- Pushing past `gap_beyond_first_layer`: there is an infinite strictly
increasing sequence of layer ends `j_seq 0 < j_seq 1 < ...` with supremum
`u < l`, carrying `FixedBelow`, `FlatRoof`, `CofinalCover`, `SpineStop`,
`¬IncomingPin`, and either `GuardTail + (AnyMotion → SourceRow)` (if cofinal)
or `RowGuard` (if non-cofinal). -/
theorem gap_beyond_omega_layers (Gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ q d t δ r l a w k c j u, ∃ jseq : ℕ → Ω,
      δ ≤ (iterCore hreg 1).1 ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧ MaxCofinalCover (o) d r t δ ∧
      FarRoof (o) d r a w k c l t δ ∧ LayerEnd c j ∧ ReachParent r j ∧
      jseq 0 = j ∧ (∀ n, LayerEnd (jseq n) (jseq (n + 1))) ∧
      (∀ n, jseq n < u) ∧ (∀ z, z < u → ∃ n, z < jseq n) ∧
      j < u ∧ u < l ∧
      (∀ n, FixedBelow d (jseq n) δ ∧ RowGuard d (jseq n) t δ) ∧
      (∀ v, j ≤ v → v < u → ¬ReachCofinal v v) ∧
      FixedBelow d u δ ∧ FlatRoof d u ∧ CofinalCover (o) d u ∧
      SpineStop d u ∧ ¬IncomingPin d u ∧
      ((ReachCofinal u u ∧ GuardTail d u t δ ∧ (AnyMotion (o) d u → SourceRow (o) d u t δ)) ∨
       (¬ReachCofinal u u ∧ RowGuard d u t δ)) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q, d, t, δ, r, l, a, w, k, c, j, S, J, U, Pr, No, X, B, L, jl, P, Fj, Wj, _⟩ :=
    gap_beyond_first_layer hreg Gap
  have nsj : ¬Step j := layerEnd_not_step hreg L
  have ncj : ¬ReachCofinal j j := layerEnd_not_cofinal L
  obtain ⟨j', Kj⟩ := exists_covBy_of_noMaxOrder j
  have Rjj' : Reach j j' :=
    Fj.further hreg U (B.below.low.trans P.lt) (jl.le.trans B.top.bound) nsj Kj
  have Mc : MarkFromRoot d r c :=
    MarkFromRoot.of_blockThrough (B.roof.relative_roof hreg U B.below.low)
  have Mj : MarkFromRoot d r j := Mc.layerEnd L Kj Rjj'
  have notFinj : ¬FiniteLayer j l := fun F =>
    not_finiteLayer_to_horizon hreg X B U J L P jl.le le_rfl Fj Mj
      (fun _ jz zj => (jz.not_gt zj).elim) ncj F
  have S0 : LayerStage d r j l t δ j :=
    ⟨le_rfl, jl, Fj, Mj, Wj, fun _ jz zj => (jz.not_gt zj).elim, ncj, notFinj⟩
  have rows0 : ∀ p, r ≤ p → p ≤ j → (p = r ∨ j ≤ p) → ¬Step p → RowGuard d p t δ := by
    intro p rp pj hp _
    rcases hp with rfl | jp
    · exact B.guard hreg
    · exact (le_antisymm pj jp) ▸ Wj
  let Inv (v : Ω) : Prop :=
    LayerStage d r j l t δ v ∧
      ∀ p, r ≤ p → p ≤ v → (p = r ∨ j ≤ p) → ¬Step p → RowGuard d p t δ
  let stepFn : ∀ s : {v // Inv v}, {v' // LayerEnd s.1 v' ∧ Inv v'} := fun s =>
    let ex := LayerStage.step hreg X B U J L P jl.le s.2.1 s.2.2
    ⟨ex.choose, ex.choose_spec.1, ex.choose_spec.2.1, ex.choose_spec.2.2⟩
  let recSeq : ℕ → {v // Inv v} := fun n =>
    Nat.rec ⟨j, S0, rows0⟩ (fun _ prev => ⟨(stepFn prev).1, (stepFn prev).2.2⟩) n
  let jseq : ℕ → Ω := fun n => (recSeq n).1
  have hj0 : jseq 0 = j := rfl
  have hstep : ∀ n, LayerEnd (jseq n) (jseq (n + 1)) := fun n => (stepFn (recSeq n)).2.1
  have hstage : ∀ n, LayerStage d r j l t δ (jseq n) := fun n => (recSeq n).2.1
  have hrows : ∀ n p, r ≤ p → p ≤ jseq n → (p = r ∨ j ≤ p) → ¬Step p → RowGuard d p t δ :=
    fun n => (recSeq n).2.2
  -- Take u = least upper bound of jseq
  let Uset : Set Ω := {w | ∀ n, jseq n ≤ w}
  have hlU : l ∈ Uset := fun n => (hstage n).lt.le
  obtain ⟨u, huU, humin⟩ := (@wellFounded_lt Ω _ _).has_min Uset ⟨l, hlU⟩
  have ul : u ≤ l := le_of_not_gt fun h => humin l hlU h
  have hlt_u : ∀ n, jseq n < u := fun n => (hstep n).lt.trans_le (huU (n + 1))
  have hcof : ∀ z, z < u → ∃ n, z < jseq n := by
    intro z zu
    by_contra! h
    exact humin z h zu
  have ju : j < u := hj0 ▸ hlt_u 0
  have noCu : ∀ v, j ≤ v → v < u → ¬ReachCofinal v v := by
    intro v jv vu
    obtain ⟨n, vn⟩ := hcof v vu
    exact (hstage n).noC v jv vn
  have Fu : FixedBelow d u δ := by
    intro n i x y e V uy Md s dx xu
    obtain ⟨m, xm⟩ := hcof (x i) xu
    exact (hstage m).fixed e V ((huU m).trans uy) Md s dx xm
  have nsu : ¬Step u := by
    rintro ⟨b, Kb⟩
    obtain ⟨m, bm⟩ := hcof b Kb.lt
    exact Kb.2 bm (hlt_u m)
  obtain ⟨u', Ku⟩ := exists_covBy_of_noMaxOrder u
  have du : d < u := B.below.low.trans (P.lt.trans ju)
  have Ruu' : Reach u u' := Fu.further hreg U du (ul.trans B.top.bound) nsu Ku
  have ru : r < u := P.lt.trans ju
  have Rru : Reach r u := (show Reach r l from B.top.top.1).lower ru.le ul
  have u_lt_l : u < l := Ku.lt.trans_le (B.top.top.2 (reach_trans Rru Ruu'))
  have Flu : FlatRoof d u := Fu.flat hreg U (ul.trans B.top.bound) nsu
  have Ccu : CofinalCover (o) d u := cofinalCover_of_noCofinal_below hreg B U L noCu
  have Ssu : SpineStop d u := spineStop_of_noCofinal_below hreg B P ju.le noCu
  have nInc : ¬IncomingPin d u := by
    rintro ⟨b, Q⟩
    have rb := B.below.source_above (P.lt.le.trans ju.le) Q.low Q.reach
    rcases rb.eq_or_lt with rfl | rb
    · exact B.below.no_cofinal Q.cofinal
    rcases lt_or_ge b j with bj | jb
    · exact P.gap b rb bj (Q.reach.lower bj.le ju.le)
    · exact noCu b jb Q.lt Q.cofinal
  have hbranch :
      (ReachCofinal u u ∧ GuardTail d u t δ ∧ (AnyMotion (o) d u → SourceRow (o) d u t δ)) ∨
      (¬ReachCofinal u u ∧ RowGuard d u t δ) := by
    by_cases Cu : ReachCofinal u u
    · left
      have Gt : GuardTail d u t δ := by
        refine ⟨du, ul.trans B.top.bound, ?_⟩
        intro z zu
        obtain ⟨v, mv, vu, Rv⟩ := Cu (max j z) (max_lt ju zu)
        have jv : j < v := (le_max_left j z).trans_lt mv
        have zv : z < v := (le_max_right j z).trans_lt mv
        have nsv : ¬Step v := fun sv => no_step_of_reach Rv vu sv
        obtain ⟨m, vm⟩ := hcof v vu
        exact ⟨v, zv, vu, Rv, hrows m v (P.lt.le.trans jv.le) vm.le (.inr jv.le) nsv⟩
      exact ⟨Cu, Gt, fun M => sourceRow_of_guardTail_spineStop hreg Gt U Ssu M⟩
    · right
      obtain ⟨p, rp, Ppu⟩ := reach_parent_of_gap hreg Rru ru Cu
      have nsp : ¬Step p := fun sp => no_step_of_reach Ppu.reach Ppu.lt sp
      have hp : p = r ∨ j ≤ p := by
        rcases rp.eq_or_lt with rfl | rltp
        · exact .inl rfl
        · right
          by_contra! pj
          exact P.gap p rltp pj (Ppu.reach.lower pj.le ju.le)
      obtain ⟨m, pm⟩ := hcof p Ppu.lt
      have Wu : RowGuard d u t δ :=
        Fu.row Ppu (hrows m p rp pm.le hp nsp) (B.below.low.le.trans rp)
      exact ⟨Cu, Wu⟩
  exact ⟨q, d, t, δ, r, l, a, w, k, c, j, u, jseq, S, J, U, Pr, No, X, B, L, P,
    hj0, hstep, hlt_u, hcof, ju, u_lt_l,
    fun n => ⟨(hstage n).fixed, (hstage n).row⟩,
    noCu, Fu, Flu, Ccu, Ssu, nInc, hbranch⟩

/-- At a limit `u > j` with no cofinal points in `[j, u)` and `MarkFromRoot d r j`,
any outgoing `DirectPin u w k` forces `u ≤ f u` on any `PosCopy` fixing `d`
and not lowering `r` (with witness set strictly below any `m > k`). -/
theorem mark_of_directPin_above (Mj : MarkFromRoot d r j) (ju : j < u)
    (noC : ∀ z, j ≤ z → z < u → ¬ReachCofinal z z)
    (uw : u < w) (Dp : DirectPin u w k) (km : k < m) :
    ∃ A : Finset Ω, (∀ z ∈ A, z < m) ∧
      ∀ ⦃F s f⦄, A ⊆ F → PosCopy s d F f → f d = d → r ≤ f r → u ≤ f u := by
  classical
  have wk : w < k := Dp.shape.right 0 1 Nat.zero_lt_one le_rfl
  obtain ⟨Aj, LAj, WAj⟩ := Mj ju (uw.trans (wk.trans km))
  refine ⟨{j, u, w, k} ∪ Aj, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl | rfl) | hz
    exacts [ju.trans (uw.trans (wk.trans km)), uw.trans (wk.trans km), wk.trans km, km, LAj z hz]
  intro F s f Sub PC fd fr
  have jF : j ∈ F := Sub (by simp)
  have uF : u ∈ F := Sub (by simp)
  have wF : w ∈ F := Sub (by simp)
  have kF : k ∈ F := Sub (by simp)
  have fj : j ≤ f j := WAj (Finset.subset_union_right.trans Sub) PC fd fr
  have jfu : j < f u := fj.trans_lt (PC.mono _ jF _ uF ju)
  have C : ReachCofinal (f u) (f u) :=
    (Dp.map PC uF wF kF).cofinal (PC.mono _ uF _ wF uw)
  exact le_of_not_gt fun fuu => noC (f u) jfu.le fuu C

#print axioms mark_of_directPin_above
#print axioms not_finiteLayer_to_horizon
#print axioms LayerStage.step
#print axioms gap_beyond_omega_layers

end LogicUnity.CrossRepo.JointPinsClosure
