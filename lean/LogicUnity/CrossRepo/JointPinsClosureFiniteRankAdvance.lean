import LogicUnity.CrossRepo.JointPinsClosureFiniteEndAdvance

/-!
# Finite-Rank `FiniteEndBand` Dichotomy, Arbitrary Finite-Layer Liftability, and Transfinite Advancement

This module generalizes the `BelowStuckLimitDichotomy` machinery of
`JointPinsClosureStuckLimit`, `JointPinsClosureSecondLiftable`,
`JointPinsClosureLastMotion`, and `JointPinsClosureFiniteEndAdvance` from
Rank-1 stuck limits (where below-`M` obstructions are `RestartObstruction`s
with `b' = a'`) to arbitrary finite Cantor-Bendixson ranks `k : ℕ`:

1. `FiniteEndDichotomy hreg q₀ M t₀ δ₀` replaces the `RestartObstruction`
   branch of `BelowStuckLimitDichotomy` by an arbitrary advancing
   `FiniteEndBand`. Even without a uniform bound on the finite-layer length,
   this yields `QuietObstruction q₀ M t₀ δ₀` and the generalized response
   pinning `a' ≤ f b ≤ b'`.
2. `BoundedMotionDichotomy hreg k q₀ M t₀ δ₀` adds a uniform bound
   `MotionBound hreg k z a' b'` (at most `k` distinct `AnyMotion` inputs in
   `[a', b']`). This yields `(k + 1)`-point separation below any motion roof
   at `M`.
3. `ProperBand.finite_liftable` and `ProperBand.finite_terminal` generalize
   `ProperBand.second_liftable` / `ProperBand.second_terminal` from `p ⋖ b`
   to an arbitrary `FiniteLayer a p'` with `p' ⋖ b ≤ c` and `¬AnyMotion (o) d p'`.
4. Combining (2) and (3) yields `ProperBand.bounded_finite_end` and
   `bounded_finite_end_advance`: any stuck `RegionLimit q₀ M t₀ δ₀` below
   `x i` satisfying `BoundedMotionDichotomy hreg k` admits a `FiniteEndBand`
   with an alternating motion chain `AltMotionLayer hreg M m a b` (`m ≤ k`,
   `IterSucc (2 * m) a b`, `MotionBound hreg (k + 1) M a b`), a full
   `RestartRegion a r t₀ δ₀`, and a `Region w t₀ δ₀` strictly advancing
   `M < a ≤ r < w < x i`.
5. Connecting `BelowStuckLimitDichotomy` (`k = 1`) and `b' = a' ∨ p' ⋖ b'`
   (`k = 2`), this advances strictly past any Rank-2 stuck limit `M_ω < x i`
   of Rank-1 `FiniteEndBand` stuck limits, and isolates the exact remaining
   obstruction to transfinite closure as unbounded finite-layer motion counts
   (`∀ k, ¬BoundedMotionDichotomy hreg k`).
-/

namespace LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneBarriers
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsSlidingDichotomy
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open LogicUnity.CrossRepo.JointPinsClosure
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-! ## Section 1: Finite-layer helpers, `MotionBound`, and `AltMotionLayer` -/

omit [WellFoundedLT Ω] in
theorem finiteLayer_sub {a b x y : Ω} (D : FiniteLayer a b)
    (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) : FiniteLayer x y := by
  obtain ⟨m, hm⟩ := D.lower (hx.trans hxy) hy
  clear D hy
  induction m generalizing y with
  | zero =>
    obtain rfl := iterSucc_zero.mp hm
    exact (le_antisymm hx hxy) ▸ FiniteLayer.base a
  | succ m ih =>
    rcases hxy.eq_or_lt with rfl | hxy'
    · exact FiniteLayer.base x
    · obtain ⟨y', hy', hcov⟩ := hm
      exact (ih (hcov.le_of_lt hxy') hy').next hcov

theorem finiteLayer_prefixLevel {a b : Ω} (D : FiniteLayer a b) : PrefixLevel a b := by
  obtain ⟨m, hm⟩ := D
  induction m generalizing b with
  | zero =>
    obtain rfl := iterSucc_zero.mp hm
    exact PrefixLevel.base a
  | succ m ih =>
    obtain ⟨b', hb', hcov⟩ := hm
    exact (ih hb').next hcov

/-- At most `k` distinct `AnyMotion (o) d _` inputs lie in `[a, b]`. -/
def MotionBound (k : ℕ) (d a b : Ω) : Prop :=
  ∀ (s : Fin (k + 1) → Ω), StrictMono s →
    (∀ j, a ≤ s j ∧ s j ≤ b ∧ AnyMotion (o) d (s j)) → False

theorem MotionBound.mono {k₁ k₂ : ℕ} {d a b : Ω} (hk : k₁ ≤ k₂)
    (H : MotionBound hreg k₁ d a b) : MotionBound hreg k₂ d a b := by
  intro s hs hmem
  let emb : Fin (k₁ + 1) → Fin (k₂ + 1) := Fin.castLE (Nat.succ_le_succ hk)
  refine H (fun j => s (emb j)) ?_ (fun j => hmem (emb j))
  intro i j hij
  exact hs (show (emb i : ℕ) < emb j from hij)

theorem motionBound_one_of_eq (d a : Ω) : MotionBound hreg 1 d a a := by
  intro s hs hmem
  have h0 : s 0 = a := le_antisymm (hmem 0).2.1 (hmem 0).1
  have h1 : s 1 = a := le_antisymm (hmem 1).2.1 (hmem 1).1
  exact (hs (by decide : (0 : Fin 2) < 1)).ne (h0.trans h1.symm)

/-- An alternating chain of `m` steps `a = b₀ ⋖ p₀ ⋖ b₁ ⋖ ... ⋖ bₘ` where
each odd point `pⱼ` satisfies `¬AnyMotion (o) d pⱼ`. -/
inductive AltMotionLayer (d : Ω) : ℕ → Ω → Ω → Prop where
  | zero (a : Ω) : AltMotionLayer d 0 a a
  | step {m : ℕ} {a b p b' : Ω} :
      AltMotionLayer d m a b → b ⋖ p → ¬AnyMotion (o) d p → p ⋖ b' →
      AltMotionLayer d (m + 1) a b'

theorem AltMotionLayer.iterSucc {m : ℕ} {d a b : Ω}
    (H : AltMotionLayer hreg d m a b) : IterSucc (2 * m) a b := by
  induction H with
  | zero a => exact iterSucc_zero.mpr rfl
  | @step m a b p b' _ hbp _ hpb' ih =>
    have h1 : IterSucc (2 * m + 1) a p := ⟨b, ih, hbp⟩
    have h2 : IterSucc (2 * m + 2) a b' := ⟨p, h1, hpb'⟩
    simpa [Nat.mul_succ] using h2

theorem AltMotionLayer.finiteLayer {m : ℕ} {d a b : Ω}
    (H : AltMotionLayer hreg d m a b) : FiniteLayer a b :=
  ⟨2 * m, H.iterSucc hreg⟩

theorem AltMotionLayer.le {m : ℕ} {d a b : Ω}
    (H : AltMotionLayer hreg d m a b) : a ≤ b :=
  (H.finiteLayer hreg).le

theorem AltMotionLayer.motionBound {m : ℕ} {d a b : Ω}
    (H : AltMotionLayer hreg d m a b) : MotionBound hreg (m + 1) d a b := by
  induction H with
  | zero a => exact motionBound_one_of_eq hreg d a
  | @step m a b p b' _ hbp hnp hpb' ih =>
    intro s hs hmem
    refine ih (fun j => s j.castSucc) ?_ ?_
    · intro i j hij
      exact hs (Fin.castSucc_lt_castSucc_iff.mpr hij)
    · intro j
      have hlt : s j.castSucc < b' :=
        (hs (Fin.castSucc_lt_last j)).trans_le (hmem (Fin.last _)).2.1
      have hlep : s j.castSucc ≤ p := hpb'.le_of_lt hlt
      have hltp : s j.castSucc < p :=
        hlep.lt_of_ne fun heq => hnp (heq ▸ (hmem j.castSucc).2.2)
      exact ⟨(hmem j.castSucc).1, hbp.le_of_lt hltp, (hmem j.castSucc).2.2⟩

theorem motionBound_two_of_second {q d a p c t δ b : Ω}
    (U : QuietObstruction q d t δ) (B : ProperBand (o) d a p c t δ)
    (M : Motion (o) p d a) (hba : b = a ∨ p ⋖ b) :
    MotionBound hreg 2 d a b := by
  rcases hba with rfl | hpb
  · exact (motionBound_one_of_eq hreg d b).mono hreg (by decide : 1 ≤ 2)
  · have hnp : ¬AnyMotion (o) d p := by
      rintro ⟨_, H⟩
      exact M.1.ne (U.quiet_at hreg H (B.low.trans B.high) _ _ _ M.2 rfl
        1 (by decide) U.limit.1.le)
    exact (AltMotionLayer.step (AltMotionLayer.zero a) B.step hnp hpb).motionBound hreg

/-! ## Section 2: `FiniteEndDichotomy` and `BoundedMotionDichotomy` -/

/-- General below-`M` dichotomy allowing arbitrary advancing `FiniteEndBand`s
in Case 2. -/
def FiniteEndDichotomy (q₀ M t₀ δ₀ : Ω) : Prop :=
  ∀ z, q₀ ≤ z → z < M → Reach z t₀ →
    (∃ r w, RestartRegion z r t₀ δ₀ ∧ r < w ∧ w < M ∧
      LevelNet z w δ₀ ∧ Region w t₀ δ₀) ∨
    (∃ q' a p b r w, q₀ ≤ q' ∧ q' < z ∧
      FiniteEndBand hreg q' z a p t₀ t₀ δ₀ b r ∧
      RestartRegion a r t₀ δ₀ ∧ RestartChild a r w t₀ t₀ δ₀ ∧
      Region w t₀ δ₀ ∧ w < M)

/-- Rank-`k` below-`M` dichotomy: every Case-2 `FiniteEndBand` below `M`
satisfies `MotionBound hreg k z a b`. -/
def BoundedMotionDichotomy (k : ℕ) (q₀ M t₀ δ₀ : Ω) : Prop :=
  ∀ z, q₀ ≤ z → z < M → Reach z t₀ →
    (∃ r w, RestartRegion z r t₀ δ₀ ∧ r < w ∧ w < M ∧
      LevelNet z w δ₀ ∧ Region w t₀ δ₀) ∨
    (∃ q' a p b r w, q₀ ≤ q' ∧ q' < z ∧
      FiniteEndBand hreg q' z a p t₀ t₀ δ₀ b r ∧
      MotionBound hreg k z a b ∧
      RestartRegion a r t₀ δ₀ ∧ RestartChild a r w t₀ t₀ δ₀ ∧
      Region w t₀ δ₀ ∧ w < M)

theorem BoundedMotionDichotomy.toFiniteEnd {k : ℕ} {q₀ M t₀ δ₀ : Ω}
    (H : BoundedMotionDichotomy hreg k q₀ M t₀ δ₀) :
    FiniteEndDichotomy hreg q₀ M t₀ δ₀ := by
  intro z hqz hzM hRz
  rcases H z hqz hzM hRz with h1 | ⟨q', a, p, b, r, w, h1, h2, D, _, R, N, Rw, wM⟩
  · exact Or.inl h1
  · exact Or.inr ⟨q', a, p, b, r, w, h1, h2, D, R, N, Rw, wM⟩

theorem BoundedMotionDichotomy.mono {k₁ k₂ : ℕ} {q₀ M t₀ δ₀ : Ω}
    (hk : k₁ ≤ k₂) (H : BoundedMotionDichotomy hreg k₁ q₀ M t₀ δ₀) :
    BoundedMotionDichotomy hreg k₂ q₀ M t₀ δ₀ := by
  intro z hqz hzM hRz
  rcases H z hqz hzM hRz with h1 | ⟨q', a, p, b, r, w, h1, h2, D, mb, R, N, Rw, wM⟩
  · exact Or.inl h1
  · exact Or.inr ⟨q', a, p, b, r, w, h1, h2, D, mb.mono hreg hk, R, N, Rw, wM⟩

include hreg in
/-- Every `RestartObstruction` is a `QuietObstruction`. -/
theorem restartObstruction_to_quietObstruction {q d t δ : Ω}
    (U : RestartObstruction q d t δ) : QuietObstruction q d t δ :=
  ⟨⟨U.base, U.limit, U.lt, fun _ _ _ e hM hv _ j qx xM =>
      U.quiet hreg e hM hv j qx xM⟩,
   U.minimal, U.moving, U.stuck, U.far⟩

/-- `BelowStuckLimitDichotomy` embeds into `BoundedMotionDichotomy hreg 1`. -/
theorem belowStuckLimitDichotomy_to_boundedMotion_one {q₀ M t₀ δ₀ : Ω}
    (H : BelowStuckLimitDichotomy hreg q₀ M t₀ δ₀) :
    BoundedMotionDichotomy hreg 1 q₀ M t₀ δ₀ := by
  intro z hqz hzM hRz
  rcases H z hqz hzM hRz with h1 | ⟨q', a, p, w, hq'0, hq'z, U', B', R', N', Rw, wM⟩
  · exact Or.inl h1
  · have Q' : QuietObstruction q' z t₀ δ₀ := restartObstruction_to_quietObstruction hreg U'
    obtain ⟨a₀, p₀, c₀, B₀, M₀⟩ := Q'.proper_band hreg
    have ha : a₀ = a := by
      rcases lt_trichotomy a₀ a with hlt | heq | hgt
      · obtain ⟨b', hb'1, _, C'⟩ := B'.first.below _ hlt
        exact (B₀.first.upper _ C').not_ge hb'1.le |>.elim
      · exact heq
      · obtain ⟨b', hb'1, _, C'⟩ := B₀.first.below _ hgt
        exact (B'.first.upper _ C').not_ge hb'1.le |>.elim
    subst ha
    have hp : p₀ = p := by
      rcases lt_trichotomy p₀ p with hlt | heq | hgt
      · exact (B'.step.2 B₀.step.lt hlt).elim
      · exact heq
      · exact (B₀.step.2 B'.step.lt hgt).elim
    subst hp
    have D' : FiniteEndBand hreg q' z a₀ p₀ t₀ t₀ δ₀ a₀ p₀ :=
      ⟨B', Q', M₀, FiniteLayer.base a₀, B'.step,
       B'.finite_below hreg Q' ((FiniteLayer.base a₀).next B'.step), M₀,
       fun u hu hut => le_of_not_gt fun hgt => B'.no_move hreg U' hgt hut hu⟩
    exact Or.inr ⟨q', a₀, p₀, a₀, p₀, w, hq'0, hq'z, D',
      motionBound_one_of_eq hreg z a₀, R', N', Rw, wM⟩

/-! ## Section 3: `QuietObstruction`, generalized `pin_response`, and `(k + 1)`-point separation -/

/-- Any stuck `RegionLimit` below a moving witness satisfying `FiniteEndDichotomy`
is a `QuietObstruction`. -/
theorem finite_end_dichotomy_quietObstruction {q₀ M t₀ δ₀ : Ω} {n i : ℕ} {x y : ℕ → Ω}
    (K : MinimalMixed t₀ δ₀) (T₀ : Region q₀ t₀ δ₀)
    (e : E n x y) (h : t₀ < x n) (v : y n < δ₀) (j : i < n)
    (g : q₀ < x i) (l : x i < y i) (u : y i ≤ t₀)
    (L : RegionLimit q₀ M t₀ δ₀) (M_stuck : ∀ r, ¬RestartRegion M r t₀ δ₀)
    (M_lt : M < x i)
    (dich : FiniteEndDichotomy hreg q₀ M t₀ δ₀) :
    QuietObstruction q₀ M t₀ δ₀ := by
  have M_lt_t : M < t₀ := M_lt.trans (l.trans_le u)
  have quiet : ∀ n' (x' y' : ℕ → Ω), E n' x' y' → M ≤ y' n' → y' n' < δ₀ →
      ∀ i' < n', q₀ ≤ x' i' → x' i' < M → x' i' = y' i' := by
    intro n' x' y' e' hM hv i' ji' qx xM
    refine (e'.shape.le _ ji'.le).eq_or_lt.resolve_right ?_
    intro xlt
    obtain ⟨z, qz, ⟨zx, Rz⟩, zmax⟩ := greatest_start hreg T₀.top.1 qx (xM.trans M_lt_t).le
    have zM : z < M := zx.trans_lt xM
    rcases dich z qz zM Rz with
      ⟨r, w, Rz', rw, wM, net, Rw⟩ | ⟨q', a', p', b', r', w, _, _, D', R', N', _, wM⟩
    · have xw : x' i' < w := lt_of_not_ge fun wx =>
        (Rz'.lower.trans_lt rw).not_ge
          (zmax (show w ∈ {u | u ≤ x' i' ∧ Reach u t₀} from ⟨wx, Rw.top.1⟩))
      rcases zx.eq_or_lt with rfl | zx_lt
      · have yi_le : y' i' ≤ t₀ := Rz'.proper _ _ _ e' hv _ ji' le_rfl (zM.trans M_lt_t).le
        exact (lt_irrefl _ (Rz'.over e' hv ji' xlt yi_le (rw.trans (wM.trans_le hM)))).elim
      · obtain ⟨b', xlb', _, wb', _, D⟩ := net _ xw
        have M_row := descend hreg e' (JointPinsCoreHardWalls.reach_refl _) ji'
          (e'.shape.right _ _ ji' le_rfl) xlt
        exact M_row.1.ne (D _ _ _ M_row.2 (wb'.trans_le (wM.le.trans hM)) hv 1 (by decide) zx_lt xlb')
    · have xa : x' i' < a' := lt_of_not_ge fun ax =>
        D'.band.first.lt.not_ge
          (zmax (show a' ∈ {u | u ≤ x' i' ∧ Reach u t₀} from ⟨ax, R'.top.1⟩))
      have yi_le : y' i' ≤ t₀ := T₀.proper _ _ _ e' hv _ ji' qx (xM.trans M_lt_t).le
      have r'_lt_yn : r' < y' n' := N'.past.trans (wM.trans_le hM)
      have mk := D'.mark hreg e' r'_lt_yn hv ji' (zx.trans xlt.le) yi_le
      exact xlt.ne (D'.band.first.hold hreg e'
        ((D'.layer_top hreg).le.trans_lt r'_lt_yn).le hv ji' zx xa mk).1
  have moving : ¬FixedBetween M t₀ δ₀ := fun D =>
    l.ne (D _ _ _ e h v i j M_lt (l.le.trans u))
  obtain ⟨s, _⟩ := K.local_lower hreg T₀ e h v j g l u
  have Z := L.no_finite hreg M_lt_t T₀.bound e j M_lt.le l s
    (h.trans_le (e.shape.le _ le_rfl))
  exact ⟨⟨T₀, L, M_lt_t, quiet⟩, K, moving, M_stuck, fun H => Z (H.down (l.le.trans u))⟩

/-- Generalized response pinning under `FiniteEndDichotomy`: any `PosCopy`
response `f` to `P : Motion (o) s d b` (`b < r`, `s ≤ r`, `Age d b r`)
forces `f d` into Case 2 with `a' ≤ f b ≤ b'` and `AnyMotion (o) (f d) (f b)`. -/
theorem finite_end_dichotomy_pin_response {q d t δ r b s a : Ω}
    (U : QuietObstruction q d t δ)
    (dich : FiniteEndDichotomy hreg q d t δ)
    {F : Finset Ω} {f : Ω → Ω}
    (H : PosCopy a (o) F f) (fo : f (o) = (o)) (fr : f r = d)
    (O : (o) ∈ F) (D_mem : d ∈ F) (B_mem : b ∈ F) (T_mem : s ∈ F) (Y : r ∈ F)
    (g : q < f d) (j : f d < d) (W : Reach (f d) d)
    (P : Motion (o) s d b) (l : b < r) (z : s ≤ r) (A : Age d b r) :
    ∃ q' a' p' b' r' w, q ≤ q' ∧ q' < f d ∧
      FiniteEndBand hreg q' (f d) a' p' t t δ b' r' ∧
      RestartRegion a' r' t δ ∧ RestartChild a' r' w t t δ ∧
      Region w t δ ∧ w < d ∧
      a' ≤ f b ∧ f b ≤ b' ∧ AnyMotion (o) (f d) (f b) := by
  have R := (U.limit.reach hreg U.lt.le).2
  have Z := A.map H D_mem B_mem Y
  rw [fr] at Z
  have V := P.map H O D_mem B_mem T_mem
  rw [fo] at V
  have v' : f b < d := (H.mono _ B_mem _ Y l).trans_eq fr
  have s' : f s ≤ d := z.eq_or_lt.elim (fun m => ((congrArg f m).trans fr).le)
    (fun m => ((H.mono _ T_mem _ Y m).trans_eq fr).le)
  rcases dich (f d) g.le j (JointPinsCoreHardWalls.reach_trans W R) with
    ⟨c', u', J, cu, ud, _, _⟩ | ⟨q', a', p', b', r', w, hq', hq'fd, D', R', N', Rw, wd⟩
  · have h' : f b < c' := lt_of_not_ge fun h =>
      lt_irrefl _ (J.over V.2 (s'.trans_lt (U.lt.trans U.base.bound)) (i := 1)
        (by decide) V.1 (v'.trans U.lt).le (h.trans_lt V.hi))
    exact ((cu.trans ud).not_ge (J.start.blocks Z h'.le)).elim
  · have fb_le : f b ≤ b' := D'.last (f b) ⟨f s, V⟩ (v'.trans U.lt).le
    have fb_ge : a' ≤ f b := le_of_not_gt fun hlt => by
      obtain ⟨b_tmp, fbb', b'a', C'⟩ := D'.band.first.below _ hlt
      have b'd : b_tmp < d := b'a'.trans ((D'.layer_top hreg).le.trans_lt (N'.past.trans wd))
      exact b'd.not_ge (C'.level.blocks Z fbb'.le)
    exact ⟨q', a', p', b', r', w, hq', hq'fd, D', R', N', Rw, wd, fb_ge, fb_le, ⟨f s, V⟩⟩

/-- Uniqueness of `[a, b]` endpoints across any two `FiniteEndBand`s at the
same `(d, t, δ)`. -/
theorem finiteEndBand_unique_bounds {q₁ q₂ d a₁ a₂ p₁ p₂ t δ b₁ b₂ r₁ r₂ : Ω}
    (D₁ : FiniteEndBand hreg q₁ d a₁ p₁ t t δ b₁ r₁)
    (D₂ : FiniteEndBand hreg q₂ d a₂ p₂ t t δ b₂ r₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · obtain ⟨b', h1, _, C'⟩ := D₂.band.first.below _ hlt
      exact (D₁.band.first.upper _ C').not_ge h1.le |>.elim
    · exact heq
    · obtain ⟨b', h1, _, C'⟩ := D₁.band.first.below _ hgt
      exact (D₂.band.first.upper _ C').not_ge h1.le |>.elim
  have hb : b₁ = b₂ :=
    le_antisymm
      (D₂.last b₁ ⟨r₁, D₁.motion⟩ (D₁.step.lt.trans D₁.below).le)
      (D₁.last b₂ ⟨r₂, D₂.motion⟩ (D₂.step.lt.trans D₂.below).le)
  exact ⟨ha, hb⟩

/-- **`(k + 1)`-point separation under `BoundedMotionDichotomy hreg k`**:
for any `N : Motion (o) u d r` (`r ≤ t`), there cannot exist `k + 1` strictly
increasing points below `r` all having `AnyMotion (o) d _` and `Age d _ r`. -/
theorem bounded_motion_separation {k : ℕ} {q d t δ u r : Ω}
    (U : QuietObstruction q d t δ)
    (dich : BoundedMotionDichotomy hreg k q d t δ)
    (N : Motion (o) u d r) (hr : r ≤ t)
    (s : Fin (k + 1) → Ω) (hs : StrictMono s)
    (hlt : ∀ j, s j < r)
    (hM : ∀ j, AnyMotion (o) d (s j))
    (hA : ∀ j, Age d (s j) r) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p, w⟩ := exists_covBy_of_noMaxOrder d
  choose t_cov ht_cov using fun j : Fin (k + 1) => exists_covBy_of_noMaxOrder (s j)
  have hP : ∀ j, Motion (o) (t_cov j) d (s j) := fun j =>
    let ⟨_, Mj⟩ := hM j
    Mj.trim (ht_cov j)
  have htle : ∀ j, t_cov j ≤ r := fun j => le_of_not_gt ((ht_cov j).2 (hlt j))
  have R := (U.limit.reach hreg U.lt.le).2
  let F : Finset Ω :=
    insert (o) (insert d (insert r (Finset.univ.image s ∪ Finset.univ.image t_cov)))
  have hFu : ∀ x ∈ F, x < u := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact N.lo.trans (N.1.trans N.hi)
    · exact N.1.trans N.hi
    · exact N.hi
    · exact (hlt j).trans N.hi
    · exact (htle j).trans_lt N.hi
  obtain ⟨f, H, fo, fr, g, j_lt, W⟩ := motion_response_above hreg
    (U.limit.rigid hreg U.lt U.base.bound) w (R.lower N.1.le hr) N U.limit.1 F hFu
  have hO : (o) ∈ F := by simp [F]
  have hD : d ∈ F := by simp [F]
  have hR : r ∈ F := by simp [F]
  have hS : ∀ j, s j ∈ F := fun j => by simp [F]
  have hT : ∀ j, t_cov j ∈ F := fun j => by simp [F]
  -- Extract the Case-2 `FiniteEndBand` + `MotionBound hreg k` at `f d`
  have hfd_dich := dich (f d) g.le j_lt (JointPinsCoreHardWalls.reach_trans W R)
  obtain ⟨q₀, a₀, p₀, b₀, r₀, w₀, _, _, D₀, _, _, _, _, _, _, _⟩ :=
    finite_end_dichotomy_pin_response hreg U (dich.toFiniteEnd hreg) H fo fr
      hO hD (hS 0) (hT 0) hR g j_lt W (hP 0) (hlt 0) (htle 0) (hA 0)
  rcases hfd_dich with ⟨c', u', J, cu, ud, _, _⟩ | ⟨q', a', p', b', r', w', _, _, D', mb', _, _, _, _⟩
  · -- Contradiction: `f d` is already Case 2, cannot also restart (`J.start` blocks `Age`)
    have Z0 := (hA 0).map H hD (hS 0) hR
    rw [fr] at Z0
    have V0 := (hP 0).map H hO hD (hS 0) (hT 0)
    rw [fo] at V0
    have v0' : f (s 0) < d := (H.mono _ (hS 0) _ hR (hlt 0)).trans_eq fr
    have t0' : f (t_cov 0) ≤ d := (htle 0).eq_or_lt.elim
      (fun m => ((congrArg f m).trans fr).le)
      (fun m => ((H.mono _ (hT 0) _ hR m).trans_eq fr).le)
    have h' : f (s 0) < c' := lt_of_not_ge fun h =>
      lt_irrefl _ (J.over V0.2 (t0'.trans_lt (U.lt.trans U.base.bound)) (i := 1)
        (by decide) V0.1 (v0'.trans U.lt).le (h.trans_lt V0.hi))
    exact ((cu.trans ud).not_ge (J.start.blocks Z0 h'.le)).elim
  · refine mb' (fun j => f (s j)) ?_ ?_
    · intro i j hij
      exact H.mono _ (hS i) _ (hS j) (hs hij)
    · intro j
      obtain ⟨_, a_j, _, b_j, _, _, _, _, D_j, _, _, _, _, hge, hle, hmot⟩ :=
        finite_end_dichotomy_pin_response hreg U (dich.toFiniteEnd hreg) H fo fr
          hO hD (hS j) (hT j) hR g j_lt W (hP j) (hlt j) (htle j) (hA j)
      obtain ⟨ha_eq, hb_eq⟩ := finiteEndBand_unique_bounds hreg D_j D'
      exact ⟨ha_eq ▸ hge, hb_eq ▸ hle, hmot⟩

/-! ## Section 4: Arbitrary Finite-Layer Liftability and Bounded-Rank `FiniteEndBand` + Advance -/

/-- Generalization of `ProperBand.second_liftable` to an arbitrary
`FiniteLayer a p'` with `p' ⋖ b ≤ c` and `¬AnyMotion (o) d p'`. -/
theorem ProperBand.finite_liftable {q d a p c t δ p' b : Ω}
    (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ)
    (A_layer : FiniteLayer a p') (N : ¬AnyMotion (o) d p')
    (w : p' ⋖ b) (v : b ≤ c) : LiftableRoof a b := by
  have hab : a < b := A_layer.le.trans_lt w.lt
  have hbt : b ≤ t := v.trans B.high
  refine ⟨hab, ?_, ?_⟩
  · intro n x y e Y i j g
    have l := Y.trans_lt (hbt.trans_lt U.base.bound)
    have D := B.first.lt.trans B.first.bound
    have J := (U.limit.reach hreg D.le).2
    have z := U.limit.rigid hreg D U.base.bound
    have h (s) (u : s < n) := (e.shape.right _ _ u le_rfl).trans_eq Y
    have V (s) (u : s < n) (r : d ≤ y s) : x s = y s := by
      have F := (h _ u).le.trans hbt
      have G := U.limit.floor e l u r F
      have W := w.le_of_lt (h _ u)
      have H := row_system hreg e u ((botElem_le hreg _).trans_lt U.limit.1)
        (J.lower G ((e.shape.le _ u.le).trans F))
      have A := (H.dichotomy hreg z).resolve_right (by
        rintro ⟨s', m⟩
        have T : y s = p' := le_antisymm W (s'.le_of_lt (w.lt.trans_eq Y.symm))
        exact N ⟨_, T ▸ m⟩)
      rcases lt_or_ge (x s) a with x' | x'
      · exact (B.first.hold hreg e (hab.le.trans_eq Y.symm) l u G x' A).1
      · have hxs_le : x s ≤ p' := (e.shape.le _ u.le).trans W
        have hxs_c : x s ≤ c := (hxs_le.trans w.le).trans v
        exact (B.finite_touch hreg U e l u x' hxs_c (A_layer.lower x' hxs_le) A).1
    intro s m
    rcases m.eq_or_lt with hsn | m
    · subst hsn
      refine (e.shape.le _ le_rfl).eq_or_lt.resolve_right ?_
      intro Uxn
      have A := V _ j (B.first.lt.le.trans g)
      have hxn_le : x s ≤ p' := w.le_of_lt (Uxn.trans_eq Y)
      have hyi_lt_xn : y i < x s := A.symm.trans_lt (e.shape.left _ _ j le_rfl)
      obtain ⟨m_sub, hm_sub⟩ := finiteLayer_sub A_layer g hyi_lt_xn.le hxn_le
      exact finite_end_unmarked e Uxn hm_sub (anchor_mark e j A rfl)
    · rcases lt_or_ge (y s) d with y' | y'
      · have J' : s < i := by
          by_contra! R
          rcases R.eq_or_lt with rfl | R
          exacts [y'.not_ge (B.first.lt.le.trans g),
            y'.not_ge ((B.first.lt.le.trans g).trans (e.shape.right _ _ R m.le).le)]
        exact U.limit.prior e l j (B.first.lt.le.trans g) ((h _ j).le.trans hbt) J' y'
      · exact V _ m y'
  · intro z g h R
    have E := R.param g
    exact w.lt.not_ge ((finiteLayer_prefixLevel A_layer).blocks E (w.le_of_lt h))

/-- Generalization of `ProperBand.second_terminal` to an arbitrary
`FiniteLayer a p'` with `p' ⋖ b ≤ r ≤ c` and `¬AnyMotion (o) d p'`. -/
theorem ProperBand.finite_terminal {q d a p c t δ p' b r : Ω}
    (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ)
    (A_layer : FiniteLayer a p') (N : ¬AnyMotion (o) d p')
    (w : p' ⋖ b) (g : b ≤ r) (k : r ≤ c) : TerminalLift b r :=
  (ProperBand.finite_liftable hreg B U A_layer N w (g.trans k)).terminal
    (Reach.lower B.top.1 (A_layer.le.trans (w.le.trans g)) k) g

/-- Under `BoundedMotionDichotomy hreg k`, every `ProperBand` at a
`QuietObstruction` terminates in an alternating `FiniteEndBand` of length
`m ≤ k` (`IterSucc (2 * m) a b`, `MotionBound hreg (k + 1) d a b`). -/
theorem ProperBand.bounded_finite_end {k : ℕ} {q d a p c t δ : Ω}
    (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ)
    (K : BoundedMotionDichotomy hreg k q d t δ)
    (M : Motion (o) p d a) :
    ∃ m ≤ k, ∃ b r,
      AltMotionLayer hreg d m a b ∧
      FiniteEndBand hreg q d a p c t δ b r ∧
      MotionBound hreg (k + 1) d a b := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  -- Build a maximal alternating chain of length `m ≤ k` by induction on remaining budget `rem`
  suffices hstep : ∀ (m : ℕ), m ≤ k →
      ∀ (b r : Ω) (s : Fin (m + 1) → Ω),
        AltMotionLayer hreg d m a b →
        b ⋖ r →
        Motion (o) r d b →
        StrictMono s →
        s (Fin.last m) = b →
        (∀ j, a ≤ s j ∧ s j ≤ b ∧ AnyMotion (o) d (s j)) →
        ∃ m' ≤ k, ∃ b' r',
          AltMotionLayer hreg d m' a b' ∧
          FiniteEndBand hreg q d a p c t δ b' r' ∧
          MotionBound hreg (k + 1) d a b' by
    exact hstep 0 (Nat.zero_le k) a p (fun _ => a)
      (AltMotionLayer.zero a) B.step M (fun i j hij => by omega)
      rfl (fun _ => ⟨le_rfl, le_rfl, ⟨p, M⟩⟩)
  intro m hm
  -- Reverse induction on `k - m`
  obtain ⟨rem, hrem⟩ : ∃ rem, m + rem = k := ⟨k - m, Nat.add_sub_of_le hm⟩
  induction rem generalizing m with
  | zero =>
    have hmk : m = k := by omega
    subst hmk
    intro b r s hAlt hbr hMb hs hlast hmem
    have hrc : r < c := B.finite_below hreg U ((hAlt.finiteLayer hreg).next hbr)
    refine ⟨m, le_rfl, b, r, hAlt, ⟨B, U, M, hAlt.finiteLayer hreg, hbr, hrc, hMb, ?_⟩,
      hAlt.motionBound hreg⟩
    intro z ⟨uz, Mz⟩ hzc
    refine le_of_not_gt fun hbz => ?_
    have hnr : ¬AnyMotion (o) d r := by
      rintro ⟨_, H⟩
      exact hMb.1.ne (U.quiet_at hreg H (hrc.le.trans B.high) _ _ _ hMb.2 rfl
        1 (by decide) U.limit.1.le)
    have hrz : r < z := (le_of_not_gt (hbr.2 hbz)).lt_of_ne fun heq => hnr (heq ▸ ⟨uz, Mz⟩)
    have hAge : ∀ j, Age d (s j) z := fun j => by
      have hsj_lt : s j < z := (hmem j).2.1.trans_lt hbz
      exact JointPinsLaneThresholds.E1_of_reach B.first.lt (hmem j).1 hsj_lt.le
        (Reach.lower B.top.1 (hAlt.le hreg |>.trans hbz.le) hzc)
    exact bounded_motion_separation hreg U K Mz (hzc.trans B.high) s hs
      (fun j => (hmem j).2.1.trans_lt hbz) (fun j => (hmem j).2.2) hAge
  | succ rem ih =>
    intro b r s hAlt hbr hMb hs hlast hmem
    have hrc : r < c := B.finite_below hreg U ((hAlt.finiteLayer hreg).next hbr)
    by_cases hex : ∃ z, b < z ∧ z ≤ c ∧ AnyMotion (o) d z
    · obtain ⟨z, hbz, hzc, ⟨uz, Mz⟩⟩ := hex
      have hnr : ¬AnyMotion (o) d r := by
        rintro ⟨_, H⟩
        exact hMb.1.ne (U.quiet_at hreg H (hrc.le.trans B.high) _ _ _ hMb.2 rfl
          1 (by decide) U.limit.1.le)
      have hrz : r < z := (le_of_not_gt (hbr.2 hbz)).lt_of_ne fun heq => hnr (heq ▸ ⟨uz, Mz⟩)
      obtain ⟨b₁, hrb₁⟩ := exists_covBy_of_noMaxOrder r
      have hb₁z : b₁ ≤ z := le_of_not_gt (hrb₁.2 hrz)
      have hMb₁_any : AnyMotion (o) d b₁ := by
        rcases hb₁z.eq_or_lt with rfl | hb₁lt
        · exact ⟨uz, Mz⟩
        · exact (ProperBand.finite_terminal hreg B U ((hAlt.finiteLayer hreg).next hbr) hnr hrb₁
            hb₁z hzc).pull_motion hreg hb₁z Mz
            (B.first.lt.trans ((hAlt.le hreg).trans_lt (hbr.lt.trans hrb₁.lt)))
      obtain ⟨u₁, M₁⟩ := hMb₁_any
      obtain ⟨r₁, hb₁r₁⟩ := exists_covBy_of_noMaxOrder b₁
      have hM₁ : Motion (o) r₁ d b₁ := M₁.trim hb₁r₁
      have hAlt₁ : AltMotionLayer hreg d (m + 1) a b₁ :=
        AltMotionLayer.step hAlt hbr hnr hrb₁
      let s₁ : Fin (m + 2) → Ω := Fin.snoc s b₁
      have hs₁ : StrictMono s₁ := by
        intro i j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij; exact (lt_irrefl _ hij).elim
          · intro _
            simp only [s₁, Fin.snoc_castSucc, Fin.snoc_last]
            exact (hmem i').2.1.trans_lt (hbr.lt.trans hrb₁.lt)
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij; exact ((Fin.castSucc_lt_last j').asymm hij).elim
          · intro hij
            simp only [s₁, Fin.snoc_castSucc]
            exact hs (Fin.castSucc_lt_castSucc_iff.mp hij)
      have hlast₁ : s₁ (Fin.last (m + 1)) = b₁ := by simp [s₁]
      have hmem₁ : ∀ j, a ≤ s₁ j ∧ s₁ j ≤ b₁ ∧ AnyMotion (o) d (s₁ j) := by
        intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [s₁, Fin.snoc_last]
          exact ⟨hAlt₁.le hreg, le_rfl, ⟨r₁, hM₁⟩⟩
        · simp only [s₁, Fin.snoc_castSucc]
          exact ⟨(hmem j').1, (hmem j').2.1.trans (hbr.le.trans hrb₁.le), (hmem j').2.2⟩
      exact ih (m + 1) (by omega) (by omega) b₁ r₁ s₁ hAlt₁ hb₁r₁ hM₁ hs₁ hlast₁ hmem₁
    · refine ⟨m, hm, b, r, hAlt, ⟨B, U, M, hAlt.finiteLayer hreg, hbr, hrc, hMb, ?_⟩,
        (hAlt.motionBound hreg).mono hreg (Nat.succ_le_succ hm)⟩
      intro z hz hzc
      exact le_of_not_gt fun hbz => hex ⟨z, hbz, hzc, hz⟩

/-- At any `QuietObstruction` with `LeastObstructionBound δ` and
`BoundedMotionDichotomy hreg k`, we get a top-pinned `FiniteEndBand`
(`c = t`) with `AltMotionLayer` length `m ≤ k`, `MotionBound hreg (k + 1)`,
and a full `RestartRegion a r t δ`. -/
theorem bounded_finite_end_at_stuck {k : ℕ} {q d t δ : Ω}
    (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ)
    (K : BoundedMotionDichotomy hreg k q d t δ) :
    ∃ m ≤ k, ∃ a p b r,
      AltMotionLayer hreg d m a b ∧
      FiniteEndBand hreg q d a p t t δ b r ∧
      MotionBound hreg (k + 1) d a b ∧
      RestartRegion a r t δ := by
  obtain ⟨a, p, c, B, M⟩ := U.proper_band hreg
  obtain ⟨m, hmk, b, r, hAlt, D, hmb⟩ := ProperBand.bounded_finite_end hreg B U K M
  obtain rfl := D.eq_top hreg (finite_end_bound hreg U J).1
  exact ⟨m, hmk, a, p, b, r, hAlt, D, hmb, D.restart hreg J⟩

/-- **Finite-Rank Transfinite Advancement Theorem**:
any stuck `RegionLimit q₀ M t₀ δ₀` below a moving witness `M < x i` with
`LeastObstructionBound δ₀` and `BoundedMotionDichotomy hreg k q₀ M t₀ δ₀`
advances strictly past `M` via a Rank-`(k + 1)` `FiniteEndBand` to a genuine
`Region w t₀ δ₀` with `M < a ≤ r < w < x i`. -/
theorem bounded_finite_end_advance {k : ℕ} {q₀ M t₀ δ₀ : Ω} {n i : ℕ} {x y : ℕ → Ω}
    (J : LeastObstructionBound δ₀)
    (K : MinimalMixed t₀ δ₀) (T₀ : Region q₀ t₀ δ₀)
    (e : E n x y) (h : t₀ < x n) (v : y n < δ₀) (j : i < n)
    (g : q₀ < x i) (l : x i < y i) (u : y i ≤ t₀)
    (L : RegionLimit q₀ M t₀ δ₀) (M_stuck : ∀ r, ¬RestartRegion M r t₀ δ₀)
    (M_lt : M < x i)
    (dich : BoundedMotionDichotomy hreg k q₀ M t₀ δ₀) :
    ∃ m ≤ k, ∃ a p b r w,
      AltMotionLayer hreg M m a b ∧
      FiniteEndBand hreg q₀ M a p t₀ t₀ δ₀ b r ∧
      MotionBound hreg (k + 1) M a b ∧
      RestartRegion a r t₀ δ₀ ∧
      RestartChild a r w t₀ t₀ δ₀ ∧
      Region w t₀ δ₀ ∧
      M < a ∧ r < w ∧ w < x i := by
  have U := finite_end_dichotomy_quietObstruction hreg K T₀ e h v j g l u L M_stuck M_lt
    (dich.toFiniteEnd hreg)
  obtain ⟨m, hmk, a, p, b, r, hAlt, D, hmb, R⟩ := bounded_finite_end_at_stuck hreg U J dich
  obtain ⟨w, N, Rw, hw⟩ := D.advance hreg J e h v j M_lt l u
  exact ⟨m, hmk, a, p, b, r, w, hAlt, D, hmb, R, N, Rw, D.first.1, N.past, hw⟩

/-- **Rank-2 Advancement at `M_ω`**: any stuck `RegionLimit q₀ M t₀ δ₀` below
`x i` whose below-`M` Case-2 points are Rank-1 `FiniteEndBand`s (`b' = a' ∨ p' ⋖ b'`)
advances strictly past `M` with `m ≤ 2` (`b ∈ {a, a + 2, a + 4}`,
`MotionBound hreg 3`) to `Region w t₀ δ₀` (`w < x i`). -/
theorem rank_two_advance_at_omega_limit {q₀ M t₀ δ₀ : Ω} {n i : ℕ} {x y : ℕ → Ω}
    (J : LeastObstructionBound δ₀)
    (K : MinimalMixed t₀ δ₀) (T₀ : Region q₀ t₀ δ₀)
    (e : E n x y) (h : t₀ < x n) (v : y n < δ₀) (j : i < n)
    (g : q₀ < x i) (l : x i < y i) (u : y i ≤ t₀)
    (L : RegionLimit q₀ M t₀ δ₀) (M_stuck : ∀ r, ¬RestartRegion M r t₀ δ₀)
    (M_lt : M < x i)
    (dich1 : ∀ z, q₀ ≤ z → z < M → Reach z t₀ →
      (∃ r w, RestartRegion z r t₀ δ₀ ∧ r < w ∧ w < M ∧
        LevelNet z w δ₀ ∧ Region w t₀ δ₀) ∨
      (∃ q' a p b r w, q₀ ≤ q' ∧ q' < z ∧
        FiniteEndBand hreg q' z a p t₀ t₀ δ₀ b r ∧ (b = a ∨ p ⋖ b) ∧
        RestartRegion a r t₀ δ₀ ∧ RestartChild a r w t₀ t₀ δ₀ ∧
        Region w t₀ δ₀ ∧ w < M)) :
    ∃ m ≤ 2, ∃ a p b r w,
      AltMotionLayer hreg M m a b ∧
      FiniteEndBand hreg q₀ M a p t₀ t₀ δ₀ b r ∧
      MotionBound hreg 3 M a b ∧
      RestartRegion a r t₀ δ₀ ∧
      RestartChild a r w t₀ t₀ δ₀ ∧
      Region w t₀ δ₀ ∧
      M < a ∧ r < w ∧ w < x i := by
  have dich2 : BoundedMotionDichotomy hreg 2 q₀ M t₀ δ₀ := by
    intro z hqz hzM hRz
    rcases dich1 z hqz hzM hRz with
      h1 | ⟨q', a, p, b, r, w, h1, h2, D, hba, R, N, Rw, wM⟩
    · exact Or.inl h1
    · exact Or.inr ⟨q', a, p, b, r, w, h1, h2, D,
        motionBound_two_of_second hreg D.stuck D.band D.first hba, R, N, Rw, wM⟩
  exact bounded_finite_end_advance hreg J K T₀ e h v j g l u L M_stuck M_lt dich2

/-- **Exact Transfinite Obstruction Isolation**: if a stuck `RegionLimit q₀ M t₀ δ₀`
below `x i` fails to admit a `FiniteEndBand` advance strictly below `x i`, then
`BoundedMotionDichotomy hreg k q₀ M t₀ δ₀` fails for **every** finite `k : ℕ`. -/
theorem unbounded_rank_of_no_finite_end_advance {q₀ M t₀ δ₀ : Ω} {n i : ℕ} {x y : ℕ → Ω}
    (J : LeastObstructionBound δ₀)
    (K : MinimalMixed t₀ δ₀) (T₀ : Region q₀ t₀ δ₀)
    (e : E n x y) (h : t₀ < x n) (v : y n < δ₀) (j : i < n)
    (g : q₀ < x i) (l : x i < y i) (u : y i ≤ t₀)
    (L : RegionLimit q₀ M t₀ δ₀) (M_stuck : ∀ r, ¬RestartRegion M r t₀ δ₀)
    (M_lt : M < x i)
    (hno : ¬∃ a p b r w,
      FiniteEndBand hreg q₀ M a p t₀ t₀ δ₀ b r ∧
      RestartRegion a r t₀ δ₀ ∧ RestartChild a r w t₀ t₀ δ₀ ∧
      Region w t₀ δ₀ ∧ w < x i) :
    ∀ k : ℕ, ¬BoundedMotionDichotomy hreg k q₀ M t₀ δ₀ := by
  intro k dich
  obtain ⟨_, _, a, p, b, r, w, _, D, _, R, N, Rw, _, _, hw⟩ :=
    bounded_finite_end_advance hreg J K T₀ e h v j g l u L M_stuck M_lt dich
  exact hno ⟨a, p, b, r, w, D, R, N, Rw, hw⟩

end LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance

#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance.AltMotionLayer.iterSucc
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance.AltMotionLayer.motionBound
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance.belowStuckLimitDichotomy_to_boundedMotion_one
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance.finite_end_dichotomy_quietObstruction
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance.finite_end_dichotomy_pin_response
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance.bounded_motion_separation
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance.ProperBand.finite_liftable
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance.ProperBand.finite_terminal
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance.ProperBand.bounded_finite_end
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance.bounded_finite_end_at_stuck
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance.bounded_finite_end_advance
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance.rank_two_advance_at_omega_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance.unbounded_rank_of_no_finite_end_advance
