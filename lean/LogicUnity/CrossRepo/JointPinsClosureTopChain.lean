import LogicUnity.CrossRepo.JointPinsClosureShieldedTop

/-!
# Advancement of top passages and the transfinite limit of quiet regions

In `JointPinsClosureShieldedTop.ordinary_failure_in_gap`, a strict stage-one gap `S < C`
reduces to a `ShieldedInterval` reaching the original top `t` together with `TopPassage d a u w t δ`.

This file proves two structural laws building directly on that frontier:
1. Every `ShieldedInterval ... t` / `TopPassage d a u w t δ` advances via its forced `HighPair`
   and `Passage.advance` to a strictly higher `Region u₁ t δ` (`u < w < u₁ < t`) that is
   completely quiet on `[q, u₁)` for all rows with roof in `[u₁, δ)`, and hence (via
   `first_unpassed` and `ProperBand.only_top`) to a strictly higher `ShieldedInterval` and
   `TopPassage` below `t`.
2. In any strict gap `S < C`, the least upper bound `q*` of all quiet regions `QuietRegion q₀ t δ`
   satisfies `q₀ < q* < t`, `QuietBoundary q₀ q* t δ`, `¬Region q* t δ`, and has cofinally many
   nested `(QuietRegion, ShieldedInterval, TopPassage)` obstructions `q < d < a < u < w < q₁ < q*`
   strictly below it. Moreover, either `¬FixedBetween q* t δ` or `FixedBetween q* t δ` holds and
   every moving row witness above `q₀` with roof in `(t, δ)` moves `q*` itself.
-/

namespace LogicUnity.CrossRepo.JointPinsClosureTopChain

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
  JointPinsClosure
open JointPinsClosureStuckLimit (QuietBoundary QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

variable {a b c d p q t δ r u w u₁ l : Ω} {m n i : ℕ} {x y : ℕ → Ω}

/-- A `Region q t δ` above `q₀` whose entire prefix `[q₀, q)` is quiet for every row
with roof in `[q, δ)`. -/
def QuietRegion (q₀ t δ q : Ω) : Prop :=
  q₀ ≤ q ∧ q < t ∧ Region q t δ ∧
    ∀ {n : ℕ} {x y : ℕ → Ω} {i : ℕ}, E n x y → q ≤ y n → y n < δ →
      i < n → q₀ ≤ x i → x i < q → x i = y i

/-- Every `RestartChild u w u₁ t t δ` above a `TopPassage d a u w t δ` extends quietness
across the entire interval `[q, u₁)` for all rows with roof in `[u₁, δ)`. -/
theorem quiet_to_child
    (D : ShieldedInterval hreg q d a p t t δ b r u w t)
    (T : TopPassage d a u w t δ)
    (N : RestartChild u w u₁ t t δ)
    (e : E n x y) (hyn : u₁ ≤ y n) (hbound : y n < δ)
    (hi : i < n) (hqxi : q ≤ x i) (hxiu₁ : x i < u₁) :
    x i = y i := by
  have hd_u₁ : d < u₁ := D.first.1.trans ((D.start hreg).trans N.low)
  rcases lt_or_ge (x i) d with hxd | hdx
  · exact D.stuck.quiet _ _ _ e (hd_u₁.le.trans hyn) hbound i hi hqxi hxd
  rcases lt_or_ge (x i) u with hxu | hux
  · exact T.2.2.1 e (N.past.trans_le hyn) hbound hi hdx hxu
  refine (e.shape.le _ hi.le).eq_or_lt.resolve_right fun hmov => ?_
  have hproper : y i ≤ t :=
    D.stuck.base.proper _ _ _ e hbound _ hi hqxi (hxiu₁.trans N.high).le
  have hgt : u < x i :=
    T.1.over e (N.past.trans_le hyn) hbound hi ((D.start hreg).le.trans hux) hmov hproper
  obtain ⟨b', hg, _, r', _, hV⟩ := N.net _ hxiu₁
  have hM := descend hreg e (JointPinsCoreHardWalls.reach_refl _) hi
    (e.shape.right _ _ hi le_rfl) hmov
  exact hmov.ne (hV _ _ _ hM.2 (r'.trans_le hyn) hbound 1 (by decide) hgt hg)

/-- A `ShieldedInterval` reaching the top `t` advances via its forced `HighPair` to a
strictly higher `Region u₁ t δ` (`u < w < u₁ < t`) that is quiet on `[q, u₁)`. -/
theorem ShieldedInterval.next_region
    (D : ShieldedInterval hreg q d a p t t δ b r u w t)
    (W : t ⋖ l) :
    ∃ x y u₁, u < x ∧ HighPair a t l x y ∧
      RestartChild u w u₁ t t δ ∧ Region u₁ t δ ∧ u₁ < x ∧
      ∀ {n : ℕ} {x' y' : ℕ → Ω} {i : ℕ}, E n x' y' → u₁ ≤ y' n → y' n < δ →
        i < n → q ≤ x' i → x' i < u₁ → x' i = y' i := by
  have T : TopPassage d a u w t δ := D.top_passage hreg rfl
  obtain ⟨x, y, hx, H⟩ := T.2.2.2 l W
  have hl : l < δ := D.stuck.room le_rfl W
  obtain ⟨u₁, N₁, R₁, hu₁⟩ :=
    T.1.advance hreg D.stuck.minimal H.motion.2 W.lt hl (i := 1) (by decide)
      ((D.start hreg).trans hx).le H.motion.1 H.low.le
  exact ⟨x, y, u₁, hx, H, N₁, R₁, hu₁,
    fun e h1 h2 hi h3 h4 => quiet_to_child hreg D T N₁ e h1 h2 hi h3 h4⟩

/-- A `ShieldedInterval` reaching the top `t` advances to a strictly higher `Region u₁ t δ`
and a strictly higher first-unpassed `ShieldedInterval` + `TopPassage` below `t`. -/
theorem ShieldedInterval.next_top_passage
    (D : ShieldedInterval hreg q d a p t t δ b r u w t) :
    ∃ u₁ d₁ a₁ p₁ b₁ r₁ u₁' w₁',
      u < w ∧ w < u₁ ∧ u₁ < d₁ ∧
      RestartChild u w u₁ t t δ ∧ Region u₁ t δ ∧
      PriorPassages (fun _ _ => True) u₁ d₁ t δ ∧ ¬Passable (fun _ _ => True) d₁ t δ ∧
      ShieldedInterval hreg u₁ d₁ a₁ p₁ t t δ b₁ r₁ u₁' w₁' t ∧
      TopPassage d₁ a₁ u₁' w₁' t δ ∧
      ∀ {n : ℕ} {x' y' : ℕ → Ω} {i : ℕ}, E n x' y' → u₁ ≤ y' n → y' n < δ →
        i < n → q ≤ x' i → x' i < u₁ → x' i = y' i := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨l, W⟩ := exists_covBy_of_noMaxOrder t
  obtain ⟨x, y, u₁, _, H, N₁, R₁, hu₁, hQ₁⟩ := ShieldedInterval.next_region hreg D W
  have hl : l < δ := D.stuck.room le_rfl W
  obtain ⟨d₁, U₁, _, K₁, hNp₁⟩ :=
    D.stuck.minimal.first_unpassed hreg R₁ (fun _ _ => True) H.motion.2 W.lt hl
      (i := 1) (by decide) hu₁ H.motion.1 H.low.le
  obtain ⟨a₁, p₁, c₁, B₁, M₁⟩ := U₁.proper_band hreg
  obtain ⟨rfl, b₁, r₁, u₁', w₁', D₁⟩ := B₁.only_top hreg U₁ M₁ D.least K₁ hNp₁
  exact ⟨u₁, d₁, a₁, p₁, b₁, r₁, u₁', w₁', D.step.lt, N₁.past, U₁.limit.1,
    N₁, R₁, K₁, hNp₁, D₁, D₁.top_passage hreg rfl, hQ₁⟩

/-- Any `QuietRegion q₀ t δ q` below a moving coordinate `x i` advances to a strictly larger
`QuietRegion q₀ t δ u₁` with an intervening `ShieldedInterval` and `TopPassage`. -/
theorem QuietRegion.advance {q₀ : Ω}
    (K : MinimalMixed t δ) (J : LeastObstructionBound δ)
    (Q : QuietRegion q₀ t δ q)
    (e : E n x y) (ht : t < x n) (hbound : y n < δ)
    (hi : i < n) (hqx : q < x i) (hmov : x i < y i) (hy : y i ≤ t) :
    ∃ d a p b r u w u₁,
      q < d ∧ d < a ∧ a < u ∧ u < w ∧ w < u₁ ∧
      QuietRegion q₀ t δ u₁ ∧
      PriorPassages (fun _ _ => True) q d t δ ∧ ¬Passable (fun _ _ => True) d t δ ∧
      ShieldedInterval hreg q d a p t t δ b r u w t ∧ TopPassage d a u w t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨d, U, _, Kp, hNp⟩ :=
    K.first_unpassed hreg Q.2.2.1 (fun _ _ => True) e ht hbound hi hqx hmov hy
  obtain ⟨a, p, c, B, M⟩ := U.proper_band hreg
  obtain ⟨hc, b, r, u, w, D⟩ := B.only_top hreg U M J Kp hNp
  subst c
  obtain ⟨l, W⟩ := exists_covBy_of_noMaxOrder t
  obtain ⟨_, _, u₁, _, _, N₁, R₁, _, hQ₁⟩ := ShieldedInterval.next_region hreg D W
  have hqu₁ : q < u₁ := U.limit.1.trans (D.first.1.trans ((D.start hreg).trans N₁.low))
  have hQuiet : QuietRegion q₀ t δ u₁ := by
    refine ⟨Q.1.trans hqu₁.le, N₁.high, R₁, ?_⟩
    intro n' x' y' i' e' hyn' hbd' hi' hq0' hxu₁'
    rcases lt_or_ge (x' i') q with hxq | hqx'
    · exact Q.2.2.2 e' (hqu₁.le.trans hyn') hbd' hi' hq0' hxq
    · exact hQ₁ e' hyn' hbd' hi' hqx' hxu₁'
  exact ⟨d, a, p, b, r, u, w, u₁, U.limit.1, D.first.1, D.start hreg, D.step.lt, N₁.past,
    hQuiet, Kp, hNp, D, D.top_passage hreg rfl⟩

/-- Every `QuietRegion q₀ t δ q` lies strictly below any moving coordinate `x i` of a row
with roof in `(t, δ)`. -/
theorem QuietRegion.lt_mover {q₀ : Ω}
    (Q : QuietRegion q₀ t δ q)
    (e : E n x y) (ht : t < x n) (hbound : y n < δ)
    (hi : i < n) (hq0 : q₀ < x i) (hmov : x i < y i) (hy : y i ≤ t) :
    q < x i := by
  have hyn : t < y n := ht.trans_le (e.shape.le _ le_rfl)
  have hle : q ≤ x i := le_of_not_gt fun hlt =>
    hmov.ne (Q.2.2.2 e (Q.2.1.trans hyn).le hbound hi hq0.le hlt)
  refine hle.lt_of_ne fun heq => ?_
  have hR := Q.2.2.1.restart
  exact (hR.over e hbound hi (heq.trans_lt hmov) hy (hR.upper.trans hyn)).ne heq

/-- In any strict stage-one gap `S < C`, the least upper bound `q*` of all `QuietRegion q₀ t δ`
is a strict `QuietBoundary q₀ q* t δ` (`q₀ < q* < t`, `¬Region q* t δ`) with cofinally many
nested `(QuietRegion, ShieldedInterval, TopPassage)` obstructions below it, and either
`¬FixedBetween q* t δ` or every moving witness above `q₀` moves `q*` itself. -/
theorem cofinal_top_passages_in_gap (gap : S < C) :
    ∃ q₀ qstar t δ, δ ≤ S ∧ q₀ < qstar ∧ qstar < t ∧
      MinimalMixed t δ ∧ LeastObstructionBound δ ∧
      JointPinsClosureStuckLimit.QuietBoundary q₀ qstar t δ ∧ ¬Region qstar t δ ∧
      (∀ z < qstar, ∃ q d a p b r u w q₁,
        z < q ∧ q < d ∧ d < a ∧ a < u ∧ u < w ∧ w < q₁ ∧ q₁ < qstar ∧
        QuietRegion q₀ t δ q ∧ QuietRegion q₀ t δ q₁ ∧
        PriorPassages (fun _ _ => True) q d t δ ∧ ¬Passable (fun _ _ => True) d t δ ∧
        ShieldedInterval hreg q d a p t t δ b r u w t ∧ TopPassage d a u w t δ) ∧
      (¬FixedBetween qstar t δ ∨
        (FixedBetween qstar t δ ∧
          (∀ {n : ℕ} {x y : ℕ → Ω} {i : ℕ}, E n x y → t < x n → y n < δ →
            i < n → q₀ < x i → x i < y i → y i ≤ t → x i = qstar) ∧
          ∃ (n : ℕ) (x y : ℕ → Ω) (i : ℕ), E n x y ∧ t < x n ∧ y n < δ ∧
            i < n ∧ x i = qstar ∧ x i < y i ∧ y i ≤ t)) := by
  obtain ⟨q₀, d₀, t, _, δ, _, _, hδ, J, _, V⟩ := least_end_in_gap hreg gap
  have hX : Mixed q₀ t δ := ⟨V.base, fun hF =>
    V.moving (fun _ _ _ e h v _ j g => hF _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨n₀, x₀, y₀, i₀, e₀, ht₀, hδ₀, hi₀, hq₀, hmov₀, hy₀⟩ := hX.witness
  let SQ : Set Ω := {q | QuietRegion q₀ t δ q}
  have hq0_mem : q₀ ∈ SQ :=
    ⟨le_rfl, V.limit.1.trans V.lt, V.base, fun _ _ _ _ h1 h2 => (h1.not_gt h2).elim⟩
  have h_ub : x₀ i₀ ∈ upperBounds SQ :=
    fun _ hQ => (hQ.lt_mover e₀ ht₀ hδ₀ hi₀ hq₀ hmov₀ hy₀).le
  obtain ⟨qstar, hstar_ub, hstar_min⟩ :=
    (@wellFounded_lt Ω _ _).has_min (upperBounds SQ) ⟨x₀ i₀, h_ub⟩
  have hstar_le_x0 : qstar ≤ x₀ i₀ := le_of_not_gt (hstar_min _ h_ub)
  have hstar_lt_t : qstar < t := hstar_le_x0.trans_lt (hmov₀.trans_le hy₀)
  have hstar_not_mem : qstar ∉ SQ := by
    intro hQstar
    have hlt := hQstar.lt_mover e₀ ht₀ hδ₀ hi₀ hq₀ hmov₀ hy₀
    obtain ⟨_, _, _, _, _, _, _, u₁, h1, h2, h3, h4, h5, hQu₁, _, _, _, _⟩ :=
      hQstar.advance hreg V.minimal J e₀ ht₀ hδ₀ hi₀ hlt hmov₀ hy₀
    exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).not_ge (hstar_ub hQu₁)
  have hq0_lt_star : q₀ < qstar :=
    (hstar_ub hq0_mem).lt_of_ne fun heq => hstar_not_mem (heq ▸ hq0_mem)
  have hcofinal : ∀ z < qstar, ∃ q, z < q ∧ q < qstar ∧ QuietRegion q₀ t δ q := by
    intro z hz
    have hnot : ¬∀ q ∈ SQ, q ≤ z := fun h => hstar_min z (fun q hq => h q hq) hz
    push Not at hnot
    obtain ⟨q, hq, hzq⟩ := hnot
    exact ⟨q, hzq, (hstar_ub hq).lt_of_ne fun heq => hstar_not_mem (heq ▸ hq), hq⟩
  have hlim : RegionLimit q₀ qstar t δ := by
    refine ⟨hq0_lt_star, fun z hz => ?_⟩
    obtain ⟨q, hzq, hqstar, hQ⟩ := hcofinal z hz
    exact ⟨q, hzq, hqstar, hQ.1, hQ.2.2.1⟩
  have hquiet : ∀ n (x y : ℕ → Ω), E n x y → qstar ≤ y n → y n < δ →
      ∀ i < n, q₀ ≤ x i → x i < qstar → x i = y i := by
    intro n x y e hyn hbd i hi hq0xi hxistar
    obtain ⟨q, hxq, hqstar, hQ⟩ := hcofinal (x i) hxistar
    exact hQ.2.2.2 e (hqstar.le.trans hyn) hbd hi hq0xi hxq
  have hQB : JointPinsClosureStuckLimit.QuietBoundary q₀ qstar t δ := ⟨V.base, hlim, hstar_lt_t, hquiet⟩
  have hnot_reg : ¬Region qstar t δ := fun hR =>
    hstar_not_mem ⟨hq0_lt_star.le, hstar_lt_t, hR, fun e h1 h2 hi h3 h4 =>
      hquiet _ _ _ e h1 h2 _ hi h3 h4⟩
  have hchain : ∀ z < qstar, ∃ q d a p b r u w q₁,
      z < q ∧ q < d ∧ d < a ∧ a < u ∧ u < w ∧ w < q₁ ∧ q₁ < qstar ∧
      QuietRegion q₀ t δ q ∧ QuietRegion q₀ t δ q₁ ∧
      PriorPassages (fun _ _ => True) q d t δ ∧ ¬Passable (fun _ _ => True) d t δ ∧
      ShieldedInterval hreg q d a p t t δ b r u w t ∧ TopPassage d a u w t δ := by
    intro z hz
    obtain ⟨q, hzq, hqstar, hQ⟩ := hcofinal z hz
    have hqx0 : q < x₀ i₀ := hqstar.trans_le hstar_le_x0
    obtain ⟨d, a, p, b, r, u, w, q₁, h1, h2, h3, h4, h5, hQq₁, Kp, hNp, D, T⟩ :=
      hQ.advance hreg V.minimal J e₀ ht₀ hδ₀ hi₀ hqx0 hmov₀ hy₀
    have hq1_lt : q₁ < qstar :=
      (hstar_ub hQq₁).lt_of_ne fun heq => hstar_not_mem (heq ▸ hQq₁)
    exact ⟨q, d, a, p, b, r, u, w, q₁, hzq, h1, h2, h3, h4, h5, hq1_lt, hQ, hQq₁, Kp, hNp, D, T⟩
  refine ⟨q₀, qstar, t, δ, hδ, hq0_lt_star, hstar_lt_t, V.minimal, J, hQB, hnot_reg, hchain, ?_⟩
  by_cases hF : FixedBetween qstar t δ
  · right
    have hall : ∀ {n : ℕ} {x y : ℕ → Ω} {i : ℕ}, E n x y → t < x n → y n < δ →
        i < n → q₀ < x i → x i < y i → y i ≤ t → x i = qstar := by
      intro n x y i e ht hbd hi hq0xi hmov hy
      rcases lt_trichotomy (x i) qstar with hlt | heq | hgt
      · exact (hmov.ne (hquiet _ _ _ e
          ((hstar_lt_t.trans ht).le.trans (e.shape.le _ le_rfl)) hbd _ hi hq0xi.le hlt)).elim
      · exact heq
      · exact (hmov.ne (hF _ _ _ e ht hbd _ hi hgt (hmov.le.trans hy))).elim
    exact ⟨hF, hall, n₀, x₀, y₀, i₀, e₀, ht₀, hδ₀, hi₀,
      hall e₀ ht₀ hδ₀ hi₀ hq₀ hmov₀ hy₀, hmov₀, hy₀⟩
  · exact Or.inl hF

end LogicUnity.CrossRepo.JointPinsClosureTopChain

#print axioms LogicUnity.CrossRepo.JointPinsClosureTopChain.quiet_to_child
#print axioms LogicUnity.CrossRepo.JointPinsClosureTopChain.ShieldedInterval.next_region
#print axioms LogicUnity.CrossRepo.JointPinsClosureTopChain.ShieldedInterval.next_top_passage
#print axioms LogicUnity.CrossRepo.JointPinsClosureTopChain.QuietRegion.advance
#print axioms LogicUnity.CrossRepo.JointPinsClosureTopChain.QuietRegion.lt_mover
#print axioms LogicUnity.CrossRepo.JointPinsClosureTopChain.cofinal_top_passages_in_gap
