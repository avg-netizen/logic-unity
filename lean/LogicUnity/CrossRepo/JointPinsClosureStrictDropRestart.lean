import LogicUnity.CrossRepo.JointPinsClosureBandLater
import LogicUnity.CrossRepo.JointPinsClosureLaterRegion

/-!
# Strict-drop (`c < t`) least-roof restart, nested obstruction descent, and elimination at the least obstruction bound

For the `E`-side of `JOINTPINS` (Active #2), we analyze the strict-drop (`c < t`)
alternative of A-R1986 (`JointPinsClosureBandLater.local_restart_in_gap`):

1. Whenever `U : RestartObstruction q d t δ` and `B : ProperBand (o) d a p c t δ`
   satisfy `c < t` with `c ⋖ r`, there is no `Motion (o) h d r` at `r` for any `h`,
   and there is a **least** roof `h₀ < δ` admitting a later motion
   `Motion (o) h₀ d z₀` with `r < z₀ ≤ t`, which also satisfies `QuietRoof q z₀`.
2. `ProperBand.restricted` upgrades the one-step `ProperBand.local_restart`
   to a full `RestartRegion a p c h₀` up to `h₀`.
3. `RestartRegion.local_child` and `MinimalMixed.obstruction` then produce a
   `RestartChild a p b c' c h₀`, a `Mixed b c' h₀` with `c' ≤ c < t`, and a
   nested `RestartObstruction b' d' c'' h₀` with **both** target and ambient
   bound strictly lowered (`c'' ≤ c' ≤ c < t` and `h₀ < δ`).
4. By well-foundedness of `<` on `Ω`, passing to the **least** ambient bound
   `δ₀ ≤ S` admitting a `RestartObstruction` **eliminates** the `c < t` branch
   completely: every `ProperBand` at `δ₀` must satisfy `c = t`, and any gap
   `S < C` unconditionally forces a pure `c = t` cofinal tower of obstructions
   and restart regions strictly below a stuck `RegionLimit` `M < x i` at `δ₀`.
-/

namespace LogicUnity.CrossRepo.JointPinsClosureStrictDropRestart

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
  JointPinsClosure
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t δ δ₀ : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-- Under `c < t` with `c ⋖ r`, no roof `h` (even unbounded) can witness `Motion (o) h d r`. -/
theorem properBand_no_motion_at_succ (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (w : c ⋖ r) (l : c < t) (h : Ω) :
    ¬Motion (o) h d r := by
  intro H
  obtain ⟨x, y, g, _, M⟩ := B.motion hreg U w
  have r_le_t : r ≤ t := le_of_not_gt (w.2 l)
  exact M.1.ne (U.quiet_at hreg H r_le_t _ _ _ M.2 rfl 1 (by decide)
    ((U.limit.1.trans B.first.lt).trans (B.step.lt.trans g)).le)

/-- Sharpening of `ProperBand.later`: under `c < t`, there exists a least roof `h₀ < δ`
admitting a later motion `Motion (o) h₀ d z₀` with `r < z₀ ≤ t` and `QuietRoof q z₀`,
and no roof `h < h₀` admits `Motion (o) h d z` anywhere in `(c, t]`. -/
theorem properBand_least_later_roof (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (w : c ⋖ r) (l : c < t) :
    ∃ h₀ z₀, h₀ < δ ∧ r < z₀ ∧ z₀ ≤ t ∧ Motion (o) h₀ d z₀ ∧ QuietRoof q z₀ ∧
      ∀ z h, c < z → z ≤ t → h < h₀ → ¬Motion (o) h d z := by
  classical
  let A : Set Ω := {h | h < δ ∧ ∃ z, r < z ∧ z ≤ t ∧ Motion (o) h d z}
  have hA : A.Nonempty := by
    by_contra hEmpty
    have noLater : ∀ z h, c < z → z ≤ t → h < δ → ¬Motion (o) h d z := by
      intro z h cz zt hδ H
      rcases (le_of_not_gt (w.2 cz)).eq_or_lt with rfl | rz
      · exact properBand_no_motion_at_succ hreg B U w l h H
      · exact hEmpty ⟨h, hδ, z, rz, zt, H⟩
    obtain ⟨x, y, g, k, M⟩ := B.motion hreg U w
    have r_lt_δ : r < δ := U.room B.high w
    have R : RestartRegion a p c δ :=
      B.restricted hreg U w (B.high.trans_lt U.base.bound) le_rfl (fun _ _ => Or.inr l) noLater
    have D : ¬FixedBetween a c δ := fun J =>
      M.1.ne (J _ _ _ M.2 w.lt r_lt_δ 1 (by decide) (B.step.lt.trans g) (M.1.trans k).le)
    obtain ⟨_, _, N, J⟩ := R.local_child hreg D
    exact U.minimal _ (N.sub.trans_lt l) _ J
  obtain ⟨h₀, ⟨h₀_lt, z₀, rz₀, z₀t, M₀⟩, hmin⟩ := (@wellFounded_lt Ω _ _).has_min A hA
  refine ⟨h₀, z₀, h₀_lt, rz₀, z₀t, M₀, U.quiet_at hreg M₀ z₀t, ?_⟩
  intro z h cz zt hh₀ H
  rcases (le_of_not_gt (w.2 cz)).eq_or_lt with rfl | rz
  · exact properBand_no_motion_at_succ hreg B U w l h H
  · exact hmin h ⟨hh₀.trans h₀_lt, z, rz, zt, H⟩ hh₀

/-- Full restart region up to the least later-motion roof `h₀` (strictly extending
`ProperBand.local_restart` past `r ⋖ v ≤ z₀ < h₀`). -/
theorem properBand_restart_to_least_roof (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (w : c ⋖ r) (l : c < t)
    {h₀ z₀ : Ω} (h₀_lt : h₀ < δ) (rz₀ : r < z₀) (M₀ : Motion (o) h₀ d z₀)
    (noEarlier : ∀ z h, c < z → z ≤ t → h < h₀ → ¬Motion (o) h d z) :
    RestartRegion a p c h₀ :=
  B.restricted hreg U w (w.lt.trans (rz₀.trans M₀.hi)) h₀_lt.le (fun _ _ => Or.inr l) noEarlier

/-- Complete strict-drop descent: any `c < t` `ProperBand` at ambient bound `δ` produces
a least later-motion roof `h₀ < δ`, a full `RestartRegion a p c h₀`, a `RestartChild` and
`Mixed` below `c` at bound `h₀`, and a nested `RestartObstruction` strictly below both `t`
and `δ`. -/
theorem properBand_strict_drop_descent (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (w : c ⋖ r) (l : c < t) :
    ∃ h₀ z₀ b c' b' d' c'',
      h₀ < δ ∧ r < z₀ ∧ z₀ ≤ t ∧ Motion (o) h₀ d z₀ ∧ QuietRoof q z₀ ∧
      RestartRegion a p c h₀ ∧ RestartChild a p b c' c h₀ ∧ Mixed b c' h₀ ∧
      c'' ≤ c' ∧ c' ≤ c ∧ Mixed b' c'' h₀ ∧ MinimalMixed c'' h₀ ∧
      RestartObstruction b' d' c'' h₀ := by
  classical
  obtain ⟨h₀, z₀, h₀_lt, rz₀, z₀t, M₀, Q₀, noEarlier⟩ :=
    properBand_least_later_roof hreg B U w l
  have R₀ : RestartRegion a p c h₀ :=
    properBand_restart_to_least_roof hreg B U w l h₀_lt rz₀ M₀ noEarlier
  obtain ⟨x, y, g, k, M⟩ := B.motion hreg U w
  have r_lt_h₀ : r < h₀ := rz₀.trans M₀.hi
  have D₀ : ¬FixedBetween a c h₀ := fun J =>
    M.1.ne (J _ _ _ M.2 w.lt r_lt_h₀ 1 (by decide) (B.step.lt.trans g) (M.1.trans k).le)
  obtain ⟨b, c', N, MX⟩ := R₀.local_child hreg D₀
  obtain ⟨c'', ⟨b', MX'⟩, hmin⟩ := (@wellFounded_lt Ω _ _).has_min
    {z | ∃ b', Mixed b' z h₀} ⟨c', b, MX⟩
  have c''_le : c'' ≤ c' := le_of_not_gt (hmin c' ⟨b, MX⟩)
  have K' : MinimalMixed c'' h₀ := fun _ lt' r' m' => hmin _ ⟨r', m'⟩ lt'
  obtain ⟨n', x', y', i', e', h', v', j', g', l', u'⟩ := MX'.witness
  obtain ⟨d', U', _⟩ := K'.obstruction hreg MX'.1 e' h' v' j' g' l' u'
  exact ⟨h₀, z₀, b, c', b', d', c'', h₀_lt, rz₀, z₀t, M₀, Q₀, R₀, N, MX,
    c''_le, N.sub, MX', K', U'⟩

/-- In a stage-one gap `S < C`, there is a least ambient bound `δ₀ ≤ S` admitting a
`RestartObstruction`. -/
theorem least_obstruction_bound_in_gap (gap : S < C) :
    ∃ δ₀ q₀ d₀ t₀, δ₀ ≤ S ∧ RestartObstruction q₀ d₀ t₀ δ₀ ∧
      ∀ δ < δ₀, ∀ q d t, ¬RestartObstruction q d t δ := by
  classical
  let D : Set Ω := {δ | ∃ q d t, RestartObstruction q d t δ}
  have hS : S ∈ D := obstruction_in_gap hreg gap
  obtain ⟨δ₀, ⟨q₀, d₀, t₀, U₀⟩, hmin⟩ := (@wellFounded_lt Ω _ _).has_min D ⟨S, hS⟩
  exact ⟨δ₀, q₀, d₀, t₀, le_of_not_gt (hmin S hS), U₀,
    fun δ hδ q d t U => hmin δ ⟨q, d, t, U⟩ hδ⟩

/-- At the least obstruction bound `δ₀`, the strict-drop (`c < t`) alternative is impossible:
every `ProperBand` at `δ₀` must keep the full maximum `c = t`. -/
theorem least_obstruction_bound_same_max
    (minδ : ∀ δ < δ₀, ∀ q d t, ¬RestartObstruction q d t δ)
    (U : RestartObstruction q d t δ₀) (B : ProperBand (o) d a p c t δ₀) :
    c = t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine B.high.eq_or_lt.resolve_right ?_
  intro l
  obtain ⟨r, w⟩ := exists_covBy_of_noMaxOrder c
  obtain ⟨h₀, _, _, _, b', d', c'', h₀_lt, _, _, _, _, _, _, _, _, _, _, _, U'⟩ :=
    properBand_strict_drop_descent hreg B U w l
  exact minδ h₀ h₀_lt b' d' c'' U'

/-- Consequently, every `RestartObstruction` at the least obstruction bound `δ₀`
unconditionally advances to a full `c = t` `ProperBand`, `RestartRegion`, and next `Mixed`. -/
theorem least_obstruction_bound_next_region
    (minδ : ∀ δ < δ₀, ∀ q d t, ¬RestartObstruction q d t δ)
    (U : RestartObstruction q d t δ₀) :
    ∃ a p b, ProperBand (o) d a p t t δ₀ ∧ RestartRegion a p t δ₀ ∧
      p < b ∧ Mixed b t δ₀ ∧ LevelNet a b δ₀ := by
  obtain ⟨a, L⟩ := U.proper_end hreg
  obtain ⟨p, c, B⟩ := L.band hreg U
  obtain rfl := least_obstruction_bound_same_max hreg minδ U B
  obtain ⟨b, pb, MX, net⟩ := B.next_region hreg U
  exact ⟨a, p, b, B, B.global_restart hreg U, pb, MX, net⟩

/-- Any `ProperBand` with `c = t` at any `δ` stays strictly below any moving witness `x i`
of `U.moving`. -/
theorem properBand_lt_witness {i : ℕ}
    (U : RestartObstruction q d t δ) (B : ProperBand (o) d a p t t δ)
    (e : E n x y) (h : t < x n) (v : y n < δ) (j : i < n)
    (g : d < x i) (l : x i < y i) (u : y i ≤ t) :
    a < x i := by
  have s : t < y n := h.trans_le (e.shape.le _ le_rfl)
  have M := B.mark hreg U e (B.low.trans_lt s) v j (g.trans l).le u
  have X : a ≤ x i := le_of_not_gt fun w => l.ne
    (B.first.hold hreg e ((B.step.le.trans B.low).trans s.le) v j g.le w M).1
  exact B.over hreg U e v j (X.trans_lt l) u

/-- At the least obstruction bound `δ₀`, every `RestartObstruction` advances to a full
same-maximum block strictly below the exact same moving witness `(n, x, y, i)`. -/
theorem least_obstruction_bound_advance_witness {i : ℕ}
    (minδ : ∀ δ < δ₀, ∀ q d t, ¬RestartObstruction q d t δ)
    (U : RestartObstruction q d t δ₀)
    (e : E n x y) (h : t < x n) (v : y n < δ₀) (j : i < n)
    (g : d < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ a p b d', ProperBand (o) d a p t t δ₀ ∧ RestartRegion a p t δ₀ ∧
      RestartChild a p b t t δ₀ ∧ Region b t δ₀ ∧
      RestartObstruction b d' t δ₀ ∧ Motion (o) p d a ∧
      d < a ∧ p < b ∧ b < d' ∧ d' < x i := by
  obtain ⟨a, L⟩ := U.proper_end hreg
  obtain ⟨p, c, B⟩ := L.band hreg U
  have hct : c = t := least_obstruction_bound_same_max hreg minδ U B
  subst c
  have a_lt : a < x i := properBand_lt_witness hreg U B e h v j g l u
  have R : RestartRegion a p t δ₀ := B.global_restart hreg U
  obtain ⟨b, N, Rb, b_lt⟩ := U.minimal.local_restart hreg R e h v j a_lt l u
  obtain ⟨d', U', d'_lt⟩ := U.minimal.obstruction hreg Rb e h v j b_lt l u
  exact ⟨a, p, b, d', B, R, N, Rb, U', L.motion hreg U B.step,
    L.lt, N.past, U'.limit.1, d'_lt⟩

include hreg in
/-- Polymorphic-`δ` version of `MinimalMixed.limit`: the supremum `M` of all `Region b t δ`
with `q ≤ b < x i` is a stuck `RegionLimit q M t δ` strictly below `x i`. -/
theorem regionLimit_of_minimalMixed {i : ℕ}
    (K : MinimalMixed t δ) (T : Region q t δ)
    (e : E n x y) (h : t < x n) (v : y n < δ) (j : i < n)
    (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ M, RegionLimit q M t δ ∧ M < x i ∧
      (∀ b, q ≤ b → Region b t δ → b < x i → b < M) ∧
      (∀ r, ¬RestartRegion M r t δ) := by
  classical
  let A : Set Ω := {m | ∀ b, q ≤ b → Region b t δ → b < x i → b < m}
  have top : x i ∈ A := fun _ _ _ lt' => lt'
  obtain ⟨M, hM, hmin⟩ := (@wellFounded_lt Ω _ _).has_min A ⟨x i, top⟩
  have M_le : M ≤ x i := le_of_not_gt (hmin (x i) top)
  have L : RegionLimit q M t δ := by
    refine ⟨hM q le_rfl T g, ?_⟩
    intro z zM
    have hnot : ¬ ∀ b, q ≤ b → Region b t δ → b < x i → b < z := fun H => hmin z H zM
    push Not at hnot
    obtain ⟨b, qb, Rb, bxi, zb⟩ := hnot
    obtain ⟨b', N, Rb', b'xi⟩ := K.local_restart hreg Rb.restart e h v j bxi l u
    have qb' : q ≤ b' := qb.trans N.low.le
    exact ⟨b', zb.trans_lt N.low, hM b' qb' Rb' b'xi, qb', Rb'⟩
  obtain ⟨s, _⟩ := K.local_lower hreg T e h v j g l u
  have Z := L.no_finite hreg (M_le.trans_lt (l.trans_le u)) T.bound e j M_le l s
    (h.trans_le (e.shape.le _ le_rfl))
  have M_lt : M < x i := M_le.lt_of_ne (fun eq => Z (NearLayer.of_le eq.ge))
  refine ⟨M, L, M_lt, hM, ?_⟩
  intro r R
  obtain ⟨b', N, Rb', b'xi⟩ := K.local_restart hreg R e h v j M_lt l u
  exact (hM b' (L.1.le.trans N.low.le) Rb' b'xi).not_ge N.low.le

/-- Unconditional pure `c = t` cofinal tower from `S < C`: at the least obstruction bound
`δ₀ ≤ S`, the strict-drop (`c < t`) alternative is completely absent, every obstruction
below the stuck `RegionLimit` `M < x i` is strictly trapped below `M`, and every
`Region b t₀ δ₀` in `[q₀, M)` advances to a full `c = t₀` block strictly below `M`. -/
theorem unconditional_same_max_tower_in_gap (gap : S < C) :
    ∃ δ₀ q₀ t₀ M n x y i,
      δ₀ ≤ S ∧
      (∀ δ < δ₀, ∀ q d t, ¬RestartObstruction q d t δ) ∧
      MinimalMixed t₀ δ₀ ∧
      Region q₀ t₀ δ₀ ∧
      E n x y ∧ t₀ < x n ∧ y n < δ₀ ∧ i < n ∧ q₀ < x i ∧ x i < y i ∧ y i ≤ t₀ ∧
      RegionLimit q₀ M t₀ δ₀ ∧
      M < x i ∧
      (∀ r, ¬RestartRegion M r t₀ δ₀) ∧
      (∀ b d', b < M → RestartObstruction b d' t₀ δ₀ → d' < M) ∧
      (∀ b, q₀ ≤ b → b < M → Region b t₀ δ₀ →
        ∃ d' a p b',
          b < d' ∧ d' < a ∧ a ⋖ p ∧ p < b' ∧ b' < M ∧
          RestartObstruction b d' t₀ δ₀ ∧
          ProperBand (o) d' a p t₀ t₀ δ₀ ∧
          RestartRegion a p t₀ δ₀ ∧
          RestartChild a p b' t₀ t₀ δ₀ ∧
          Region b' t₀ δ₀ ∧
          Motion (o) p d' a) := by
  obtain ⟨δ₀, q₀, d₀, t₀, hδ₀, U₀, minδ⟩ := least_obstruction_bound_in_gap hreg gap
  have MX₀ : Mixed q₀ t₀ δ₀ := ⟨U₀.base, fun D =>
    U₀.moving (fun n x y e h v i j g l => D n x y e h v i j (U₀.limit.1.trans g) l)⟩
  obtain ⟨n, x, y, i, e, h, v, j, g, l, u⟩ := MX₀.witness
  obtain ⟨M, L, M_lt, hM, M_stuck⟩ :=
    regionLimit_of_minimalMixed hreg U₀.minimal U₀.base e h v j g l u
  have M_reach : Reach M t₀ := (L.reach hreg (M_lt.trans (l.trans_le u)).le).2
  have trap : ∀ b d', b < M → RestartObstruction b d' t₀ δ₀ → d' < M := by
    intro b d' bM U'
    have d'_le : d' ≤ M := by
      by_contra hgt
      have Md' : M < d' := lt_of_not_ge hgt
      obtain ⟨r, _, R, _, _, _, _⟩ := U'.next M bM.le Md' M_reach
      exact M_stuck r R
    refine d'_le.lt_of_ne ?_
    intro hd'
    subst d'
    obtain ⟨a, p, b'', d'', B, _, _, Rb'', _, _, da, pb, b''d'', d''_lt⟩ :=
      least_obstruction_bound_advance_witness hreg minδ U' e h v j M_lt l u
    have Mb'' : M < b'' := da.trans (B.step.lt.trans pb)
    exact (hM b'' (L.1.le.trans Mb''.le) Rb'' (b''d''.trans d''_lt)).not_ge Mb''.le
  refine ⟨δ₀, q₀, t₀, M, n, x, y, i, hδ₀, minδ, U₀.minimal, U₀.base,
    e, h, v, j, g, l, u, L, M_lt, M_stuck, trap, ?_⟩
  intro b qb bM Rb
  obtain ⟨d', U', d'_lt⟩ := U₀.minimal.obstruction hreg Rb e h v j (bM.trans M_lt) l u
  obtain ⟨a, p, b', d'', B, R, N, Rb', _, mot, d'a, pb', b'd'', d''_lt⟩ :=
    least_obstruction_bound_advance_witness hreg minδ U' e h v j d'_lt l u
  have qb' : q₀ ≤ b' := qb.trans (U'.limit.1.trans (d'a.trans (B.step.lt.trans pb'))).le
  have b'_lt : b' < x i := b'd''.trans d''_lt
  exact ⟨d', a, p, b', U'.limit.1, d'a, B.step, pb', hM b' qb' Rb' b'_lt,
    U', B, R, N, Rb', mot⟩

end LogicUnity.CrossRepo.JointPinsClosureStrictDropRestart

#print axioms LogicUnity.CrossRepo.JointPinsClosureStrictDropRestart.properBand_no_motion_at_succ
#print axioms LogicUnity.CrossRepo.JointPinsClosureStrictDropRestart.properBand_least_later_roof
#print axioms LogicUnity.CrossRepo.JointPinsClosureStrictDropRestart.properBand_restart_to_least_roof
#print axioms LogicUnity.CrossRepo.JointPinsClosureStrictDropRestart.properBand_strict_drop_descent
#print axioms LogicUnity.CrossRepo.JointPinsClosureStrictDropRestart.least_obstruction_bound_in_gap
#print axioms LogicUnity.CrossRepo.JointPinsClosureStrictDropRestart.least_obstruction_bound_same_max
#print axioms LogicUnity.CrossRepo.JointPinsClosureStrictDropRestart.least_obstruction_bound_next_region
#print axioms LogicUnity.CrossRepo.JointPinsClosureStrictDropRestart.properBand_lt_witness
#print axioms LogicUnity.CrossRepo.JointPinsClosureStrictDropRestart.least_obstruction_bound_advance_witness
#print axioms LogicUnity.CrossRepo.JointPinsClosureStrictDropRestart.regionLimit_of_minimalMixed
#print axioms LogicUnity.CrossRepo.JointPinsClosureStrictDropRestart.unconditional_same_max_tower_in_gap
