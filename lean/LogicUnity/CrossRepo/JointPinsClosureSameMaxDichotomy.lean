import LogicUnity.CrossRepo.JointPinsClosureLaterRegion

/-!
# Iterating and excluding the same-maximum alternative at stage one

In `A-R1986` (`JointPinsClosureBandLater.local_restart_in_gap`), a stage-one gap
`S < C` yields a `RestartObstruction q d t S` and a `ProperBand o d a p c t S`
with either `c = t` or `c < t` (the latter accompanied by a later motion to `d`).

Here we show:
1. When `c = t`, the advance from `d` to `a`, to the next `Region b t δ`, and to
   the next `RestartObstruction b d' t δ` preserves any fixed moving witness
   `(n, x, y, i)` of `U.moving` (`d < a < p < b < d' < x i`).
2. For the region supremum `M < x i` given by `MinimalMixed.limit`, no
   `RestartRegion M r t S` exists, every obstruction starting in `[q₀, M)` below
   `x i` satisfies `d' ≤ M`, and hitting `d' = M` forces `c < t`.
3. Consequently, any stage-one gap `S < C` satisfies a sharp dichotomy: either
   there is a strict-drop obstruction (`c < t`) with a later motion, or `M < x i`
   is a stuck `RegionLimit` strictly above a cofinal supply (and an explicit
   `ω`-tower) of `c = t` `RestartObstruction`/`ProperBand`/`RestartRegion` blocks.
-/

namespace LogicUnity.CrossRepo.JointPinsClosureSameMaxDichotomy

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
  JointPinsClosure
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s i : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

variable {δ : Ω}

/-- In the same-maximum case (`c = t`), any fixed moving witness `(n, x, y, i)`
above `d` already has its moved input strictly above `a`. -/
theorem properBand_lt_witness (B : ProperBand (o) d a p t t δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (h : t < x n) (v : y n < δ) (j : i < n)
    (g : d < x i) (l : x i < y i) (u : y i ≤ t) :
    a < x i := by
  have s := h.trans_le (e.shape.le _ le_rfl)
  have M := B.mark hreg U e (B.low.trans_lt s) v j (g.trans l).le u
  have X : a ≤ x i := le_of_not_gt fun w => l.ne
    (B.first.hold hreg e ((B.step.le.trans B.low).trans s.le) v j g.le w M).1
  exact B.over hreg U e v j (X.trans_lt l) u

/-- In the same-maximum case (`c = t`), the global restart produces a later
`Region b t δ` (and `RestartChild a p b t t δ`) strictly below the same moved
input `x i`. -/
theorem properBand_next_child_witness (B : ProperBand (o) d a p t t δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (h : t < x n) (v : y n < δ) (j : i < n)
    (g : d < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ b, RestartChild a p b t t δ ∧ Region b t δ ∧ b < x i := by
  have ax := properBand_lt_witness hreg B U e h v j g l u
  exact U.minimal.local_restart hreg (B.global_restart hreg U) e h v j ax l u

/-- In the same-maximum case (`c = t`), one step produces a strictly later
`RestartObstruction b d' t δ` strictly below the same moved input `x i`. -/
theorem properBand_next_obstruction_witness (B : ProperBand (o) d a p t t δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (h : t < x n) (v : y n < δ) (j : i < n)
    (g : d < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ b d', RestartChild a p b t t δ ∧ Region b t δ ∧
      RestartObstruction b d' t δ ∧ d' < x i := by
  obtain ⟨b, N, R, bx⟩ := properBand_next_child_witness hreg B U e h v j g l u
  obtain ⟨d', U', dx⟩ := U.minimal.obstruction hreg R e h v j bx l u
  exact ⟨b, d', N, R, U', dx⟩

/-- The strict-drop alternative (`c < t`) of `local_restart_in_gap` at target `t`. -/
def StrictDropObstruction (t : Ω) : Prop :=
  ∃ q d a p c r v x' y', RestartObstruction q d t S ∧
    ProperBand (o) d a p c t S ∧ c < t ∧ c ⋖ r ∧ r ⋖ v ∧
    RestartRegion a p c v ∧ p < x' ∧ y' < c ∧
    Motion (o) p d a ∧ Motion a r x' y' ∧
    ∃ z, r < z ∧ z ≤ t ∧ AnyMotion (o) d z

/-- Package a `ProperBand` with `c < t` into `StrictDropObstruction`. -/
theorem strictDrop_of_band_lt (U : RestartObstruction q d t S)
    (B : ProperBand (o) d a p c t S) (lt : c < t) :
    StrictDropObstruction hreg t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r, w⟩ := exists_covBy_of_noMaxOrder c
  obtain ⟨v, hv⟩ := exists_covBy_of_noMaxOrder r
  obtain ⟨x', y', px, yc, M⟩ := B.motion hreg U w
  exact ⟨q, d, a, p, c, r, v, x', y', U, B, lt, w, hv,
    B.local_restart hreg U w hv, px, yc,
    B.first.motion hreg U B.step, M, B.later hreg U w lt⟩

/-- The region supremum `M` from `MinimalMixed.limit` is strictly below `x i`,
has no `NearLayer M t`, reaches `t`, has `¬FixedBetween M t S`, and admits no
`RestartRegion M r t S`. -/
theorem regionSup_properties (K : MinimalMixed t S) (T : Region q t S)
    (e : E n x y) (h : t < x n) (v : y n < S) (j : i < n)
    (g : q < x i) (l : x i < y i) (u : y i ≤ t)
    {M : Ω} (L : RegionLimit q M t S) (Mx : M ≤ x i)
    (supM : ∀ b, q ≤ b → Region b t S → b < x i → b < M) :
    M < x i ∧ ¬NearLayer M t ∧ Reach M t ∧ ¬FixedBetween M t S ∧
      ∀ r, ¬RestartRegion M r t S := by
  have lt_t : M < t := Mx.trans_lt (l.trans_le u)
  obtain ⟨yt, _⟩ := K.local_lower hreg T e h v j g l u
  have Z := L.no_finite hreg lt_t T.bound e j Mx l yt (h.trans_le (e.shape.le _ le_rfl))
  have Mlt : M < x i := Mx.lt_of_ne (fun eq => Z (NearLayer.of_le eq.ge))
  have nNear : ¬NearLayer M t := fun H => Z (H.down (l.le.trans u))
  have reachM : Reach M t := (L.reach hreg lt_t.le).2
  have nFix : ¬FixedBetween M t S := fun D =>
    l.ne (D _ _ _ e h v i j Mlt (l.le.trans u))
  have nRestart : ∀ r, ¬RestartRegion M r t S := by
    intro r R
    obtain ⟨b, N, Rb, bx⟩ := K.local_restart hreg R e h v j Mlt l u
    have Mb : M < b := R.lower.trans_lt N.past
    exact Mb.not_gt (supM b (L.1.le.trans Mb.le) Rb bx)
  exact ⟨Mlt, nNear, reachM, nFix, nRestart⟩

/-- Every `RestartObstruction b d' t S` starting in `[q, M)` below `x i`
must satisfy `d' ≤ M`: otherwise `U'.next` at `M` would yield a `RestartRegion`
at `M`. -/
theorem obstruction_le_regionSup (K : MinimalMixed t S) (T : Region q t S)
    (e : E n x y) (h : t < x n) (v : y n < S) (j : i < n)
    (g : q < x i) (l : x i < y i) (u : y i ≤ t)
    {M : Ω} (L : RegionLimit q M t S) (Mx : M ≤ x i)
    (supM : ∀ b, q ≤ b → Region b t S → b < x i → b < M)
    (bM : b < M) (U' : RestartObstruction b d' t S) :
    d' ≤ M := by
  have ⟨_, _, reachM, _, nRestart⟩ := regionSup_properties hreg K T e h v j g l u L Mx supM
  refine le_of_not_gt fun Md => ?_
  obtain ⟨r, _, R, _⟩ := U'.next M bM.le Md reachM
  exact nRestart r R

/-- If a `RestartObstruction b M t S` lands right on the region supremum `M`,
every `ProperBand` at `M` must drop strictly (`c < t`), excluding `c = t`. -/
theorem strictDrop_of_obstruction_at_regionSup (K : MinimalMixed t S) (T : Region q t S)
    (e : E n x y) (h : t < x n) (v : y n < S) (j : i < n)
    (g : q < x i) (l : x i < y i) (u : y i ≤ t)
    {M : Ω} (L : RegionLimit q M t S) (Mx : M ≤ x i)
    (supM : ∀ b, q ≤ b → Region b t S → b < x i → b < M)
    (U' : RestartObstruction b M t S) (B : ProperBand (o) M a p c t S) :
    c < t ∧ StrictDropObstruction hreg t := by
  have ⟨Mlt, _, _, _, _⟩ := regionSup_properties hreg K T e h v j g l u L Mx supM
  have clt : c < t := B.high.lt_of_ne fun eq => by
    subst eq
    obtain ⟨b', N, Rb', b'x⟩ := properBand_next_child_witness hreg B U' e h v j Mlt l u
    have Mb' : M < b' := (B.first.lt.trans B.step.lt).trans N.past
    exact Mb'.not_gt (supM b' (L.1.le.trans Mb'.le) Rb' b'x)
  exact ⟨clt, strictDrop_of_band_lt hreg U' B clt⟩

/-- Main dichotomy for a stage-one gap `S < C`:
either there is a genuine strict-drop obstruction (`c < t`) with a later motion,
or the region supremum `M < x i` is a stuck `RegionLimit` carrying a cofinal
supply of same-maximum (`c = t`) `RestartObstruction`/`ProperBand`/`RestartRegion`
blocks strictly below `M`, with every obstruction from `[q₀, M)` trapped strictly
below `M`. -/
theorem gap_strict_drop_or_cofinal_same_max (gap : S < C) :
    ∃ q₀ t M n x y i,
      MinimalMixed t S ∧ Region q₀ t S ∧ RegionLimit q₀ M t S ∧
      E n x y ∧ t < x n ∧ y n < S ∧ i < n ∧ q₀ < M ∧ M < x i ∧ x i < y i ∧ y i ≤ t ∧
      Reach M t ∧ ¬NearLayer M t ∧ ¬FixedBetween M t S ∧
      (∀ b, q₀ ≤ b → Region b t S → b < x i → b < M) ∧
      (∀ r, ¬RestartRegion M r t S) ∧
      (StrictDropObstruction hreg t ∨
        ((∀ b d', q₀ ≤ b → b < M → RestartObstruction b d' t S → d' < M) ∧
         (∀ b, q₀ ≤ b → b < M → Region b t S →
           ∃ d' a p b', b < d' ∧ d' < a ∧ a ⋖ p ∧ p < b' ∧ b' < M ∧
             RestartObstruction b d' t S ∧ ProperBand (o) d' a p t t S ∧
             RestartRegion a p t S ∧ RestartChild a p b' t t S ∧
             Region b' t S ∧ Motion (o) p d' a))) := by
  obtain ⟨q₀, t, M₀, K⟩ := least_mixed hreg gap
  obtain ⟨n, x, y, i, e, h, v, j, g, l, u⟩ := M₀.witness
  obtain ⟨M, L, Mx, supM⟩ := K.limit hreg M₀.1 e h v j g l u
  have ⟨Mlt, nNear, reachM, nFix, nRestart⟩ :=
    regionSup_properties hreg K M₀.1 e h v j g l u L Mx supM
  refine ⟨q₀, t, M, n, x, y, i, K, M₀.1, L, e, h, v, j, L.1, Mlt, l, u,
    reachM, nNear, nFix, supM, nRestart, ?_⟩
  by_cases hDrop : StrictDropObstruction hreg t
  · exact Or.inl hDrop
  · refine Or.inr ⟨?_, ?_⟩
    · intro b d' _ bM U'
      have dle := obstruction_le_regionSup hreg K M₀.1 e h v j g l u L Mx supM bM U'
      refine dle.lt_of_ne fun eq => ?_
      subst eq
      obtain ⟨a, L'⟩ := U'.proper_end hreg
      obtain ⟨p, c, B⟩ := L'.band hreg U'
      exact hDrop (strictDrop_of_obstruction_at_regionSup hreg K M₀.1 e h v j g l u
        L Mx supM U' B).2
    · intro b qb bM Rb
      have bx : b < x i := bM.trans Mlt
      obtain ⟨d', U', d'x⟩ := K.obstruction hreg Rb e h v j bx l u
      have d'le := obstruction_le_regionSup hreg K M₀.1 e h v j g l u L Mx supM bM U'
      have d'M : d' < M := d'le.lt_of_ne fun eq => by
        subst eq
        obtain ⟨a, L'⟩ := U'.proper_end hreg
        obtain ⟨p, c, B⟩ := L'.band hreg U'
        exact hDrop (strictDrop_of_obstruction_at_regionSup hreg K M₀.1 e h v j g l u
          L Mx supM U' B).2
      obtain ⟨a, L'⟩ := U'.proper_end hreg
      obtain ⟨p, c, B⟩ := L'.band hreg U'
      have ct : c = t := B.high.eq_or_lt.resolve_right fun clt =>
        hDrop (strictDrop_of_band_lt hreg U' B clt)
      subst ct
      obtain ⟨b', N, Rb', b'x⟩ := properBand_next_child_witness hreg B U' e h v j d'x l u
      have qb' : q₀ ≤ b' := qb.trans ((U'.limit.1.trans (B.first.lt.trans B.step.lt)).trans N.past).le
      have b'M : b' < M := supM b' qb' Rb' b'x
      exact ⟨d', a, p, b', U'.limit.1, B.first.lt, B.step, N.past, b'M,
        U', B, B.global_restart hreg U', N, Rb', B.first.motion hreg U' B.step⟩

/-- In the second branch of `gap_strict_drop_or_cofinal_same_max`, iterating the
same-maximum step produces an explicit strictly increasing `ω`-tower of
`RestartObstruction`, `ProperBand`, `RestartRegion`, and `RestartChild` blocks
strictly below the stuck `RegionLimit` `M`. -/
theorem same_max_omega_tower
    {q₀ t M : Ω} (T₀ : Region q₀ t S) (qM : q₀ < M)
    (step : ∀ b, q₀ ≤ b → b < M → Region b t S →
      ∃ d' a p b', b < d' ∧ d' < a ∧ a ⋖ p ∧ p < b' ∧ b' < M ∧
        RestartObstruction b d' t S ∧ ProperBand (o) d' a p t t S ∧
        RestartRegion a p t S ∧ RestartChild a p b' t t S ∧
        Region b' t S ∧ Motion (o) p d' a) :
    ∃ (bSeq dSeq aSeq pSeq : ℕ → Ω),
      bSeq 0 = q₀ ∧
      ∀ k : ℕ,
        q₀ ≤ bSeq k ∧ bSeq k < dSeq k ∧ dSeq k < aSeq k ∧ aSeq k ⋖ pSeq k ∧
        pSeq k < bSeq (k + 1) ∧ bSeq (k + 1) < M ∧
        Region (bSeq k) t S ∧ RestartObstruction (bSeq k) (dSeq k) t S ∧
        ProperBand (o) (dSeq k) (aSeq k) (pSeq k) t t S ∧
        RestartRegion (aSeq k) (pSeq k) t S ∧
        RestartChild (aSeq k) (pSeq k) (bSeq (k + 1)) t t S ∧
        Motion (o) (pSeq k) (dSeq k) (aSeq k) := by
  classical
  let Good := {b : Ω // q₀ ≤ b ∧ b < M ∧ Region b t S}
  let nextB : Good → Good := fun s =>
    let h := step s.1 s.2.1 s.2.2.1 s.2.2.2
    let b' := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
    have hb' := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
    ⟨b', s.2.1.trans ((hb'.1.trans (hb'.2.1.trans hb'.2.2.1.lt)).trans hb'.2.2.2.1).le,
      hb'.2.2.2.2.1, hb'.2.2.2.2.2.2.2.2.2.1⟩
  let seq : ℕ → Good := fun k => Nat.rec ⟨q₀, le_rfl, qM, T₀⟩ (fun _ s => nextB s) k
  let bSeq : ℕ → Ω := fun k => (seq k).1
  let dSeq : ℕ → Ω := fun k => Classical.choose (step (seq k).1 (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2)
  let aSeq : ℕ → Ω := fun k => Classical.choose (Classical.choose_spec (step (seq k).1 (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2))
  let pSeq : ℕ → Ω := fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (step (seq k).1 (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2)))
  refine ⟨bSeq, dSeq, aSeq, pSeq, rfl, fun k => ?_⟩
  have hk := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (step (seq k).1 (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2))))
  exact ⟨(seq k).2.1, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1,
    (seq k).2.2.2, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.1,
    hk.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2⟩

/-- In the second branch of `gap_strict_drop_or_cofinal_same_max`, full same-maximum
blocks `(b, d', a, p, b')` occur cofinally below `M`. -/
theorem cofinal_same_max_blocks
    {q₀ t M : Ω} (L : RegionLimit q₀ M t S)
    (step : ∀ b, q₀ ≤ b → b < M → Region b t S →
      ∃ d' a p b', b < d' ∧ d' < a ∧ a ⋖ p ∧ p < b' ∧ b' < M ∧
        RestartObstruction b d' t S ∧ ProperBand (o) d' a p t t S ∧
        RestartRegion a p t S ∧ RestartChild a p b' t t S ∧
        Region b' t S ∧ Motion (o) p d' a) :
    ∀ z < M, ∃ b d' a p b',
      z < b ∧ b < d' ∧ d' < a ∧ a ⋖ p ∧ p < b' ∧ b' < M ∧
      RestartObstruction b d' t S ∧ ProperBand (o) d' a p t t S ∧
      RestartRegion a p t S ∧ RestartChild a p b' t t S ∧
      Region b' t S ∧ Motion (o) p d' a := by
  intro z zM
  obtain ⟨b, zb, bM, qb, Rb⟩ := L.2 z zM
  obtain ⟨d', a, p, b', h⟩ := step b qb bM Rb
  exact ⟨b, d', a, p, b', zb, h⟩

end LogicUnity.CrossRepo.JointPinsClosureSameMaxDichotomy

#print axioms LogicUnity.CrossRepo.JointPinsClosureSameMaxDichotomy.properBand_lt_witness
#print axioms LogicUnity.CrossRepo.JointPinsClosureSameMaxDichotomy.properBand_next_child_witness
#print axioms LogicUnity.CrossRepo.JointPinsClosureSameMaxDichotomy.properBand_next_obstruction_witness
#print axioms LogicUnity.CrossRepo.JointPinsClosureSameMaxDichotomy.regionSup_properties
#print axioms LogicUnity.CrossRepo.JointPinsClosureSameMaxDichotomy.obstruction_le_regionSup
#print axioms LogicUnity.CrossRepo.JointPinsClosureSameMaxDichotomy.strictDrop_of_obstruction_at_regionSup
#print axioms LogicUnity.CrossRepo.JointPinsClosureSameMaxDichotomy.gap_strict_drop_or_cofinal_same_max
#print axioms LogicUnity.CrossRepo.JointPinsClosureSameMaxDichotomy.same_max_omega_tower
#print axioms LogicUnity.CrossRepo.JointPinsClosureSameMaxDichotomy.cofinal_same_max_blocks
