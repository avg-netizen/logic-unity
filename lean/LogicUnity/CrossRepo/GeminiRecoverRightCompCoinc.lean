import LogicUnity.CrossRepo.GeminiRecoverCompCoinc
import LogicUnity.CrossRepo.GeminiRecoverAppCompTowerCoinc

/-!
# RECOVER: Right-Composition & Two-Sided Composition Coincidence Dichotomy,
# Sharpness Witness, and Unconditional All-`n` `Fin 2` Invariance

Advances Row 12 / Row 24 (`RECOVER`, `OPEN-TARGETS.md` §7, `ROW-12-RECOVER.md`) with general,
stage-independent (`∀ n`), `Leveled`-free algebraic laws for strong movers at arbitrary limit
ranks `o, o'`:

1. **Universal Right-Composition & Two-Sided Composition Coincidence Dichotomy**:
   - `coinc_comp_right_of_lt`: `b(crit b) < min (crit g) (crit h) → Coinc (g ∘ b) (h ∘ b)`.
   - `coinc_comp_right_imp`: `Coinc (g ∘ b) (h ∘ b) → b(crit b) < min (crit g) (crit h) ∨ Coinc g h`.
   - `coinc_comp_right_iff_of_not_coinc`: when `¬ Coinc g h`,
     `Coinc (g ∘ b) (h ∘ b) ↔ b(crit b) < min (crit g) (crit h)`.
   - `coinc_two_sided_comp_iff_of_not_coinc`: when `¬ Coinc g h`,
     `Coinc (a ∘ (g ∘ b)) (a ∘ (h ∘ b)) ↔ (crit a < crit (g ∘ b) ∧ crit a < crit (h ∘ b)) ∨ b(crit b) < min (crit g) (crit h)`.
   - **Sharpness (`coinc_comp_right_not_converse`)**: for every strong mover `g : Self ho`,
     `h = g ∘ (g · g)`, and `b = g`, we have `Coinc g h` and `min (crit g) (crit h) ≤ b(crit b)`,
     yet `¬ Coinc (g ∘ b) (h ∘ b)`. This proves right-composition strictly differs from
     left-composition (`coinc_comp_left_iff`) and that `¬ Coinc g h` cannot be dropped.
2. **Automatic `PairSep` & Universal `Fin 2` Context Invariance**:
   - `pairSep_two_sided_comp_of_not_coinc`: `¬ Coinc g h` automatically supplies a named
     critical point `γ z k` separating `a ∘ (g ∘ b)` and `a ∘ (h ∘ b)`.
   - `two_invariant_comp_right_of_not_coinc` & `two_invariant_two_sided_comp_of_not_coinc`:
     any pair `{w₁, w₂}` that is non-coincident in both movers is `Fin 2`-invariant inside any
     right-composition `{w₁ ∘ b, w₂ ∘ b}` or two-sided composition `{a ∘ (w₁ ∘ b), a ∘ (w₂ ∘ b)}`.
   - `two_invariant_comp_right_of_lt` & `two_invariant_comp_right_of_lt_and_shift_ne`:
     right-composition over-shielding when `b(crit b) < min (crit w₁) (crit w₂)` (even when
     `Coinc w₁ w₂` is open).
3. **All-`n` Two-Sided Composition Families** (under the conditions stated). (Header corrected when filed, N:integrate-gemini-11.):
   - `{a ∘ (u^k ∘ b), a ∘ (u^m ∘ b)}` and `{u^k ∘ b, u^m ∘ b}` for all `a, b, u : Code`, `k, m : ℕ`;
   - `{a ∘ (u ∘ b), a ∘ ((u ∘ v) ∘ b)}` for `crit v ≤ crit u`;
   - `{a ∘ (u ∘ b), a ∘ ((v ∘ u) ∘ b)}` for `crit v ≤ u(crit u)`;
   - `{a ∘ ((u · v) ∘ b), a ∘ ((u ∘ v) ∘ b)}` for `crit u ≤ crit v`;
   - `{a ∘ (u^{m+1} ∘ b), a ∘ (rightSelfIter u r ∘ b)}` for all `1 ≤ m`, `r : ℕ`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints
open GeminiRecoverAppCompTowerCoinc
open scoped Classical

universe u v

/-! ## Section 1. Universal Right-Composition & Two-Sided Composition Coincidence Laws -/

section MoverLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho

theorem crit_comp_eq_min_local (a b : Self ho) :
    (Alg).crit ((Cmp).comp a b) = min ((Alg).crit a) ((Alg).crit b) :=
  (Cmp).crit_comp a b

/-- If `b(crit b) < min (crit g) (crit h)`, then `g ∘ b` and `h ∘ b` always coincide at
`x = crit b`. -/
theorem coinc_comp_right_of_lt (g h b : Self ho)
    (hlt : (Alg).act b ((Alg).crit b) < min ((Alg).crit g) ((Alg).crit h)) :
    Coinc ((Cmp).comp g b) ((Cmp).comp h b) := by
  have hbg : (Alg).act b ((Alg).crit b) < (Alg).crit g := lt_of_lt_of_le hlt (min_le_left _ _)
  have hbh : (Alg).act b ((Alg).crit b) < (Alg).crit h := lt_of_lt_of_le hlt (min_le_right _ _)
  have hcrit_lt_g : (Alg).crit b < (Alg).crit g := ((Alg).crit_lt b).trans hbg
  have hcrit_lt_h : (Alg).crit b < (Alg).crit h := ((Alg).crit_lt b).trans hbh
  refine ⟨(Alg).crit b, ?_, ?_⟩
  · rw [crit_comp_eq_min_local, crit_comp_eq_min_local,
        min_eq_right hcrit_lt_g.le, min_eq_right hcrit_lt_h.le, max_self]
  · rw [(Cmp).act_comp, (Cmp).act_comp,
        (Alg).crit_fix g _ hbg, (Alg).crit_fix h _ hbh]

/-- Any coincidence of `g ∘ b` and `h ∘ b` on their common moved domain arises either from
`b(crit b) < min (crit g) (crit h)` or from a coincidence of `g` and `h` on their own
common moved domain. -/
theorem coinc_comp_right_imp (g h b : Self ho)
    (hc : Coinc ((Cmp).comp g b) ((Cmp).comp h b)) :
    (Alg).act b ((Alg).crit b) < min ((Alg).crit g) ((Alg).crit h) ∨ Coinc g h := by
  rcases hc with ⟨x, hx, heq⟩
  rw [(Cmp).act_comp, (Cmp).act_comp] at heq
  by_cases hlt : (Alg).act b ((Alg).crit b) < min ((Alg).crit g) ((Alg).crit h)
  · exact Or.inl hlt
  · right
    have hmin_le : min ((Alg).crit g) ((Alg).crit h) ≤ (Alg).act b ((Alg).crit b) :=
      not_lt.mp hlt
    rw [crit_comp_eq_min_local, crit_comp_eq_min_local] at hx
    have hxg : min ((Alg).crit g) ((Alg).crit b) ≤ x := (le_max_left _ _).trans hx
    have hxh : min ((Alg).crit h) ((Alg).crit b) ≤ x := (le_max_right _ _).trans hx
    have hbx_ge_min : min ((Alg).crit g) ((Alg).crit h) ≤ (Alg).act b x := by
      by_cases hxb : (Alg).crit b ≤ x
      · exact hmin_le.trans (((Alg).act_strictMono b).monotone hxb)
      · push Not at hxb
        have hgx : (Alg).crit g ≤ x := by
          by_cases hgb : (Alg).crit g ≤ (Alg).crit b
          · rwa [min_eq_left hgb] at hxg
          · exact (hxb.not_ge (by rwa [min_eq_right (le_of_not_ge hgb)] at hxg)).elim
        exact (min_le_left _ _).trans (hgx.trans ((Alg).act_strictMono b).le_apply)
    refine ⟨(Alg).act b x, ?_, heq⟩
    rw [max_le_iff]
    by_cases hle_g : (Alg).crit g ≤ (Alg).act b x
    · have hgt_g : (Alg).act b x < (Alg).act g ((Alg).act b x) :=
        act_gt_self_of_crit_le g hle_g
      have hle_h : (Alg).crit h ≤ (Alg).act b x := by
        by_contra! hlt_h
        exact hgt_g.ne' (heq.trans ((Alg).crit_fix h _ hlt_h))
      exact ⟨hle_g, hle_h⟩
    · have hle_h : (Alg).crit h ≤ (Alg).act b x := by
        rcases min_cases ((Alg).crit g) ((Alg).crit h) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · exact (hle_g (hmin ▸ hbx_ge_min)).elim
        · exact hmin ▸ hbx_ge_min
      have hgt_h : (Alg).act b x < (Alg).act h ((Alg).act b x) :=
        act_gt_self_of_crit_le h hle_h
      have hle_g' : (Alg).crit g ≤ (Alg).act b x := by
        by_contra! hlt_g
        exact hgt_h.ne' (heq.symm.trans ((Alg).crit_fix g _ hlt_g))
      exact ⟨hle_g', hle_h⟩

/-- **Exact Right-Composition Dichotomy for Non-Coincident Movers**:
    if `¬ Coinc g h`, then `Coinc (g ∘ b) (h ∘ b) ↔ b(crit b) < min (crit g) (crit h)`. -/
theorem coinc_comp_right_iff_of_not_coinc (g h b : Self ho) (hnc : ¬ Coinc g h) :
    Coinc ((Cmp).comp g b) ((Cmp).comp h b) ↔
      (Alg).act b ((Alg).crit b) < min ((Alg).crit g) ((Alg).crit h) := by
  constructor
  · intro hc
    exact (coinc_comp_right_imp g h b hc).resolve_right hnc
  · exact coinc_comp_right_of_lt g h b

/-- **Exact Two-Sided Composition Dichotomy for Non-Coincident Movers**:
    if `¬ Coinc g h`, then `Coinc (a ∘ (g ∘ b)) (a ∘ (h ∘ b))` is completely decided by the
    two critical-point inequalities `crit a < crit (g ∘ b) ∧ crit a < crit (h ∘ b)` and
    `b(crit b) < min (crit g) (crit h)`. -/
theorem coinc_two_sided_comp_iff_of_not_coinc (a g h b : Self ho) (hnc : ¬ Coinc g h) :
    Coinc ((Cmp).comp a ((Cmp).comp g b)) ((Cmp).comp a ((Cmp).comp h b)) ↔
      ((Alg).crit a < (Alg).crit ((Cmp).comp g b) ∧
       (Alg).crit a < (Alg).crit ((Cmp).comp h b)) ∨
      (Alg).act b ((Alg).crit b) < min ((Alg).crit g) ((Alg).crit h) := by
  rw [GeminiRecoverAppCompTowerCoinc.coinc_comp_left_iff,
      coinc_comp_right_iff_of_not_coinc g h b hnc]

/-- **Sharpness Witness Separating Right-Composition from Left-Composition**:
    for every strong mover `g : Self ho`, setting `h = g ∘ (g · g)` and `b = g` gives
    `Coinc g h` and `min (crit g) (crit h) ≤ b(crit b)`, yet `¬ Coinc (g ∘ b) (h ∘ b)`. -/
theorem coinc_comp_right_not_converse (g : Self ho) :
    let h := (Cmp).comp g ((Alg).app g g)
    Coinc g h ∧
      min ((Alg).crit g) ((Alg).crit h) ≤ (Alg).act g ((Alg).crit g) ∧
      ¬ Coinc ((Cmp).comp g g) ((Cmp).comp h g) := by
  intro h
  have hcrit_app : (Alg).crit ((Alg).app g g) = (Alg).act g ((Alg).crit g) :=
    (Alg).crit_app g g
  have hcrit_lt : (Alg).crit g < (Alg).crit ((Alg).app g g) := by
    rw [hcrit_app]; exact (Alg).crit_lt g
  have hcrit_h : (Alg).crit h = (Alg).crit g := by
    change (Alg).crit ((Cmp).comp g ((Alg).app g g)) = (Alg).crit g
    rw [crit_comp_eq_min_local, min_eq_left hcrit_lt.le]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(Alg).crit g, by rw [hcrit_h, max_self], ?_⟩
    change (Alg).act g ((Alg).crit g) = (Alg).act ((Cmp).comp g ((Alg).app g g)) ((Alg).crit g)
    rw [(Cmp).act_comp, (Alg).crit_fix ((Alg).app g g) _ hcrit_lt]
  · rw [hcrit_h, min_self]
    exact ((Alg).crit_lt g).le
  · rintro ⟨x, hx, heq⟩
    have hcrit_gg : (Alg).crit ((Cmp).comp g g) = (Alg).crit g := by
      rw [crit_comp_eq_min_local, min_self]
    have hxg : (Alg).crit g ≤ x := by
      have h1 : (Alg).crit ((Cmp).comp g g) ≤ x := (le_max_left _ _).trans hx
      rwa [hcrit_gg] at h1
    have hgx : (Alg).crit g ≤ (Alg).act g x := hxg.trans ((Alg).act_strictMono g).le_apply
    have hlt_step : (Alg).act g x < (Alg).act g ((Alg).act g x) :=
      act_gt_self_of_crit_le g hgx
    have hlt_full : (Alg).act g ((Alg).act g x) < (Alg).act g ((Alg).act g ((Alg).act g x)) :=
      (Alg).act_strictMono g hlt_step
    have heq' : (Alg).act g ((Alg).act g x) = (Alg).act g ((Alg).act g ((Alg).act g x)) := by
      simpa [h, (Cmp).act_comp, (Alg).act_app] using heq
    exact hlt_full.ne heq'

end MoverLaws

/-! ## Section 2. Automatic `PairSep`, Right-Composition Over-Shielding & Two-Sided Context Invariance -/

section ContextInvariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ" => RealizeAbstractTables.gamma Alg
local notation "γ'" => RealizeAbstractTables.gamma Alg'

private theorem crit_rightSelfMover_eq_kappa (g : Self ho) :
    ∀ n : ℕ, (Alg).crit (rightSelfMover g n) = kappa Alg g n
  | 0 => rfl
  | n + 1 => by
    change (Alg).crit ((Alg).app g (rightSelfMover g n)) = (Alg).act g (kappa Alg g n)
    rw [(Alg).crit_app, crit_rightSelfMover_eq_kappa g n]

/-- Named critical points `γ z k` are cofinal in `Set.Iio o`. -/
theorem exists_gamma_gt (z : Self ho) (M : Set.Iio o) :
    ∃ k : ℕ, M < γ z k := by
  obtain ⟨n, hn⟩ := orbit_cofinal z M
  have hcrit : (Alg).crit (RealizeQiSource.eval Cmp z (rightSelfIter .gen n)) = kappa Alg z n := by
    rw [eval_rightSelfIter]
    exact crit_rightSelfMover_eq_kappa z n
  have hγ := RealizeQiUniversality.critical (levelled z) z (universeLaws ho) (rightSelfIter .gen n)
  exact ⟨_, by rw [← hγ, hcrit]; exact hn⟩

/-- **Automatic Named Separation for Right-Composition around Non-Coincident Movers**:
    if `¬ Coinc g h`, then for every `b : Self ho` there exists `k : ℕ` with
    `(g ∘ b)(γ z k) ≠ (h ∘ b)(γ z k)`. -/
theorem pairSep_comp_right_of_not_coinc (z : Self ho) (g h b : Self ho) (hnc : ¬ Coinc g h) :
    ∃ k : ℕ, (Alg).act ((Cmp).comp g b) (γ z k) ≠ (Alg).act ((Cmp).comp h b) (γ z k) := by
  obtain ⟨k, hk⟩ := exists_gamma_gt z (max ((Alg).crit g) ((Alg).crit h))
  refine ⟨k, fun heq => hnc ⟨(Alg).act b (γ z k), ?_, ?_⟩⟩
  · exact hk.le.trans ((Alg).act_strictMono b).le_apply
  · simpa [(Cmp).act_comp] using heq

/-- **Automatic Named Separation for Two-Sided Composition around Non-Coincident Movers**:
    if `¬ Coinc g h`, then for every `a, b : Self ho` there exists `k : ℕ` with
    `(a ∘ (g ∘ b))(γ z k) ≠ (a ∘ (h ∘ b))(γ z k)`. -/
theorem pairSep_two_sided_comp_of_not_coinc (z : Self ho) (a g h b : Self ho)
    (hnc : ¬ Coinc g h) :
    ∃ k : ℕ, (Alg).act ((Cmp).comp a ((Cmp).comp g b)) (γ z k) ≠
      (Alg).act ((Cmp).comp a ((Cmp).comp h b)) (γ z k) := by
  obtain ⟨k, hk⟩ := pairSep_comp_right_of_not_coinc z g h b hnc
  refine ⟨k, fun heq => hk ?_⟩
  simp only [(Cmp).act_comp] at heq ⊢
  exact ((Alg).act_strictMono a).injective heq

private theorem crit_lt_iff_transfer (z : Self ho) (z' : Self ho') (u v : Code) :
    (Alg).crit (RealizeQiSource.eval Cmp z u) < (Alg).crit (RealizeQiSource.eval Cmp z v) ↔
    (Alg').crit (RealizeQiSource.eval Cmp' z' u) < (Alg').crit (RealizeQiSource.eval Cmp' z' v) := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  rw [RealizeQiUniversality.critical H z L u, RealizeQiUniversality.critical H z L v,
      (RealizeAbstractTables.strict Alg z).lt_iff_lt,
      RealizeQiUniversality.critical H z' L' u, RealizeQiUniversality.critical H z' L' v,
      (RealizeAbstractTables.strict Alg' z').lt_iff_lt]

private theorem act_crit_lt_crit_iff_transfer (z : Self ho) (z' : Self ho') (b u : Code) :
    (Alg).act (RealizeQiSource.eval Cmp z b) ((Alg).crit (RealizeQiSource.eval Cmp z b)) <
      (Alg).crit (RealizeQiSource.eval Cmp z u) ↔
    (Alg').act (RealizeQiSource.eval Cmp' z' b) ((Alg').crit (RealizeQiSource.eval Cmp' z' b)) <
      (Alg').crit (RealizeQiSource.eval Cmp' z' u) := by
  have h1 : (Alg).act (RealizeQiSource.eval Cmp z b) ((Alg).crit (RealizeQiSource.eval Cmp z b)) =
      (Alg).crit (RealizeQiSource.eval Cmp z (.app b b)) := by
    change _ = (Alg).crit ((Alg).app (RealizeQiSource.eval Cmp z b) (RealizeQiSource.eval Cmp z b))
    exact ((Alg).crit_app _ _).symm
  have h1' : (Alg').act (RealizeQiSource.eval Cmp' z' b) ((Alg').crit (RealizeQiSource.eval Cmp' z' b)) =
      (Alg').crit (RealizeQiSource.eval Cmp' z' (.app b b)) := by
    change _ = (Alg').crit ((Alg').app (RealizeQiSource.eval Cmp' z' b) (RealizeQiSource.eval Cmp' z' b))
    exact ((Alg').crit_app _ _).symm
  rw [h1, h1']
  exact crit_lt_iff_transfer z z' (.app b b) u

/-- **Universal Right-Composition Context Invariance around Non-Coincident Pairs**:
    if `{w₁, w₂}` is non-coincident in both `z` and `z'`, then `{w₁ ∘ b, w₂ ∘ b}` is
    unconditionally `Fin 2`-invariant for every `b : Code` (zero `hsep` or critical bounds). -/
theorem two_invariant_comp_right_of_not_coinc (z : Self ho) (z' : Self ho') (w₁ w₂ b : Code)
    (hnc : ¬ Coinc (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂))
    (hnc' : ¬ Coinc (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' w₂))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp w₁ b, .comp w₂ b} : Set Code) P ↔
    Observes Cmp' z' ({.comp w₁ b, .comp w₂ b} : Set Code) P := by
  have hsep : (Alg).crit (RealizeQiSource.eval Cmp z (.comp w₁ b)) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (.comp w₂ b)) ∨
      RealizeQiSource.eval Cmp z (.comp w₁ b) = RealizeQiSource.eval Cmp z (.comp w₂ b) ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (.comp w₁ b)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp w₂ b)) (γ z k) :=
    Or.inr (Or.inr (pairSep_comp_right_of_not_coinc z _ _ _ hnc))
  refine (two_invariant_pair_iff_coinc z z' (.comp w₁ b) (.comp w₂ b) hsep).mpr ?_ P
  change Coinc ((Cmp).comp (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z b))
      ((Cmp).comp (RealizeQiSource.eval Cmp z w₂) (RealizeQiSource.eval Cmp z b)) ↔
    Coinc ((Cmp').comp (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' b))
      ((Cmp').comp (RealizeQiSource.eval Cmp' z' w₂) (RealizeQiSource.eval Cmp' z' b))
  rw [coinc_comp_right_iff_of_not_coinc _ _ _ hnc,
      coinc_comp_right_iff_of_not_coinc _ _ _ hnc',
      lt_min_iff, lt_min_iff,
      act_crit_lt_crit_iff_transfer z z' b w₁,
      act_crit_lt_crit_iff_transfer z z' b w₂]

/-- **Universal Two-Sided Composition Context Invariance around Non-Coincident Pairs**:
    if `{w₁, w₂}` is non-coincident in both `z` and `z'`, then `{a ∘ (w₁ ∘ b), a ∘ (w₂ ∘ b)}`
    is unconditionally `Fin 2`-invariant for every `a, b : Code` (zero `hsep` or critical bounds). -/
theorem two_invariant_two_sided_comp_of_not_coinc (z : Self ho) (z' : Self ho')
    (a w₁ w₂ b : Code)
    (hnc : ¬ Coinc (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z w₂))
    (hnc' : ¬ Coinc (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' w₂))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp a (.comp w₁ b), .comp a (.comp w₂ b)} : Set Code) P ↔
    Observes Cmp' z' ({.comp a (.comp w₁ b), .comp a (.comp w₂ b)} : Set Code) P := by
  have hsep : (Alg).crit (RealizeQiSource.eval Cmp z (.comp a (.comp w₁ b))) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (.comp a (.comp w₂ b))) ∨
      RealizeQiSource.eval Cmp z (.comp a (.comp w₁ b)) =
        RealizeQiSource.eval Cmp z (.comp a (.comp w₂ b)) ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (.comp a (.comp w₁ b))) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp a (.comp w₂ b))) (γ z k) :=
    Or.inr (Or.inr (pairSep_two_sided_comp_of_not_coinc z _ _ _ _ hnc))
  refine (two_invariant_pair_iff_coinc z z'
      (.comp a (.comp w₁ b)) (.comp a (.comp w₂ b)) hsep).mpr ?_ P
  change Coinc ((Cmp).comp (RealizeQiSource.eval Cmp z a)
        ((Cmp).comp (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z b)))
      ((Cmp).comp (RealizeQiSource.eval Cmp z a)
        ((Cmp).comp (RealizeQiSource.eval Cmp z w₂) (RealizeQiSource.eval Cmp z b))) ↔
    Coinc ((Cmp').comp (RealizeQiSource.eval Cmp' z' a)
        ((Cmp').comp (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' b)))
      ((Cmp').comp (RealizeQiSource.eval Cmp' z' a)
        ((Cmp').comp (RealizeQiSource.eval Cmp' z' w₂) (RealizeQiSource.eval Cmp' z' b)))
  rw [coinc_two_sided_comp_iff_of_not_coinc _ _ _ _ hnc,
      coinc_two_sided_comp_iff_of_not_coinc _ _ _ _ hnc',
      lt_min_iff, lt_min_iff,
      act_crit_lt_crit_iff_transfer z z' b w₁,
      act_crit_lt_crit_iff_transfer z z' b w₂]
  have ha1 := crit_lt_iff_transfer z z' a (.comp w₁ b)
  have ha2 := crit_lt_iff_transfer z z' a (.comp w₂ b)
  exact or_congr (and_congr ha1 ha2) Iff.rfl

/-- **Right-Composition Over-Shielding**:
    for ANY `w₁, w₂, b : Code` (even when `Coinc w₁ w₂` is open), if
    `b(crit b) < min (crit w₁) (crit w₂)` and `{w₁ ∘ b, w₂ ∘ b}` satisfies `hsep`, then
    `{w₁ ∘ b, w₂ ∘ b}` is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_comp_right_of_lt (z : Self ho) (z' : Self ho') (w₁ w₂ b : Code)
    (hlt : (Alg).act (RealizeQiSource.eval Cmp z b)
        ((Alg).crit (RealizeQiSource.eval Cmp z b)) <
      min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
          ((Alg).crit (RealizeQiSource.eval Cmp z w₂)))
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z (.comp w₁ b)) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (.comp w₂ b)) ∨
      RealizeQiSource.eval Cmp z (.comp w₁ b) = RealizeQiSource.eval Cmp z (.comp w₂ b) ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (.comp w₁ b)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp w₂ b)) (γ z k))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp w₁ b, .comp w₂ b} : Set Code) P ↔
    Observes Cmp' z' ({.comp w₁ b, .comp w₂ b} : Set Code) P := by
  have hlt' : (Alg').act (RealizeQiSource.eval Cmp' z' b)
        ((Alg').crit (RealizeQiSource.eval Cmp' z' b)) <
      min ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁))
          ((Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) := by
    rw [lt_min_iff] at hlt ⊢
    exact ⟨(act_crit_lt_crit_iff_transfer z z' b w₁).mp hlt.1,
           (act_crit_lt_crit_iff_transfer z z' b w₂).mp hlt.2⟩
  refine (two_invariant_pair_iff_coinc z z' (.comp w₁ b) (.comp w₂ b) hsep).mpr ?_ P
  exact iff_of_true (coinc_comp_right_of_lt _ _ _ hlt) (coinc_comp_right_of_lt _ _ _ hlt')

/-- Asymptotic `kappa`-shift of a `Code` word. -/
def codeShift : Code → ℕ
  | .gen => 1
  | .app _ b => codeShift b
  | .comp a b => codeShift a + codeShift b

/-- Asymptotic `kappa`-threshold of a `Code` word. -/
def codeThreshold : Code → ℕ
  | .gen => 0
  | .comp a b => max (codeThreshold a) (codeThreshold b)
  | .app a b => max (codeThreshold a) (codeThreshold b) + codeShift a

theorem eval_kappa_eventually (z : Self ho) (c : Code) :
    ∀ k : ℕ, codeThreshold c ≤ k →
      (Alg).act (RealizeQiSource.eval Cmp z c) (kappa Alg z k) =
        kappa Alg z (k + codeShift c) := by
  induction c with
  | gen =>
    intro k _
    rfl
  | comp a b iha ihb =>
    intro k hk
    have ha : codeThreshold a ≤ k := (le_max_left _ _).trans hk
    have hb : codeThreshold b ≤ k := (le_max_right _ _).trans hk
    have ha' : codeThreshold a ≤ k + codeShift b := ha.trans (Nat.le_add_right _ _)
    change (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z a) (RealizeQiSource.eval Cmp z b))
      (kappa Alg z k) = kappa Alg z (k + (codeShift a + codeShift b))
    rw [(Cmp).act_comp, ihb k hb, iha (k + codeShift b) ha', Nat.add_assoc,
        Nat.add_comm (codeShift b) (codeShift a)]
  | app a b iha ihb =>
    intro k hk
    let m := k - codeShift a
    have hm_add : m + codeShift a = k := by
      have h1 : codeShift a ≤ k := (Nat.le_add_left _ _).trans hk
      omega
    have ha : codeThreshold a ≤ m := by
      have h1 : codeThreshold a + codeShift a ≤ k :=
        (Nat.add_le_add_right (le_max_left _ _) _).trans hk
      omega
    have hb : codeThreshold b ≤ m := by
      have h1 : codeThreshold b + codeShift a ≤ k :=
        (Nat.add_le_add_right (le_max_right _ _) _).trans hk
      omega
    have ha' : codeThreshold a ≤ m + codeShift b := ha.trans (Nat.le_add_right _ _)
    change (Alg).act ((Alg).app (RealizeQiSource.eval Cmp z a) (RealizeQiSource.eval Cmp z b))
      (kappa Alg z k) = kappa Alg z (k + codeShift b)
    rw [← hm_add, ← iha m ha, (Alg).act_app, ihb m hb, iha (m + codeShift b) ha',
        Nat.add_assoc, Nat.add_comm (codeShift b) (codeShift a), ← Nat.add_assoc, hm_add]

/-- **Right-Composition Over-Shielding with Automatic Separation (Zero `hsep`)**:
    for ANY `w₁, w₂, b : Code` with `codeShift w₁ ≠ codeShift w₂` and
    `b(crit b) < min (crit w₁) (crit w₂)`, `{w₁ ∘ b, w₂ ∘ b}` is unconditionally
    `Fin 2`-invariant (even when `Coinc w₁ w₂` is open). -/
theorem two_invariant_comp_right_of_lt_and_shift_ne (z : Self ho) (z' : Self ho')
    (w₁ w₂ b : Code)
    (hlt : (Alg).act (RealizeQiSource.eval Cmp z b)
        ((Alg).crit (RealizeQiSource.eval Cmp z b)) <
      min ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
          ((Alg).crit (RealizeQiSource.eval Cmp z w₂)))
    (hshift : codeShift w₁ ≠ codeShift w₂)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp w₁ b, .comp w₂ b} : Set Code) P ↔
    Observes Cmp' z' ({.comp w₁ b, .comp w₂ b} : Set Code) P := by
  let k0 := max (codeThreshold (.comp w₁ b)) (codeThreshold (.comp w₂ b))
  have hcrit : (Alg).crit (RealizeQiSource.eval Cmp z (rightSelfIter .gen k0)) =
      kappa Alg z k0 := by
    rw [eval_rightSelfIter]
    exact crit_rightSelfMover_eq_kappa z k0
  have hγ := RealizeQiUniversality.critical (levelled z) z (universeLaws ho)
    (rightSelfIter .gen k0)
  have hne : (Alg).act (RealizeQiSource.eval Cmp z (.comp w₁ b)) (kappa Alg z k0) ≠
      (Alg).act (RealizeQiSource.eval Cmp z (.comp w₂ b)) (kappa Alg z k0) := by
    rw [eval_kappa_eventually z (.comp w₁ b) k0 (le_max_left _ _),
        eval_kappa_eventually z (.comp w₂ b) k0 (le_max_right _ _)]
    intro heq
    have hidx := (kappa_strictMono z).injective heq
    simp only [codeShift] at hidx
    exact hshift (by omega)
  have hsep : (Alg).crit (RealizeQiSource.eval Cmp z (.comp w₁ b)) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (.comp w₂ b)) ∨
      RealizeQiSource.eval Cmp z (.comp w₁ b) = RealizeQiSource.eval Cmp z (.comp w₂ b) ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (.comp w₁ b)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp w₂ b)) (γ z k) :=
    Or.inr (Or.inr ⟨_, by rw [← hγ, hcrit]; exact hne⟩)
  exact two_invariant_comp_right_of_lt z z' w₁ w₂ b hlt hsep P

end ContextInvariance

/-! ## Section 3. Unconditional All-`n` Two-Sided Composition Families -/

section ConcreteFamilies

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

private theorem act_iterate_strict_inc (g : Self ho) {x : Set.Iio o} (hx : (Alg).crit g ≤ x) :
    ∀ k : ℕ, ((Alg).act g)^[k] x < ((Alg).act g)^[k + 1] x
  | 0 => act_gt_self_of_crit_le g hx
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (Alg).act_strictMono g (act_iterate_strict_inc g hx k)

private theorem act_iterate_lt_of_lt (g : Self ho) {x : Set.Iio o} (hx : (Alg).crit g ≤ x)
    {k m : ℕ} (hkm : k < m) :
    ((Alg).act g)^[k] x < ((Alg).act g)^[m] x := by
  induction m with
  | zero => exact (Nat.not_lt_zero k hkm).elim
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
    · exact (ih hlt).trans (act_iterate_strict_inc g hx m)
    · exact act_iterate_strict_inc g hx k

private theorem crit_compPowMover_eq (g : Self ho) :
    ∀ k : ℕ, (Alg).crit (compPowMover g k) = (Alg).crit g
  | 0 => rfl
  | k + 1 => by
    change (Alg).crit ((Cmp).comp g (compPowMover g k)) = (Alg).crit g
    rw [crit_comp_eq_min_local, crit_compPowMover_eq g k, min_self]

/-- Distinct composition powers `g^{k+1}` and `g^{m+1}` (`k ≠ m`) never coincide on
`[crit g, o)`. -/
theorem not_coinc_compPowMover_of_ne (g : Self ho) {k m : ℕ} (hne : k ≠ m) :
    ¬ Coinc (compPowMover g k) (compPowMover g m) := by
  rintro ⟨x, hx, heq⟩
  rw [crit_compPowMover_eq g k, crit_compPowMover_eq g m, max_self] at hx
  rw [act_compPowMover g k x, act_compPowMover g m x] at heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (act_iterate_lt_of_lt g hx (Nat.succ_lt_succ hlt)).ne heq
  · exact (act_iterate_lt_of_lt g hx (Nat.succ_lt_succ hgt)).ne heq.symm

/-- **Unconditional Right-Composition Power Pair Invariance**:
    `{compPow u k ∘ b, compPow u m ∘ b}` is `Fin 2`-invariant for all `u, b : Code`, `k, m : ℕ`. -/
theorem two_invariant_comp_right_compPow (z : Self ho) (z' : Self ho')
    (u b : Code) (k m : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z ({.comp (compPow u k) b, .comp (compPow u m) b} : Set Code) P ↔
    Observes Cmp' z' ({.comp (compPow u k) b, .comp (compPow u m) b} : Set Code) P := by
  by_cases hkm : k = m
  · subst hkm
    have hset : ({.comp (compPow u k) b, .comp (compPow u k) b} : Set Code) =
        {.comp (compPow u k) b} := by ext c; simp
    rw [hset]
    exact two_invariant_singleton z z' _ P
  · refine two_invariant_comp_right_of_not_coinc z z' (compPow u k) (compPow u m) b ?_ ?_ P
    · rw [eval_compPow, eval_compPow]; exact not_coinc_compPowMover_of_ne _ hkm
    · rw [eval_compPow, eval_compPow]; exact not_coinc_compPowMover_of_ne _ hkm

/-- **Unconditional Two-Sided Composition Power Pair Invariance**:
    `{a ∘ (compPow u k ∘ b), a ∘ (compPow u m ∘ b)}` is `Fin 2`-invariant for all
    `a, b, u : Code` and all `k, m : ℕ`. -/
theorem two_invariant_two_sided_compPow (z : Self ho) (z' : Self ho')
    (a u b : Code) (k m : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z
      ({.comp a (.comp (compPow u k) b), .comp a (.comp (compPow u m) b)} : Set Code) P ↔
    Observes Cmp' z'
      ({.comp a (.comp (compPow u k) b), .comp a (.comp (compPow u m) b)} : Set Code) P := by
  by_cases hkm : k = m
  · subst hkm
    have hset : ({.comp a (.comp (compPow u k) b), .comp a (.comp (compPow u k) b)} : Set Code) =
        {.comp a (.comp (compPow u k) b)} := by ext c; simp
    rw [hset]
    exact two_invariant_singleton z z' _ P
  · refine two_invariant_two_sided_comp_of_not_coinc z z' a (compPow u k) (compPow u m) b ?_ ?_ P
    · rw [eval_compPow, eval_compPow]; exact not_coinc_compPowMover_of_ne _ hkm
    · rw [eval_compPow, eval_compPow]; exact not_coinc_compPowMover_of_ne _ hkm

/-- **Unconditional Two-Sided Context Invariance around Non-Coincident Right-Composition**:
    whenever `crit v ≤ crit u`, `{a ∘ (u ∘ b), a ∘ ((u ∘ v) ∘ b)}` is `Fin 2`-invariant for all
    `a, b, u, v : Code`. -/
theorem two_invariant_two_sided_comp_right_noncoinc (z : Self ho) (z' : Self ho')
    (a u v b : Code)
    (hle : (Alg).crit (RealizeQiSource.eval Cmp z v) ≤
      (Alg).crit (RealizeQiSource.eval Cmp z u))
    (P : Pattern (Fin 2)) :
    Observes Cmp z
      ({.comp a (.comp u b), .comp a (.comp (.comp u v) b)} : Set Code) P ↔
    Observes Cmp' z'
      ({.comp a (.comp u b), .comp a (.comp (.comp u v) b)} : Set Code) P := by
  have hle' : (Alg').crit (RealizeQiSource.eval Cmp' z' v) ≤
      (Alg').crit (RealizeQiSource.eval Cmp' z' u) := by
    have H := levelled z
    have L := universeLaws ho
    have L' := universeLaws ho'
    rw [RealizeQiUniversality.critical H z L v, RealizeQiUniversality.critical H z L u,
        (RealizeAbstractTables.strict Alg z).le_iff_le] at hle
    rw [RealizeQiUniversality.critical H z' L' v, RealizeQiUniversality.critical H z' L' u,
        (RealizeAbstractTables.strict Alg' z').le_iff_le]
    exact hle
  refine two_invariant_two_sided_comp_of_not_coinc z z' a u (.comp u v) b ?_ ?_ P
  · intro hc
    exact hle.not_gt ((GeminiRecoverCompCoinc.coincident_comp_right_iff _ _).mp hc)
  · intro hc'
    exact hle'.not_gt ((GeminiRecoverCompCoinc.coincident_comp_right_iff _ _).mp hc')

/-- **Unconditional Two-Sided Context Invariance around Non-Coincident Left-Composition**:
    whenever `crit v ≤ u(crit u)`, `{a ∘ (u ∘ b), a ∘ ((v ∘ u) ∘ b)}` is `Fin 2`-invariant
    for all `a, b, u, v : Code`. -/
theorem two_invariant_two_sided_comp_left_noncoinc (z : Self ho) (z' : Self ho')
    (a u v b : Code)
    (hle : (Alg).crit (RealizeQiSource.eval Cmp z v) ≤
      (Alg).act (RealizeQiSource.eval Cmp z u) ((Alg).crit (RealizeQiSource.eval Cmp z u)))
    (P : Pattern (Fin 2)) :
    Observes Cmp z
      ({.comp a (.comp u b), .comp a (.comp (.comp v u) b)} : Set Code) P ↔
    Observes Cmp' z'
      ({.comp a (.comp u b), .comp a (.comp (.comp v u) b)} : Set Code) P := by
  have hle' : (Alg').crit (RealizeQiSource.eval Cmp' z' v) ≤
      (Alg').act (RealizeQiSource.eval Cmp' z' u) ((Alg').crit (RealizeQiSource.eval Cmp' z' u)) := by
    have h1 : (Alg).act (RealizeQiSource.eval Cmp z u)
        ((Alg).crit (RealizeQiSource.eval Cmp z u)) =
        (Alg).crit (RealizeQiSource.eval Cmp z (.app u u)) := by
      change _ = (Alg).crit ((Alg).app _ _); exact ((Alg).crit_app _ _).symm
    have h1' : (Alg').act (RealizeQiSource.eval Cmp' z' u)
        ((Alg').crit (RealizeQiSource.eval Cmp' z' u)) =
        (Alg').crit (RealizeQiSource.eval Cmp' z' (.app u u)) := by
      change _ = (Alg').crit ((Alg').app _ _); exact ((Alg').crit_app _ _).symm
    have H := levelled z
    have L := universeLaws ho
    have L' := universeLaws ho'
    rw [h1] at hle
    rw [h1']
    rw [RealizeQiUniversality.critical H z L v, RealizeQiUniversality.critical H z L (.app u u),
        (RealizeAbstractTables.strict Alg z).le_iff_le] at hle
    rw [RealizeQiUniversality.critical H z' L' v, RealizeQiUniversality.critical H z' L' (.app u u),
        (RealizeAbstractTables.strict Alg' z').le_iff_le]
    exact hle
  refine two_invariant_two_sided_comp_of_not_coinc z z' a u (.comp v u) b ?_ ?_ P
  · intro hc
    exact hle.not_gt ((GeminiRecoverCompCoinc.coincident_comp_left_iff _ _).mp hc)
  · intro hc'
    exact hle'.not_gt ((GeminiRecoverCompCoinc.coincident_comp_left_iff _ _).mp hc')

/-- **Unconditional Two-Sided Context Invariance around Non-Coincident App-vs-Comp**:
    whenever `crit u ≤ crit v`, `{a ∘ ((u · v) ∘ b), a ∘ ((u ∘ v) ∘ b)}` is `Fin 2`-invariant
    for all `a, b, u, v : Code`. -/
theorem two_invariant_two_sided_app_comp_noncoinc (z : Self ho) (z' : Self ho')
    (a u v b : Code)
    (hle : (Alg).crit (RealizeQiSource.eval Cmp z u) ≤
      (Alg).crit (RealizeQiSource.eval Cmp z v))
    (P : Pattern (Fin 2)) :
    Observes Cmp z
      ({.comp a (.comp (.app u v) b), .comp a (.comp (.comp u v) b)} : Set Code) P ↔
    Observes Cmp' z'
      ({.comp a (.comp (.app u v) b), .comp a (.comp (.comp u v) b)} : Set Code) P := by
  have hle' : (Alg').crit (RealizeQiSource.eval Cmp' z' u) ≤
      (Alg').crit (RealizeQiSource.eval Cmp' z' v) := by
    have H := levelled z
    have L := universeLaws ho
    have L' := universeLaws ho'
    rw [RealizeQiUniversality.critical H z L u, RealizeQiUniversality.critical H z L v,
        (RealizeAbstractTables.strict Alg z).le_iff_le] at hle
    rw [RealizeQiUniversality.critical H z' L' u, RealizeQiUniversality.critical H z' L' v,
        (RealizeAbstractTables.strict Alg' z').le_iff_le]
    exact hle
  refine two_invariant_two_sided_comp_of_not_coinc z z' a (.app u v) (.comp u v) b ?_ ?_ P
  · intro hc
    exact hle.not_gt ((coinc_app_comp_iff _ _).mp hc)
  · intro hc'
    exact hle'.not_gt ((coinc_app_comp_iff _ _).mp hc')

/-- **Unconditional Two-Sided Context Invariance around Higher Composition Power vs Right-Self-Iteration**:
    for all `a, b, u : Code`, all `1 ≤ m`, and all `r : ℕ`,
    `{a ∘ (compPow u m ∘ b), a ∘ (rightSelfIter u r ∘ b)}` is `Fin 2`-invariant. -/
theorem two_invariant_two_sided_compPow_rightSelfIter (z : Self ho) (z' : Self ho')
    (a u b : Code) {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z
      ({.comp a (.comp (compPow u m) b), .comp a (.comp (rightSelfIter u r) b)} : Set Code) P ↔
    Observes Cmp' z'
      ({.comp a (.comp (compPow u m) b), .comp a (.comp (rightSelfIter u r) b)} : Set Code) P := by
  have hm0 : m ≠ 0 := by omega
  refine two_invariant_two_sided_comp_of_not_coinc z z' a (compPow u m) (rightSelfIter u r) b ?_ ?_ P
  · intro hc
    rw [eval_compPow, eval_rightSelfIter, coinc_compPow_rightSelfMover_iff] at hc
    exact hm0 hc
  · intro hc'
    rw [eval_compPow, eval_rightSelfIter, coinc_compPow_rightSelfMover_iff] at hc'
    exact hm0 hc'

end ConcreteFamilies

#print axioms coinc_comp_right_of_lt
#print axioms coinc_comp_right_imp
#print axioms coinc_comp_right_iff_of_not_coinc
#print axioms coinc_two_sided_comp_iff_of_not_coinc
#print axioms coinc_comp_right_not_converse
#print axioms pairSep_comp_right_of_not_coinc
#print axioms pairSep_two_sided_comp_of_not_coinc
#print axioms two_invariant_comp_right_of_not_coinc
#print axioms two_invariant_two_sided_comp_of_not_coinc
#print axioms two_invariant_comp_right_of_lt
#print axioms two_invariant_comp_right_of_lt_and_shift_ne
#print axioms two_invariant_comp_right_compPow
#print axioms two_invariant_two_sided_compPow
#print axioms two_invariant_two_sided_comp_right_noncoinc
#print axioms two_invariant_two_sided_comp_left_noncoinc
#print axioms two_invariant_two_sided_app_comp_noncoinc
#print axioms two_invariant_two_sided_compPow_rightSelfIter

end LogicUnity.CrossRepo.GeminiRecoverRightCompCoinc
