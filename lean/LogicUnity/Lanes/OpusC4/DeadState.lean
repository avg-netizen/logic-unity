import LogicUnity.Lanes.OpusC4.Isolate
import LogicUnity.Lanes.OpusC.Normalize
import LogicUnity.Lanes.OpusC2.KindB

/-!
# LogicUnity.Lanes.OpusC4.DeadState

* `no_strict_of_dead_state` — **any dimension, no triangularity**: if no interpretation of
  dimension `n` has a strict rule, then an interpretation of dimension `n + 1` with an
  intermediate state that cannot be entered from the first state, or cannot reach the last
  (after normalizing the markers), has none either. After `OpusC.trimRC` that state has a
  zero row or a zero column, and `no_strict_of_isolated_row/col` removes it.
* `dim4_all_live` — consequently in dimension 4 a strict rule forces every intermediate
  state to be live (after normalizing the markers). So LU-C-C5 is only needed when all
  three intermediate states are live, and then trimming changes nothing.
* `dim4_isolated_corner_eq` — in dimension 4, if isolating an intermediate state keeps weak
  orientation, every top-right rule gap of the isolated interpretation is zero. So the
  strictness half of LU-C-C5 can never be proved separately from its conclusion; the
  usable split is: (W) isolation keeps weak orientation, and (S) the top-right gap does not
  shrink under isolation (`triangular_dim4_of_WS`).
-/

namespace LogicUnity.Lanes.OpusC4

open LogicUnity.TrackC LogicUnity.Lanes.OpusC

variable {d : ℕ}

/-- **A dead intermediate state can be removed, any dimension.** -/
theorem no_strict_of_dead_state {n : ℕ} (hprev : NoStrict n) (I : MatrixInterp (n + 1))
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) (m : Fin (n + 2)) (hm0 : m ≠ 0)
    (hml : m ≠ Fin.last (n + 1)) (hdead : ¬ Reach I m ∨ ¬ CoReach I m) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  intro r hs
  have hl := reach_last_of_strict I hs
  have hJw := trimRC_weak I hl hw
  have hJ0 := trimRC_first I h00 hs
  have hJs : (trimRC I hl).StrictlyOrients r := by
    unfold MatrixInterp.StrictlyOrients
    rw [trimRC_corner, trimRC_corner]; exact hs
  rcases hdead with h | h
  · refine no_strict_of_isolated_row hprev (trimRC I hl) m hm0 hml hJ0 hJw ?_ r hJs
    intro σ j _
    rw [trimRC_mat, if_neg h, ite_self]
  · refine no_strict_of_isolated_col hprev (trimRC I hl) m hm0 hml hJ0 hJw ?_ r hJs
    intro σ i _
    rw [trimRC_mat, if_neg (fun hc => h (coReach_mono_trimR I hl hc))]

/-- The same after normalizing the markers. -/
theorem no_strict_of_dead_state' {n : ℕ} (hprev : NoStrict n) (I : MatrixInterp (n + 1))
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) (m : Fin (n + 2)) (hm0 : m ≠ 0)
    (hml : m ≠ Fin.last (n + 1))
    (hdead : ¬ Reach (normMarkers I) m ∨ ¬ CoReach (normMarkers I) m) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := fun r hs =>
  no_strict_of_dead_state hprev (normMarkers I) (normMarkers_first I h00)
    (normMarkers_weak I hw) m hm0 hml hdead r (normMarkers_strict I hs)

/-- **Dimension 4: a strict rule makes every intermediate state live** (any interpretation
with first entries ≥ 1, triangular or not). -/
theorem dim4_all_live (I : MatrixInterp 4) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hw : I.WeaklyOrients) {r : Rule} (hs : I.StrictlyOrients r) (m : Fin 5) (hm0 : m ≠ 0)
    (hml : m ≠ Fin.last 4) : Reach (normMarkers I) m ∧ CoReach (normMarkers I) m := by
  by_contra h
  rw [not_and_or] at h
  exact no_strict_of_dead_state' noStrict_three I h00 hw m hm0 hml h r hs

/-- **Dimension 4: isolation that keeps weak orientation kills every top-right gap.** -/
theorem dim4_isolated_corner_eq (J : MatrixInterp 4) (h00 : ∀ σ, 1 ≤ J.mat σ 0 0)
    (m : Fin 5) (hm0 : m ≠ 0) (hml : m ≠ Fin.last 4)
    (hw : (isolate J m hml).WeaklyOrients) (r : Rule) :
    (isolate J m hml).eval r.lhs 0 (Fin.last 4) = (isolate J m hml).eval r.rhs 0 (Fin.last 4) :=
  le_antisymm (not_lt.1 fun hs => dim4_no_strict_of_isolate J m hm0 hml h00 hw r hs)
    (hw r 0 (Fin.last 4))

/-- **Triangular dimension 4 from (W) and (S).** Upper triangular, first entries ≥ 1, weakly
orienting; every state with `f_i ≠ t_i ≠ 0` (kinds (A), (C)) dead after normalizing the
markers (the other lane's target); and for every live state with `f_i ≠ t_i = 0` (kind
(B)): (W) isolating it in `normMarkers I` keeps weak orientation, and (S) no top-right rule
gap shrinks. Then no rule is strict. No trimming is needed, by `dim4_all_live`. -/
theorem triangular_dim4_of_WS (I : MatrixInterp 4) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hAC : ∀ i, I.mat .t i i ≠ I.mat .f i i → I.mat .t i i ≠ 0 →
      ¬ Reach (normMarkers I) i ∨ ¬ CoReach (normMarkers I) i)
    (hW : ∀ (i : Fin 5) (hil : i ≠ Fin.last 4), I.mat .t i i ≠ I.mat .f i i →
      I.mat .t i i = 0 → Reach (normMarkers I) i → CoReach (normMarkers I) i →
      (isolate (normMarkers I) i hil).WeaklyOrients)
    (hS : ∀ (i : Fin 5) (hil : i ≠ Fin.last 4), I.mat .t i i ≠ I.mat .f i i →
      I.mat .t i i = 0 → Reach (normMarkers I) i → CoReach (normMarkers I) i →
      ∀ r : Rule,
        (normMarkers I).eval r.lhs 0 (Fin.last 4) - (normMarkers I).eval r.rhs 0 (Fin.last 4) ≤
        (isolate (normMarkers I) i hil).eval r.lhs 0 (Fin.last 4) -
          (isolate (normMarkers I) i hil).eval r.rhs 0 (Fin.last 4)) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  intro r hs
  by_cases hlive : ∃ i, I.mat .t i i ≠ I.mat .f i i ∧ Reach (normMarkers I) i ∧
      CoReach (normMarkers I) i
  · obtain ⟨i, hne, hR, hC⟩ := hlive
    obtain ⟨ef, et, -⟩ := triangular_first_entries_one I hT h00 hw
    have hi0 : i ≠ 0 := by
      rintro rfl; exact hne (by rw [ef, et])
    have hil : i ≠ Fin.last 4 := by
      rintro rfl
      apply hne
      rw [I.bottom_row .t, I.bottom_row .f]
    have ht0 : I.mat .t i i = 0 := by
      by_contra h
      rcases hAC i hne h with h' | h'
      · exact h' hR
      · exact h' hC
    have hJw := hW i hil hne ht0 hR hC
    have hcorner := dim4_isolated_corner_eq (normMarkers I) (normMarkers_first I h00) i hi0
      hil hJw r
    have hgap := hS i hil hne ht0 hR hC r
    have hs' := normMarkers_strict I hs
    unfold MatrixInterp.StrictlyOrients at hs'
    linarith
  · push Not at hlive
    refine triangular_dim4_dead_unequal le_rfl I hT h00 hw ?_ r hs
    intro i hi
    by_cases hR : Reach (normMarkers I) i
    · exact Or.inr (fun hC => hlive i hi hR hC)
    · exact Or.inl hR

/-- **Dimension 4, any interpretation: one isolable state suffices.** If some intermediate
state `i` of `normMarkers I` can be isolated keeping weak orientation (W) without shrinking
any top-right rule gap (S), no rule of `I` is strict. -/
theorem dim4_no_strict_of_WS (I : MatrixInterp 4) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (i : Fin 5) (hi0 : i ≠ 0) (hil : i ≠ Fin.last 4)
    (hW : (isolate (normMarkers I) i hil).WeaklyOrients)
    (hS : ∀ r : Rule,
        (normMarkers I).eval r.lhs 0 (Fin.last 4) - (normMarkers I).eval r.rhs 0 (Fin.last 4) ≤
        (isolate (normMarkers I) i hil).eval r.lhs 0 (Fin.last 4) -
          (isolate (normMarkers I) i hil).eval r.rhs 0 (Fin.last 4)) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  intro r hs
  have hcorner := dim4_isolated_corner_eq (normMarkers I) (normMarkers_first I h00) i hi0
    hil hW r
  have hgap := hS r
  have hs' := normMarkers_strict I hs
  unfold MatrixInterp.StrictlyOrients at hs'
  linarith

/-- **Triangular dimension 4, existential form.** Kinds (A), (C) dead (other lane), and
whenever some state with `f_i ≠ t_i` is live, some intermediate state can be isolated with
(W) and (S). Then no rule is strict. (The universal form `triangular_dim4_of_WS` asks (W)
for every live kind-(B) state; `Counterexample.cxEx_isolate_one_fails` shows (W) can fail
for one live kind-(B) state while it holds for another.) -/
theorem triangular_dim4_of_someWS (I : MatrixInterp 4) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hWS : (∃ i, I.mat .t i i ≠ I.mat .f i i ∧ Reach (normMarkers I) i ∧
        CoReach (normMarkers I) i) →
      ∃ (i : Fin 5) (_ : i ≠ 0) (hil : i ≠ Fin.last 4),
        (isolate (normMarkers I) i hil).WeaklyOrients ∧
        ∀ r : Rule,
          (normMarkers I).eval r.lhs 0 (Fin.last 4) - (normMarkers I).eval r.rhs 0 (Fin.last 4) ≤
          (isolate (normMarkers I) i hil).eval r.lhs 0 (Fin.last 4) -
            (isolate (normMarkers I) i hil).eval r.rhs 0 (Fin.last 4)) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  intro r hs
  by_cases hlive : ∃ i, I.mat .t i i ≠ I.mat .f i i ∧ Reach (normMarkers I) i ∧
      CoReach (normMarkers I) i
  · obtain ⟨i, hi0, hil, hW, hS⟩ := hWS hlive
    exact dim4_no_strict_of_WS I h00 i hi0 hil hW hS r hs
  · push Not at hlive
    refine triangular_dim4_dead_unequal le_rfl I hT h00 hw ?_ r hs
    intro i hi
    by_cases hR : Reach (normMarkers I) i
    · exact Or.inr (fun hC => hlive i hi hR hC)
    · exact Or.inl hR

/-- **Triangular dimension 4 under strictness: state 1 of kind (B) has `f₁ ≤ 1`**
(`dim4_all_live` with `OpusC2.kindB_first_unreachable`). -/
theorem dim4_kindB_one_le (I : MatrixInterp 4) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) {r : Rule} (hs : I.StrictlyOrients r)
    (ht : I.mat .t 1 1 = 0) (h1 : I.mat .d1 1 1 = 0) (h2 : I.mat .d2 1 1 = 0) :
    I.mat .f 1 1 ≤ 1 := by
  by_contra hf
  push Not at hf
  exact LogicUnity.Lanes.OpusC2.kindB_first_unreachable I hT h00 hw 1 rfl (by decide) ht h1 h2 hf
    (dim4_all_live I h00 hw hs 1 (by decide) (by decide)).1

end LogicUnity.Lanes.OpusC4

#print axioms LogicUnity.Lanes.OpusC4.no_strict_of_dead_state
#print axioms LogicUnity.Lanes.OpusC4.no_strict_of_dead_state'
#print axioms LogicUnity.Lanes.OpusC4.dim4_all_live
#print axioms LogicUnity.Lanes.OpusC4.dim4_isolated_corner_eq
#print axioms LogicUnity.Lanes.OpusC4.triangular_dim4_of_WS
#print axioms LogicUnity.Lanes.OpusC4.dim4_no_strict_of_WS
#print axioms LogicUnity.Lanes.OpusC4.triangular_dim4_of_someWS
#print axioms LogicUnity.Lanes.OpusC4.dim4_kindB_one_le
