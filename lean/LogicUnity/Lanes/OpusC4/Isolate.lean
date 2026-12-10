import LogicUnity.TrackC.ProofsDim3General
import LogicUnity.TrackC.ProofsTriangular4
import LogicUnity.Lanes.OpusC.DeadTrim

/-!
# LogicUnity.Lanes.OpusC4.Isolate

Isolation of a state (conjecture LU-C-C5, lane `lanes/opus/C-isolate`).

* `isolate I m` zeroes the row and the column of the intermediate state `m`.
* `no_strict_of_isolate` — if the isolated interpretation still orients weakly and keeps a
  strict rule, the restriction theorem of C-R13 (`no_strict_of_isolated_col`) removes `m`,
  so a result in dimension `n` excludes it.
* `triangular_dim4_of_isolation` — the combination for triangular dimension 4: if every
  unequal state with `t_i ≠ 0` (kinds (A), (C)) is dead after normalizing the markers, and
  LU-C-C5 holds for the live states with `t_i = 0` (kind (B)), then no rule is strict.
  Both are hypotheses here; the first is the other lane's target, the second is the
  conjecture of this lane.
-/

namespace LogicUnity.Lanes.OpusC4

open LogicUnity.TrackC LogicUnity.Lanes.OpusC

variable {d : ℕ}

/-- Zero the row and the column of the state `m` (not the last state). -/
noncomputable def isolate (I : MatrixInterp d) (m : Fin (d + 1)) (hml : m ≠ Fin.last d) :
    MatrixInterp d where
  mat σ a b := if a = m ∨ b = m then 0 else I.mat σ a b
  nonneg σ a b := by
    split_ifs
    · exact le_refl 0
    · exact I.nonneg σ a b
  bottom_row σ j := by
    by_cases hj : j = m
    · subst hj
      rw [if_pos (Or.inr rfl), if_neg hml]
    · rw [if_neg (by rintro (h | h); exacts [hml h.symm, hj h])]
      exact I.bottom_row σ j

theorem isolate_mat (I : MatrixInterp d) (m : Fin (d + 1)) (hml : m ≠ Fin.last d) (σ : Sym)
    (a b : Fin (d + 1)) :
    (isolate I m hml).mat σ a b = if a = m ∨ b = m then 0 else I.mat σ a b := rfl

theorem isolate_col (I : MatrixInterp d) (m : Fin (d + 1)) (hml : m ≠ Fin.last d) (σ : Sym)
    (a : Fin (d + 1)) : (isolate I m hml).mat σ a m = 0 := by
  rw [isolate_mat, if_pos (Or.inr rfl)]

theorem isolate_first (I : MatrixInterp d) (m : Fin (d + 1)) (hml : m ≠ Fin.last d)
    (hm0 : m ≠ 0) (σ : Sym) : (isolate I m hml).mat σ 0 0 = I.mat σ 0 0 := by
  rw [isolate_mat, if_neg (by rintro (h | h) <;> exact hm0 h.symm)]

theorem isolate_triangular (I : MatrixInterp d) (m : Fin (d + 1)) (hml : m ≠ Fin.last d)
    (hT : I.IsUpperTriangular) : (isolate I m hml).IsUpperTriangular := by
  intro σ a b hba
  rw [isolate_mat]
  split_ifs
  · rfl
  · exact hT σ a b hba

/-- **Isolation suffices.** If removing the row and column of an intermediate state keeps
weak orientation and a strict rule, a result in the dimension below excludes the strict
rule. -/
theorem no_strict_of_isolate {n : ℕ} (hprev : NoStrict n) (I : MatrixInterp (n + 1))
    (m : Fin (n + 2)) (hm0 : m ≠ 0) (hml : m ≠ Fin.last (n + 1))
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : (isolate I m hml).WeaklyOrients) (r : Rule)
    (hs : (isolate I m hml).StrictlyOrients r) : False :=
  no_strict_of_isolated_col hprev (isolate I m hml) m hm0 hml
    (fun σ => by rw [isolate_first I m hml hm0]; exact h00 σ) hw
    (fun σ a _ => isolate_col I m hml σ a) r hs

/-- Dimension 4. -/
theorem dim4_no_strict_of_isolate (I : MatrixInterp 4) (m : Fin 5) (hm0 : m ≠ 0)
    (hml : m ≠ Fin.last 4) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hw : (isolate I m hml).WeaklyOrients) (r : Rule)
    (hs : (isolate I m hml).StrictlyOrients r) : False :=
  no_strict_of_isolate noStrict_three I m hm0 hml h00 hw r hs

/-! ### The trimmed interpretation keeps the first entries -/

theorem trimRC_first (I : MatrixInterp d) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) {r : Rule}
    (hs : I.StrictlyOrients r) (σ : Sym) :
    1 ≤ (trimRC I (reach_last_of_strict I hs)).mat σ 0 0 := by
  have hl := reach_last_of_strict I hs
  have hc0 : CoReach (trimR I hl) 0 := by
    refine coReach_zero_of_strict (trimR I hl) (r := r) ?_
    unfold MatrixInterp.StrictlyOrients
    rw [trimR_eval_first, trimR_eval_first]; exact hs
  rw [trimRC_mat, if_pos hc0, if_pos (reach_zero I)]
  exact h00 σ

/-- The statement LU-C-C5 for one interpretation, one strict rule and one state `i`:
after the markers are normalized and the dead states trimmed (`OpusC.trimRC`), zeroing the
row and column of `i` keeps weak orientation and the strict rule. -/
def IsolationHolds (I : MatrixInterp d) (r : Rule) (hs : I.StrictlyOrients r)
    (i : Fin (d + 1)) (hil : i ≠ Fin.last d) : Prop :=
  (isolate (trimRC (normMarkers I) (reach_last_of_strict _ (normMarkers_strict I hs))) i hil).WeaklyOrients ∧
  (isolate (trimRC (normMarkers I) (reach_last_of_strict _ (normMarkers_strict I hs))) i hil).StrictlyOrients r

/-- **Triangular dimension 4 from isolation.** Upper triangular, first entries ≥ 1, weakly
orienting. Suppose (hAC) every state with `f_i ≠ t_i` and `t_i ≠ 0` — kinds (A) and (C) of
`OpusC.unequal_diag_cases` — is dead after normalizing the markers, and (hB, LU-C-C5) for
every strict rule and every live state with `f_i ≠ t_i = 0` — kind (B), by
`OpusC2.kindB_of_t_zero` — the trimmed interpretation with that state isolated still orients
weakly and strictly. Then no rule is strict. -/
theorem triangular_dim4_of_isolation (I : MatrixInterp 4) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hAC : ∀ i, I.mat .t i i ≠ I.mat .f i i → I.mat .t i i ≠ 0 →
      ¬ Reach (normMarkers I) i ∨ ¬ CoReach (normMarkers I) i)
    (hB : ∀ (r : Rule) (hs : I.StrictlyOrients r) (i : Fin 5) (hil : i ≠ Fin.last 4),
      I.mat .t i i ≠ I.mat .f i i → I.mat .t i i = 0 →
      Reach (normMarkers I) i → CoReach (normMarkers I) i → IsolationHolds I r hs i hil) :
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
    obtain ⟨hwJ, hsJ⟩ := hB r hs i hil hne ht0 hR hC
    exact dim4_no_strict_of_isolate _ i hi0 hil
      (trimRC_first (normMarkers I) (normMarkers_first I h00) (normMarkers_strict I hs))
      hwJ r hsJ
  · push Not at hlive
    refine triangular_dim4_dead_unequal le_rfl I hT h00 hw ?_ r hs
    intro i hi
    by_cases hR : Reach (normMarkers I) i
    · exact Or.inr (fun hC => hlive i hi hR hC)
    · exact Or.inl hR

end LogicUnity.Lanes.OpusC4

#print axioms LogicUnity.Lanes.OpusC4.isolate
#print axioms LogicUnity.Lanes.OpusC4.no_strict_of_isolate
#print axioms LogicUnity.Lanes.OpusC4.dim4_no_strict_of_isolate
#print axioms LogicUnity.Lanes.OpusC4.trimRC_first
#print axioms LogicUnity.Lanes.OpusC4.triangular_dim4_of_isolation
