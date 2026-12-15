import LogicUnity.CrossRepo.RnTopPointUnconditionalShift
import LogicUnity.CrossRepo.RnSerialCalibrationEpoch
import LogicUnity.CrossRepo.RnTopPoint
import LogicUnity.CrossRepo.RnFiniteDiagramCap

/-!
# `RnTopPoint` without literature hypotheses

Blueprint: `_Inbox/gemini/logic-unity/processed/2026-12-14-rn-a1-unconditional-calibration-blueprint.md`,
with A-R1033's repair. Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-HARDWALL-draft.md` §3.
Setting: `presents (· ≤ 2) false rows` alone.  `e = ε₀`, `w = ε₀·ω`, `W = w·ω = ε₀·ω²`.

The memo's strong induction on `[W, W + w + e]` is replaced by the general open-wall shift
theorem (`RnTopPointUnconditionalShift.iso_of_zero`): `W` (a limit of the epoch walls) and
`ε₀` are open walls, and their zero atoms agree on `[0, w + e]`:
row one by `rows1_of_limit_walls` (the memo's Ψ map, placing the high part at
`Bw k + ε₀`), row two by `not_rows2_of_pairs_cofinal`.  Hence

* `iso_W_e`: `[W, W + w + e] ≅ [ε₀, ε₀·(ω+1)]` under `W + a ↦ ε₀ + a`;

and every hypothesis of `RnTopPoint` is discharged: `leastPair`, `pairsBelow`, `pairsFrom`,
`rows2_A1_pair` (`W + w <₂ W + w + e`), `rows1_A1_root` (`W ≤₁ W + w + e + 1`),
`rows1_e_P` (`ε₀ ≤₁ ε₀·(ω+1)`), `rows2_w_P`.  The unconditional theorems:
`A1_leastTop_pure` (least top of `A1` is `ε₀·(ω²+ω+1)+1`), `A1_exact_pure`,
`K_leastTop_pure`, `K0_leastTop_pure`, `F_leastTop_pure`, `K0_exact_pure`,
`theoremD_top_law_fails_pure`, `A1_shifted_law_pure`, and the reach bound
`not_rows1_W_succ_succ` (`¬ W ≤₁ W + w + e + 2`).
-/

namespace LogicUnity.CrossRepo.RnTopPointUnconditional

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnCorrespondenceCap
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e
local notation "wT" => LogicUnity.CrossRepo.RnTopPoint.w

/-! ### 1. Ordinal bookkeeping -/

theorem W_eq : wT * ω = ε_ 0 * ω ^ 2 := by
  show ε_ 0 * ω * ω = _
  rw [pow_two, mul_assoc]

theorem e_add_w : eT + wT = wT := by
  show ε_ 0 + ε_ 0 * ω = ε_ 0 * ω
  calc ε_ 0 + ε_ 0 * ω = ε_ 0 * (1 + ω) := by rw [mul_add, mul_one]
    _ = ε_ 0 * ω := by rw [one_add_omega0]

theorem P_eq_we : P = wT + eT := rfl

theorem e_add_we : eT + (wT + eT) = wT + eT := by rw [← add_assoc, e_add_w]

theorem W_pos : 0 < wT * ω := mul_pos RnTopPoint.w_pos omega0_pos

theorem e_add_le_P {c : Ord} (hc : c ≤ wT + eT) : eT + c ≤ P := by
  rw [P_eq_we, ← e_add_we]
  exact (add_le_add_iff_left _).2 hc

theorem e_add_lt_P {c : Ord} (hc : c < wT + eT) : eT + c < P := by
  rw [P_eq_we, ← e_add_we]
  exact (add_lt_add_iff_left _).2 hc

/-- Room for the Ψ map: the high part fits in the next epoch. -/
theorem Bw_room (k : ℕ) {c : Ord} (hc : c ≤ wT + eT + 1) : Bw k + eT + c ≤ wT * ω := by
  have h1 : Bw k + eT + (wT + eT + 1) = Bw (k + 1) + 1 := by
    rw [Bw_succ, P_eq_we]
    simp only [add_assoc]
    rw [← add_assoc eT wT (eT + 1), e_add_w]
  have h2 : Bw (k + 1) + 1 ≤ wT * ω := by
    rw [W_eq]
    exact Order.add_one_le_of_lt (Bw_lt_top (k + 1))
  exact ((add_le_add_iff_left _).2 hc).trans (h1.le.trans h2)

/-! ### 2. The two open walls and their zero atoms -/

theorem openWall_W (hR : presents (· ≤ 2) false rows) : OpenWall rows (wT * ω) := by
  intro u hu y hy h
  rw [W_eq] at hu hy
  exact (not_lt.2 (source_ge_of_rows1 hR h hy)) hu

theorem e_le_P : eT ≤ P := by
  rw [P_eq_we]
  exact (le_of_lt RnTopPoint.e_lt_w).trans le_self_add

theorem openWall_e (hR : presents (· ≤ 2) false rows) : OpenWall rows eT := by
  intro u hu y hy h
  rcases le_or_gt y P with hyP | hyP
  · have h' := (agree_P hR hyP).1 h
    have h0 : ε_ 0 * (((0 : ℕ) : Ord) + 1) = ε_ 0 := by simp
    obtain ⟨j, hj, rfl⟩ := (RnFirstPairWitness.cross_mul 0 u (by rw [h0]; exact hu) y
      (by rw [h0]; exact hy)).1 h'
    have : ε_ 0 ≤ ε_ 0 * (j : Ord) := by
      simpa using mul_le_mul_right (show (1 : Ord) ≤ j by exact_mod_cast hj) (ε_ 0)
    exact (not_lt.2 this) hu
  · exact hardWall_P hR u (hu.le.trans e_le_P) y hyP h

theorem rows1_e (hR : presents (· ≤ 2) false rows) {c : Ord} (hc : c ≤ wT + eT) :
    rows 1 eT (eT + c) :=
  (agree_P hR (e_add_le_P hc)).2 (RnFirstPairWitness.epsilon_reaches le_self_add)

/-- Every proper pair has source at least `ε₀·ω` and target at least `ε₀·(ω+1)`. -/
theorem leastPair (hR : presents (· ≤ 2) false rows) : RnTopPoint.LeastPair rows := by
  intro p q hpq h
  refine ⟨?_, pairTargets_P hR p q hpq h⟩
  have := RnFirstPairMinima.firstSource_le hpq h
  rwa [RnFirstPairWitness.firstSource_eq_epsilon_mul_omega hR] at this

theorem not_rows2_e (hR : presents (· ≤ 2) false rows) {c : Ord} (hc : 0 < c) :
    ¬ rows 2 eT (eT + c) := fun h =>
  (not_le.2 RnTopPoint.e_lt_w) (leastPair hR _ _ (lt_add_pos _ hc) h).1

/-- No proper pair `(W + a, W + c')` with `c' < w + e`, given the isomorphism below. -/
theorem no_pair_above_W (hR : presents (· ≤ 2) false rows) {c : Ord} (hcB : c ≤ wT + eT)
    (hI : IsoBelow rows (wT * ω) eT c) {p q : Ord} (hp : wT * ω ≤ p) (hpq : p < q)
    (hq : q < wT * ω + c) : ¬ rows 2 p q := by
  intro h
  have ep : wT * ω + (p - wT * ω) = p := Ordinal.add_sub_cancel_of_le hp
  have eq : wT * ω + (q - wT * ω) = q := Ordinal.add_sub_cancel_of_le (hp.trans hpq.le)
  have hlt : p - wT * ω < q - wT * ω := by
    rw [← add_lt_add_iff_left (wT * ω), ep, eq]; exact hpq
  have hc' : q - wT * ω < c := sub_lt_of_lt_add' (hp.trans hpq.le) hq
  have h2 := (hI.row (Or.inr rfl) hlt.le hc').1 (by rw [ep, eq]; exact h)
  have hP := pairTargets_P hR _ _ ((add_lt_add_iff_left eT).2 hlt) h2
  exact (not_le.2 (e_add_lt_P (hc'.trans_le hcB))) hP

theorem not_rows2_W (hR : presents (· ≤ 2) false rows) {c : Ord} (hc0 : 0 < c)
    (hcB : c ≤ wT + eT) (hI : IsoBelow rows (wT * ω) eT c) :
    ¬ rows 2 (wT * ω) (wT * ω + c) := by
  refine not_rows2_of_pairs_cofinal hR (lt_add_pos _ hc0) ?_ ?_
  · intro x hx
    rw [W_eq] at hx
    obtain ⟨k, hk⟩ := exists_Bw_above hx
    refine ⟨Bw k + ε_ 0 * ω, Bw (k + 1), hk.trans_le le_self_add, Bw_A_lt k, ?_, pair_Bw hR k⟩
    rw [W_eq]
    exact Bw_lt_top (k + 1)
  · intro p q hp hpq hq
    exact no_pair_above_W hR hcB hI hp.le hpq hq

theorem walls_W {c : Ord} (hc : c ≤ wT + eT + 1) (hR : presents (· ≤ 2) false rows) :
    ∀ γ < wT * ω, ∃ H, γ < H ∧ HardWall rows H ∧ H + eT + c ≤ wT * ω := by
  intro γ hγ
  rw [W_eq] at hγ
  obtain ⟨k, hk⟩ := exists_Bw_above hγ
  exact ⟨Bw k, hk, hardWall_Bw hR k, Bw_room k hc⟩

theorem zero_atoms (hR : presents (· ≤ 2) false rows) :
    ∀ c ≤ wT + eT, IsoBelow rows (wT * ω) eT c →
      (rows 1 (wT * ω) (wT * ω + c) ↔ rows 1 eT (eT + c)) ∧
        (rows 2 (wT * ω) (wT * ω + c) ↔ rows 2 eT (eT + c)) := by
  intro c hc hI
  refine ⟨iff_of_true (rows1_of_limit_walls hR RnTopPoint.e_pos W_pos
      (walls_W (hc.trans le_self_add) hR) hI)
      (rows1_e hR hc), ?_⟩
  rcases eq_zero_or_pos c with rfl | hc0
  · simp only [add_zero]
    exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
  · exact iff_of_false (not_rows2_W hR hc0 hc hI) (not_rows2_e hR hc0)

/-- **`[W, W + w + e] ≅ [ε₀, ε₀·(ω+1)]`** under `W + a ↦ ε₀ + a`, rows one and two. -/
theorem iso_W_e (hR : presents (· ≤ 2) false rows) :
    IsoBelow rows (wT * ω) eT (wT + eT + 1) :=
  iso_of_zero hR (openWall_W hR) (openWall_e hR) (zero_atoms hR)

/-! ### 3. The hypotheses of `RnTopPoint` -/

theorem pairsFrom (hR : presents (· ≤ 2) false rows) : RnTopPoint.PairsFrom rows := by
  intro p q hp hpq h
  by_contra hq
  have hq' : q < wT * ω + (wT + eT) := by
    rw [← add_assoc]; exact not_le.1 hq
  exact no_pair_above_W hR le_rfl (fun a c hac hc => iso_W_e hR a c hac
    (hc.trans (Order.lt_add_one_iff.2 le_rfl))) hp hpq hq' h

theorem pairsBelow (hR : presents (· ≤ 2) false rows) : RnTopPoint.PairsBelow rows := by
  intro p q hpq hq h
  rw [W_eq] at hq
  obtain ⟨k, rfl, rfl⟩ := pair_classification hR hpq h hq
  refine ⟨k, ?_, ?_⟩
  · rw [A_eq]
    show _ = ε_ 0 * ω * _
    rw [mul_assoc]
  · rw [Bw_succ, P_eq_we, ← add_assoc, A_eq]
    show _ = ε_ 0 * ω * _ + _
    rw [mul_assoc]

theorem rows2_w_P (hR : presents (· ≤ 2) false rows) : rows 2 wT (wT + eT) :=
  RnFirstPairWitness.firstPair_witness_of_presents' hR

theorem rows1_e_P (hR : presents (· ≤ 2) false rows) : rows 1 eT (wT + eT) := by
  have := rows1_e hR (le_refl (wT + eT))
  rwa [e_add_we] at this

/-- **The translated pair** `ε₀·(ω²+ω) <₂ ε₀·(ω²+ω+1)`. -/
theorem rows2_A1_pair (hR : presents (· ≤ 2) false rows) :
    rows 2 (wT * ω + wT) (wT * ω + wT + eT) := by
  have h := (iso_W_e hR).row (Or.inr rfl) (show wT ≤ wT + eT from le_self_add)
    (Order.lt_add_one_iff.2 le_rfl)
  rw [add_assoc]
  refine h.2 ?_
  rw [e_add_w, e_add_we]
  exact rows2_w_P hR

/-- **The root reach** `ε₀·ω² ≤₁ ε₀·(ω²+ω+1)+1`. -/
theorem rows1_A1_root (hR : presents (· ≤ 2) false rows) :
    rows 1 (wT * ω) (wT * ω + wT + eT + 1) := by
  have h := rows1_of_limit_walls hR RnTopPoint.e_pos W_pos (walls_W le_rfl hR) (iso_W_e hR)
  simpa only [add_assoc] using h

theorem W_lt_Ww : wT * ω < wT * ω + wT := lt_add_pos _ RnTopPoint.w_pos

/-! ### 4. Unconditional `RnTopPoint` -/

/-- **Least top of `A1`** (image of `p_ep·N(3)`) is `ε₀·(ω²+ω+1)+1`, unconditionally. -/
theorem A1_leastTop_pure (hR : presents (· ≤ 2) false rows) :
    leastVal rows RnTopPoint.A1 ⟨3, by decide⟩ = wT * ω + wT + eT + 1 :=
  RnTopPoint.A1_leastTop hR (by decide) (by decide) (pairsBelow hR) (pairsFrom hR) W_lt_Ww
    (rows1_A1_root hR) (rows2_A1_pair hR)

theorem A1_exact_pure (hR : presents (· ≤ 2) false rows) :
    ¬ rows 1 (wT * ω + wT) (wT * ω + wT + eT + 1) ∧
      ¬ rows 1 (wT * ω + wT + eT) (wT * ω + wT + eT + 1) :=
  RnTopPoint.A1_exact hR (by decide) (by decide) (pairsFrom hR) (rows2_A1_pair hR)

theorem K_leastTop_pure (hR : presents (· ≤ 2) false rows) :
    leastVal rows RnTopPoint.K ⟨2, by decide⟩ = wT + eT :=
  RnTopPoint.K_leastTop (leastPair hR) (rows1_e_P hR) (rows2_w_P hR)

theorem K0_leastTop_pure (hR : presents (· ≤ 2) false rows) :
    leastVal rows RnTopPoint.K0 ⟨3, by decide⟩ = wT + eT + 1 :=
  RnTopPoint.K0_leastTop (leastPair hR) (rows1_e_P hR) (rows2_w_P hR)

theorem F_leastTop_pure (hR : presents (· ≤ 2) false rows) :
    leastVal rows RnTopPoint.F ⟨2, by decide⟩ = wT + eT + 1 :=
  RnTopPoint.F_leastTop (leastPair hR) (rows2_w_P hR)

theorem K0_exact_pure (hR : presents (· ≤ 2) false rows) :
    ¬ rows 1 eT (wT + eT + 1) ∧ ¬ rows 1 wT (wT + eT + 1) ∧ ¬ rows 1 (wT + eT) (wT + eT + 1) :=
  RnTopPoint.K0_exact hR (by decide) (by decide) (leastPair hR) (rows2_w_P hR)

theorem theoremD_top_law_fails_pure (hR : presents (· ≤ 2) false rows) :
    (ω : Ord) ^ (eT + 1) + leastVal rows RnTopPoint.F ⟨2, by decide⟩ <
      leastVal rows RnTopPoint.A1 ⟨3, by decide⟩ :=
  RnTopPoint.theoremD_top_law_fails hR (by decide) (by decide) (leastPair hR) (pairsBelow hR)
    (pairsFrom hR) (rows2_w_P hR) W_lt_Ww (rows1_A1_root hR) (rows2_A1_pair hR)

theorem A1_shifted_law_pure (hR : presents (· ≤ 2) false rows) :
    (ω : Ord) ^ (eT + 2) + leastVal rows RnTopPoint.F ⟨2, by decide⟩ =
      leastVal rows RnTopPoint.A1 ⟨3, by decide⟩ :=
  RnTopPoint.A1_shifted_law hR (by decide) (by decide) (leastPair hR) (pairsBelow hR)
    (pairsFrom hR) (rows2_w_P hR) W_lt_Ww (rows1_A1_root hR) (rows2_A1_pair hR)

/-! ### 5. The row-one reach of `W` stops at `W + w + e + 1` -/

/-- `∃ r < c < b < t` with `r ≤₁ t` and `c <₂ b`. -/
def a1Matrix : Matrix :=
  .conj (.conj (.conj (.neg (.le 1 0)) (.neg (.le 2 1))) (.neg (.le 3 2)))
    (.conj (.row 1 0 3) (.row 2 1 2))

theorem not_rows1_W_succ_succ (hR : presents (· ≤ 2) false rows) :
    ¬ rows 1 (wT * ω) (wT * ω + wT + eT + 2) := by
  intro h
  let W := wT * ω
  let t : Fin 4 → Ord := ![W, W + wT, W + wT + eT, W + wT + eT + 1]
  have hs : a1Matrix.inScope (4 + 0) := by
    simp [a1Matrix, OriginalProblems.Patterns.Matrix.inScope]
  have htop : W + wT + eT + 1 < W + wT + eT + 2 :=
    (add_lt_add_iff_left _).2 (by norm_num)
  have hlt1 : W < W + wT := W_lt_Ww
  have hlt2 : W + wT < W + wT + eT := lt_add_pos _ RnTopPoint.e_pos
  have hlt3 : W + wT + eT < W + wT + eT + 1 := Order.lt_add_one_iff.2 le_rfl
  have hreal : RnFiniteDiagramCap.RealizedBelow rows (· ≤ 2) false 4 a1Matrix (fun _ => 0)
      (W + wT + eT + 2) := by
    refine ⟨t, fun i => ?_, ?_⟩
    · fin_cases i
      · exact ((hlt1.trans hlt2).trans hlt3).trans htop
      · exact (hlt2.trans hlt3).trans htop
      · exact hlt3.trans htop
      · exact htop
    · simp only [a1Matrix, OriginalProblems.Patterns.Matrix.eval, RnFiniteDiagramCap.assign]
      simp [t, not_le.2 hlt1, not_le.2 hlt2, not_le.2 hlt3]
      exact ⟨rows1_A1_root hR, rows2_A1_pair hR⟩
  obtain ⟨f, hlo, hf⟩ := (RnFiniteDiagramCap.finite_diagram_iff hR one_pos (by decide) h 4 0
    a1Matrix hs (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero _))).2 hreal
  simp only [a1Matrix, OriginalProblems.Patterns.Matrix.eval, RnFiniteDiagramCap.assign] at hf
  simp at hf
  obtain ⟨⟨⟨h10, h21⟩, h32⟩, h03, h12⟩ := hf
  have hroot := RnTopPoint.root_ge hR (by decide) (by decide) (pairsBelow hR) h03 h10.le h21 h32 h12
  exact (not_le.2 (hlo 0)) hroot

end LogicUnity.CrossRepo.RnTopPointUnconditional
