import LogicUnity.CrossRepo.RnRootsEpsBase

/-!
# The block roots of `ε₁` reach across their blocks (pure R₂)

Lane: Claude, `Roots rows ε₁`.  Draft: `notes/drafts/I1-RN-ROOTS-EPS-draft.md`.
Setting: `presents (· ≤ 2) false rows` alone.

* `walls_of_openWall`, `isoE_of_principal`: an additively principal open wall `X > P` has
  cofinal hard walls with room `P`, hence `[X, X + P] ≅ [ε₀, P]`.
* **`translate`** (translation law inside the reach of a root): for such `X` and
  `P + 1 ≤ x ≤ x'`, if `X` reaches every point below `X + x'`, then
  `X + x ≤ₖ X + x' ↔ x ≤ₖ x'` (`k = 1, 2`).  This is the relative shift
  (`RnSharedExact.relative_shift`) composed with the hard-wall shifts by `1` and `P + 1`.
  The top point `X + x'` itself need not be reached.
* **`eps_one_blocks`**: for every `k ≥ 1`, `ε₁ ≤₁ ε₁·k` and `ε₁·k ≤₁ ε₁·k + c` for all
  `c < ε₁` — the `blk` field of `Roots rows ε₁`.  Induction on `k`, inner induction on `c`:
  `ε₁·(k+1) + c = ε₁ + (ε₁·k + c)` and the translation law reduces the atom to the block `k`.
* `eps_one_reach_omega`: `ε₁ ≤₁ ε₁·ω`.
-/

namespace LogicUnity.CrossRepo.RnRootsEps

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnSharedExact
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e
local notation "wT" => LogicUnity.CrossRepo.RnTopPoint.w

/-! ### 1. Walls, `[X, X+P] ≅ [ε₀, P]`, translation -/

theorem hardWall_succ (hR : presents (· ≤ 2) false rows) {H : Ord} (hH : HardWall rows H) :
    HardWall rows (H + 1) := by
  intro u hu y hy hr
  rcases hu.eq_or_lt with rfl | hlt
  · exact not_rows1_succ hR hy hr
  · exact hH u (Order.lt_add_one_iff.1 hlt) y ((lt_add_one H).trans hy) hr

theorem walls_of_openWall (hR : presents (· ≤ 2) false rows) {X : Ord} (hX : OpenWall rows X)
    (hXap : IsPrincipal (· + ·) X) (hX1 : 1 < X) (hPX : P < X) : RnAnFamily.Walls rows X :=
  fun _ hγ =>
    let ⟨H, h1, h2, h3⟩ := exists_wall hR hX (fun _ ho => hXap ho hX1) hγ
    ⟨H, h1, h3, hXap h2 hPX⟩

theorem isoE_of_principal (hR : presents (· ≤ 2) false rows) {X : Ord} (hX : OpenWall rows X)
    (hXap : IsPrincipal (· + ·) X) (hX1 : 1 < X) (hPX : P < X) :
    IsoBelow rows X eT (wT + eT + 1) :=
  RnAnFamily.isoE_of_walls hR (zero_lt_one.trans hX1) (walls_of_openWall hR hX hXap hX1 hPX)

/-- **Translation law.**  Inside the reach of an additively principal open wall `X > P`,
offsets above `P` behave like the ordinals themselves. -/
theorem translate (hR : presents (· ≤ 2) false rows) {X x x' : Ord} (hX : OpenWall rows X)
    (hXap : IsPrincipal (· + ·) X) (hX1 : 1 < X) (hPX : P < X)
    (hx : P + 1 ≤ x) (hxx' : x ≤ x') (hreach : ∀ z, X ≤ z → z < X + x' → rows 1 X z)
    {k : ℕ} (hk : k = 1 ∨ k = 2) : rows k (X + x) (X + x') ↔ rows k x x' := by
  set w := x - (P + 1) with hw
  set w' := x' - (P + 1) with hw'
  have ex : P + 1 + w = x := offset_eq hx
  have ex' : P + 1 + w' = x' := offset_eq (hx.trans hxx')
  have hww' : w ≤ w' := sub_mono (hx.trans hxx') hxx'
  have hI := relative_shift hR hX (isoE_of_principal hR hX hXap hX1 hPX) (B := w')
    (fun z hz hz' => hreach z hz (by rwa [← ex', ← add_assoc, ← add_assoc]))
  have h1 := hI.row hk hww' (lt_add_one w')
  have hW1 : HardWall rows 1 := by simpa using hardWall_succ hR (hardWall_zero hR)
  have hWP : HardWall rows (P + 1) := hardWall_succ hR (hardWall_P hR)
  have h2 := shift_row hR hW1 hk hww'
  have h3 := shift_row hR hWP hk hww'
  have e1 : X + x = X + P + 1 + w := by rw [← ex, ← add_assoc, ← add_assoc]
  have e2 : X + x' = X + P + 1 + w' := by rw [← ex', ← add_assoc, ← add_assoc]
  rw [e1, e2, h1, h2, ← h3, ex, ex']

/-! ### 2. The blocks of `ε₁` -/

theorem eps_one_isoE (hR : presents (· ≤ 2) false rows) :
    IsoBelow rows (ε_ 1) eT (wT + eT + 1) :=
  isoE_of_principal hR (eps_one_openWall hR) eps_one_principal one_lt_eps_one P_lt_eps_one

theorem eps_mul_succ (E : Ord) (k : ℕ) : E * ((k + 1 : ℕ) : Ord) = E + E * (k : Ord) := by
  rw [show k + 1 = 1 + k from Nat.add_comm k 1, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

theorem eps_mul_succ' (E : Ord) (k : ℕ) : E * ((k + 1 : ℕ) : Ord) = E * (k : Ord) + E := by
  rw [Nat.cast_succ, mul_add_one]

theorem le_eps_mul {k : ℕ} (hk : 1 ≤ k) : ε_ 1 ≤ ε_ 1 * (k : Ord) := by
  have : (1 : Ord) ≤ (k : Ord) := by exact_mod_cast hk
  simpa using mul_le_mul_right this (ε_ 1)

theorem eps_one_lim : ∀ o : Ord, o < ε_ 1 → o + 1 < ε_ 1 := fun _ ho => eps_one_principal ho one_lt_eps_one

/-- **The blocks of `ε₁`.**  For every `k ≥ 1`: `ε₁ ≤₁ ε₁·k`, and `ε₁·k ≤₁ ε₁·k + c` for all
`c < ε₁`. -/
theorem eps_one_blocks (hR : presents (· ≤ 2) false rows) :
    ∀ k : ℕ, 1 ≤ k → rows 1 (ε_ 1) (ε_ 1 * (k : Ord)) ∧
      ∀ c < ε_ 1, rows 1 (ε_ 1 * (k : Ord)) (ε_ 1 * (k : Ord) + c) := by
  intro k hk
  induction k with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [zero_add, Nat.cast_one, mul_one]
      exact ⟨rows_refl hR one_pos (by decide) _, fun c hc => eps_one_reach hR hc⟩
    obtain ⟨hchain, hblk⟩ := ih hk0
    set E := ε_ 1 with hE
    have hfull : rows 1 (E * (k : Ord)) (E * ((k + 1 : ℕ) : Ord)) := by
      rw [eps_mul_succ']
      exact RnUpperWitness.reach_closed_block hR eps_one_lim (epsilon_pos 1) hblk
    have hchain' : rows 1 E (E * ((k + 1 : ℕ) : Ord)) :=
      RnUpperWitness.rows1_trans' hR hchain hfull
    refine ⟨hchain', ?_⟩
    intro c
    induction c using WellFoundedLT.induction with
    | ind c ihc =>
    intro hc
    have hsplit : E * ((k + 1 : ℕ) : Ord) + c = E + (E * (k : Ord) + c) := by
      rw [eps_mul_succ, add_assoc]
    have hreach : ∀ z, E ≤ z → z < E + (E * (k : Ord) + c) → rows 1 E z := by
      intro z hz hz'
      rw [← hsplit] at hz'
      rcases le_or_gt z (E * ((k + 1 : ℕ) : Ord)) with hle | hgt
      · exact RnUpperWitness.rows1_between' hR hz hle hchain'
      · have hd := offset_eq hgt.le
        set d := z - E * ((k + 1 : ℕ) : Ord)
        have hdc : d < c := by
          rw [← hd] at hz'; exact (add_lt_add_iff_left _).1 hz'
        rw [← hd]
        exact RnUpperWitness.rows1_trans' hR hchain' (ihc d hdc (hdc.trans hc))
    have hP1 : P + 1 ≤ E * (k : Ord) :=
      (Order.add_one_le_of_lt P_lt_eps_one).trans (le_eps_mul hk0)
    have key := translate hR (eps_one_openWall hR) eps_one_principal one_lt_eps_one
      P_lt_eps_one hP1 le_self_add hreach (Or.inl rfl)
    rw [eps_mul_succ, add_assoc, key]
    exact hblk c hc

/-- `ε₁ ≤₁ ε₁·ω`. -/
theorem eps_one_reach_omega (hR : presents (· ≤ 2) false rows) :
    rows 1 (ε_ 1) (ε_ 1 * ω) := by
  have hE0 : ε_ 1 ≠ 0 := (epsilon_pos 1).ne'
  refine RnKappaIndex.rows1_closed hR (Ordinal.le_mul_left _ omega0_pos) fun α hα => ?_
  obtain ⟨k, hk⟩ := lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt hE0).1 hα)
  have hlt : α < ε_ 1 * ((k + 1 : ℕ) : Ord) := by
    have := Ordinal.lt_mul_succ_div α hE0
    rwa [hk, Order.succ_eq_add_one, ← Nat.cast_succ] at this
  refine ⟨ε_ 1 * ((k + 1 : ℕ) : Ord), hlt, ?_, (eps_one_blocks hR (k + 1) (by omega)).1⟩
  exact (mul_lt_mul_iff_right₀ (epsilon_pos 1)).2 (natCast_lt_omega0 _)

end LogicUnity.CrossRepo.RnRootsEps

#print axioms LogicUnity.CrossRepo.RnRootsEps.translate
#print axioms LogicUnity.CrossRepo.RnRootsEps.eps_one_blocks
#print axioms LogicUnity.CrossRepo.RnRootsEps.eps_one_reach_omega
