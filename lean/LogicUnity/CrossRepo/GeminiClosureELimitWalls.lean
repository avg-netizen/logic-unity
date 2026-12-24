import LogicUnity.CrossRepo.RoadClosureEWalls
import LogicUnity.CrossRepo.JointPinsEps0ShiftPinning
import LogicUnity.CrossRepo.JointPinsLowerCutAlgebra

/-!
# CLOSURE on E: Limits of Walls, Finite Multiples `l_n = ε₀ · ω² · n`, and Breakdown at `l_ω = ε₀ · ω³`

Advances Row 5 (`CLOSURE on E`, `S_E = C_E`) of `BLOCKED-OPUS56.md` beyond the first limit of walls
`l₁ = (ε₀ · ω + 3) · ω = ε₀ · ω²`:

1. **General `ClosedUnderD L` Transfer Theorem (Section 1):**
   For *any* ordinal `L > 0` such that `∀ e < L, ∃ w, e ≤ w ∧ Wall w ∧ w + 1 + D < L` (where
   `D := ε₀ · ω + 3`):
   - `E_L_iff_eps0`: exact equivalence `E m (L + a) (L + b) ↔ E m (ε₀ + a) (ε₀ + b)` for
     `0 < b m ≤ ε₀ · ω + 2`.
   - `E_L_drop_pin`: pin-dropping for rows with roof in `(L, L + ε₀ · ω + 2]` and `< L` fixed pins.
   - `reach_L_add_D : Reach L (L + D)` and `shiftRow_L`.
   - `not_guard_between_L`, `not_hardWallE_between_L`, `not_wall_between_L` for all `t ∈ [L, L + D)`.
   - `no_move_across_L`: no row with roof `> L` moves an interior entry `≤ L` into `(L, L + D]`.

2. **All Finite Multiples `l_n = ε₀ · ω² · n` (`n ≥ 1`) and All Walls Below `ε₀ · ω³` (Section 2):**
   - `wall_W1 : Wall (l₁ + D)` unconditionally in ZFC (via `ClosedUnderD l₁`).
   - Letting `W₁ := l₁ + D` and `D₁ := W₁ + 1 = ε₀ · ω² + ε₀ · ω + 4`:
     - `wall_D1_mul_add : Wall (D₁ · n + r) ↔ Wall r` for all `n : ℕ` and `r : O`
       (complete classification of all walls below `l_ω := D₁ · ω = ε₀ · ω³`).
     - `D₁ · n + l₁ = l₁ · (n + 1) = ε₀ · ω² · (n + 1)` (`D1_mul_add_l1`).
     - `wall_l1_mul_succ_add_D : Wall (l₁ · (n + 1) + D)` and
       `wall_l1_mul_succ_add_D_add : Wall (l₁ · (n + 1) + D + 1 + q) ↔ Wall q` for all `n : ℕ`.

3. **Breakdown of the `+ D` Wall-Step Law at the First Limit of Limits of Walls `l_ω = ε₀ · ω³` (Section 3):**
   - `ClosedUnderD l_ω` holds (`closedUnderD_lOm`).
   - At roof `D`, rows above `l_ω` transfer down to `l₁` (`E_lOm_to_l1_at_D`, `E_lOm_cons_to_l1_at_D`).
   - Consequently, **`reach_lOm_add_D_succ : Reach l_ω (l_ω + D + 1)`** holds unconditionally in ZFC!
   - Therefore **`not_guard_lOm_add_D : ¬ Guard (l_ω + D) (l_ω + D)`**,
     **`not_hardWallE_lOm_add_D : ¬ HardWallE (l_ω + D)`**, and
     **`not_wall_lOm_add_D : ¬ Wall (l_ω + D)`** (and similarly for every `t ∈ [l_ω, l_ω + D]`).
-/

namespace LogicUnity.CrossRepo.GeminiClosureELimitWalls

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsCoreHardWalls
  (HardWallE reach_refl reach_trans reach_le)
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration (eps0 omegaTower omegaTower_lt_eps0
  omegaTower_strictMono omega_opow_eps0)
open LogicUnity.CrossRepo.JointPinsEps0StageOneClosure
  (pinnedDownIn_eps0 exists_isominimal_below E_of_reach_between)
open LogicUnity.CrossRepo.JointPinsEps0MulOmega
  (eps0_pos eps0_ne_zero lt_eps0_mul_omega_iff eps0_mul_add_lt_iff eps0_mul_add_le_iff
   eps0_mul_nat_lt_eps0_mul_omega eps0_mul_nat_add_lt_eps0_mul_omega
   ReachSpec reachSpec_iff reach_lt_eps0_mul_omega_iff reach_eps0_mul_of_le
   E_succ_lt_eps0_mul_omega_iff reach_eps0_mul_omega reach_eps0_to_eps0_mul_omega
   E_eq_below_top_of_le_eps0_mul_omega reach_eps0_mul_omega_iff E_succ_eps0_mul_omega_iff)
open LogicUnity.CrossRepo.JointPinsEps0ShiftPinning
  (shiftRow_eps0_mul_omega shiftDemand_pointwiseLeast
   reach_eps0_mul_omega_add_two reach_eps0_to_eps0_mul_omega_add_two
   E_eq_of_y_le_eps0_mul_omega eps0_mul_omega_lt_y_of_proper_move)
open LogicUnity.CrossRepo.JointPinsOpusMovingRow (shiftRow shiftDemand row_of_realizes_shift)
open LogicUnity.CrossRepo.JointPinsLowerCutAlgebra
  (E_raise_prefix_eq_of_lowerCut lowerCut_eps0_mul_omega_add_two_succ)
open LogicUnity.CrossRepo.RoadELeast
open LogicUnity.CrossRepo.RoadClosureETwoPins
open LogicUnity.CrossRepo.RoadClosureEWalls
open scoped Ordinal

set_option linter.unusedSectionVars false

abbrev O := Ordinal.{0}

/-! ### Section 0: Notation and Ordinal Arithmetic -/

noncomputable def D : O := eps0 * ω + 3
noncomputable def l1 : O := D * ω
noncomputable def W1 : O := l1 + D
noncomputable def D1 : O := W1 + 1
noncomputable def lOm : O := D1 * ω

lemma add_two_eq (a : O) : a + 2 = (a + 1) + 1 := by rw [add_assoc]; norm_num
lemma add_three_eq (a : O) : a + 3 = (a + 2) + 1 := by rw [add_assoc]; norm_num

lemma ord_sub_pos {a b : O} (h : a < b) : 0 < b - a := by
  rw [← add_lt_add_iff_left a, add_zero, Ordinal.add_sub_cancel_of_le h.le]
  exact h

lemma D_eq : D = eps0 * ω + 2 + 1 := by simp only [D, add_three_eq]

lemma D_pos : (0 : O) < D := by
  rw [D_eq]; exact Order.lt_add_one_iff.mpr zero_le

lemma D_ne_zero : D ≠ 0 := D_pos.ne'

lemma eps0_mul_omega_pos : (0 : O) < eps0 * ω :=
  mul_pos eps0_pos Ordinal.omega0_pos

lemma eps0_add_eps0_mul_omega : eps0 + eps0 * ω = eps0 * ω := by
  calc eps0 + eps0 * ω = eps0 * 1 + eps0 * ω := by rw [mul_one]
    _ = eps0 * (1 + ω) := (mul_add eps0 1 ω).symm
    _ = eps0 * ω := by rw [Ordinal.one_add_omega0]

lemma eps0_add_le_eps0_mul_omega_add_two {r : O} (hr : r ≤ eps0 * ω + 2) :
    eps0 + r ≤ eps0 * ω + 2 := by
  calc eps0 + r ≤ eps0 + (eps0 * ω + 2) := add_le_add_right hr eps0
    _ = (eps0 + eps0 * ω) + 2 := (add_assoc _ _ _).symm
    _ = eps0 * ω + 2 := by rw [eps0_add_eps0_mul_omega]

lemma eps0_add_lt_D {r : O} (hr : r ≤ eps0 * ω + 2) : eps0 + r < D := by
  rw [D_eq]
  exact Order.lt_add_one_iff.mpr (eps0_add_le_eps0_mul_omega_add_two hr)

lemma l1_pos : (0 : O) < l1 := mul_pos D_pos Ordinal.omega0_pos

lemma D_mul_nat_lt_l1 (n : ℕ) : D * (n : O) < l1 :=
  (Ordinal.isNormal_mul_right D_pos).strictMono (Ordinal.natCast_lt_omega0 n)

lemma D_mul_succ (n : ℕ) : D * ((n + 1 : ℕ) : O) = D * (n : O) + D := by
  push_cast; rw [mul_add, mul_one]

lemma lt_l1_iff {α : O} : α < l1 ↔ ∃ n : ℕ, α < D * (n : O) := by
  constructor
  · intro h
    have hdiv : α / D < ω := (Ordinal.lt_mul_iff_div_lt D_ne_zero).mp h
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hdiv
    refine ⟨n + 1, ?_⟩
    have hlt : α < D * (α / D + 1) := by
      rw [mul_add, mul_one]
      exact (Ordinal.div_add_mod α D).symm.trans_lt
        (add_lt_add_right (Ordinal.mod_lt α D_ne_zero) _)
    rwa [hn, ← Nat.cast_add_one] at hlt
  · rintro ⟨n, hn⟩
    exact hn.trans (D_mul_nat_lt_l1 n)

lemma D1_pos : (0 : O) < D1 := Order.lt_add_one_iff.mpr zero_le
lemma D1_ne_zero : D1 ≠ 0 := D1_pos.ne'
lemma lOm_pos : (0 : O) < lOm := mul_pos D1_pos Ordinal.omega0_pos

lemma D1_mul_succ (n : ℕ) : D1 * ((n + 1 : ℕ) : O) = D1 * (n : O) + D1 := by
  push_cast; rw [mul_add, mul_one]

lemma D1_mul_nat_lt_lOm (n : ℕ) : D1 * (n : O) < lOm :=
  (Ordinal.isNormal_mul_right D1_pos).strictMono (Ordinal.natCast_lt_omega0 n)

lemma lt_lOm_iff {α : O} : α < lOm ↔ ∃ n : ℕ, α < D1 * (n : O) := by
  constructor
  · intro h
    have hdiv : α / D1 < ω := (Ordinal.lt_mul_iff_div_lt D1_ne_zero).mp h
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hdiv
    refine ⟨n + 1, ?_⟩
    have hlt : α < D1 * (α / D1 + 1) := by
      rw [mul_add, mul_one]
      exact (Ordinal.div_add_mod α D1).symm.trans_lt
        (add_lt_add_right (Ordinal.mod_lt α D1_ne_zero) _)
    rwa [hn, ← Nat.cast_add_one] at hlt
  · rintro ⟨n, hn⟩
    exact hn.trans (D1_mul_nat_lt_lOm n)

lemma two_mul_omega0 : (2 : O) * ω = ω := by
  have h1 : ω ≤ (2 : O) * ω := by
    calc ω = 1 * ω := (one_mul ω).symm
      _ ≤ (2 : O) * ω := mul_le_mul_left (by norm_num) ω
  have h2 : (2 : O) * ω ≤ ω := by
    calc (2 : O) * ω = (2 : O) * ⨆ n : ℕ, (n : O) := by rw [Ordinal.iSup_natCast]
      _ = ⨆ n : ℕ, (2 : O) * (n : O) := Ordinal.mul_iSup _ _
      _ ≤ ω := Ordinal.iSup_le fun n => by
          have : (2 : O) * (n : O) = ((2 * n : ℕ) : O) := by push_cast; rfl
          rw [this]
          exact (Ordinal.natCast_lt_omega0 (2 * n)).le
  exact le_antisymm h2 h1

lemma two_add_omega0 : (2 : O) + ω = ω := by
  calc (2 : O) + ω = (1 + 1) + ω := by rw [show (2 : O) = 1 + 1 by norm_num]
    _ = 1 + (1 + ω) := add_assoc _ _ _
    _ = ω := by rw [Ordinal.one_add_omega0, Ordinal.one_add_omega0]

lemma l1_eq_eps0_mul_omega_sq : l1 = eps0 * (ω ^ (2 : O)) := by
  have hsq : (ω : O) ^ (2 : O) = ω * ω := by
    rw [show (2 : O) = 1 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
  rw [hsq, ← mul_assoc]
  have hlo : eps0 * ω ≤ D := le_self_add
  have hhi : D ≤ eps0 * ω * 2 := by
    calc D = eps0 * ω + 3 := rfl
      _ ≤ eps0 * ω + eps0 * ω := add_le_add_right
        ((show (3 : O) < ω by exact_mod_cast Ordinal.natCast_lt_omega0 3).le.trans
          (by calc ω = 1 * ω := (one_mul ω).symm
                _ ≤ eps0 * ω := mul_le_mul_left (by simpa using Order.add_one_le_of_lt eps0_pos) ω)) _
      _ = eps0 * ω * 2 := by rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
  refine le_antisymm ?_ (mul_le_mul_left hlo ω)
  calc l1 = D * ω := rfl
    _ ≤ (eps0 * ω * 2) * ω := mul_le_mul_left hhi ω
    _ = eps0 * ω * (2 * ω) := mul_assoc _ _ _
    _ = eps0 * ω * ω := by rw [two_mul_omega0]

lemma D_add_one_add_l1 : (D + 1) + l1 = l1 := by
  refine le_antisymm ?_ le_add_self
  have h1 : D + 1 ≤ D * 2 := by
    calc D + 1 ≤ D + D := add_le_add_right (by simpa using Order.add_one_le_of_lt D_pos) D
      _ = D * 2 := by rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
  calc (D + 1) + l1 ≤ D * 2 + D * ω := add_le_add_left h1 _
    _ = D * (2 + ω) := (mul_add D 2 ω).symm
    _ = D * ω := by rw [two_add_omega0]

lemma D1_add_l1 : D1 + l1 = l1 + l1 := by
  calc D1 + l1 = (l1 + D + 1) + l1 := rfl
    _ = l1 + ((D + 1) + l1) := by simp only [add_assoc]
    _ = l1 + l1 := by rw [D_add_one_add_l1]

lemma D1_mul_add_l1 (n : ℕ) : D1 * (n : O) + l1 = l1 * ((n + 1 : ℕ) : O) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc D1 * ((n + 1 : ℕ) : O) + l1
        = (D1 * (n : O) + D1) + l1 := by rw [D1_mul_succ]
      _ = D1 * (n : O) + (D1 + l1) := add_assoc _ _ _
      _ = D1 * (n : O) + (l1 + l1) := by rw [D1_add_l1]
      _ = (D1 * (n : O) + l1) + l1 := (add_assoc _ _ _).symm
      _ = l1 * ((n + 1 : ℕ) : O) + l1 := by rw [ih]
      _ = l1 * ((n + 2 : ℕ) : O) := by
          rw [Nat.cast_succ (n + 1), mul_add, mul_one]

lemma lOm_eq_l1_mul_omega : lOm = l1 * ω := by
  have hlo : l1 ≤ D1 := le_self_add.trans (lt_add_one _).le
  have hhi : D1 ≤ l1 * 2 := by
    calc D1 = l1 + (D + 1) := by simp only [D1, W1, add_assoc]
      _ ≤ l1 + l1 := add_le_add_right
        ((add_le_add_right (by simpa using Order.add_one_le_of_lt D_pos) D).trans
          (by calc D + D = D * 2 := by rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
                _ ≤ D * ω := mul_le_mul_right
                  (by exact_mod_cast (Ordinal.natCast_lt_omega0 2).le) D)) l1
      _ = l1 * 2 := by rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
  refine le_antisymm ?_ (mul_le_mul_left hlo ω)
  calc lOm = D1 * ω := rfl
    _ ≤ (l1 * 2) * ω := mul_le_mul_left hhi ω
    _ = l1 * (2 * ω) := mul_assoc _ _ _
    _ = l1 * ω := by rw [two_mul_omega0]

lemma lOm_eq_eps0_mul_omega_cube : lOm = eps0 * (ω ^ (3 : O)) := by
  rw [lOm_eq_l1_mul_omega, l1_eq_eps0_mul_omega_sq, mul_assoc,
    show (3 : O) = 2 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]

/-! ### Section 1: General `ClosedUnderD L` Transfer Theorem -/

section ClosedUnderDTheory

/-- An ordinal `L > 0` is closed under `D`-wall steps if every `e < L` is bounded by a `Wall`
whose shifted `D`-block still lies strictly below `L`. -/
def ClosedUnderD (L : O) : Prop :=
  0 < L ∧ ∀ e < L, ∃ w, e ≤ w ∧ Wall w ∧ w + 1 + D < L

lemma ClosedUnderD.pos {L : O} (hL : ClosedUnderD L) : 0 < L := hL.1

lemma ClosedUnderD.walls_cofinal {L : O} (hL : ClosedUnderD L) :
    ∀ e < L, ∃ w, e ≤ w ∧ w < L ∧ Wall w := by
  intro e he
  obtain ⟨w, hew, W, hlt⟩ := hL.2 e he
  exact ⟨w, hew, ((lt_add_one w).trans_le le_self_add).trans hlt, W⟩

lemma ClosedUnderD.isLimit {L : O} (hL : ClosedUnderD L) : ∀ e < L, e + 1 < L := by
  intro e he
  obtain ⟨w, hew, _, hlt⟩ := hL.2 e he
  exact (add_le_add_left hew 1).trans_lt ((lt_add_of_pos_right (w + 1) D_pos).trans hlt)

lemma ClosedUnderD.finset_bound {L : O} (hL : ClosedUnderD L) (S : Finset O)
    (hS : ∀ z ∈ S, z < L) : ∃ w, (∀ z ∈ S, z ≤ w) ∧ Wall w ∧ w + 1 + D < L := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨w, hmw, W, hlt⟩ := hL.2 (S.max' hne) (hS _ (S.max'_mem hne))
    exact ⟨w, fun z hz => (S.le_max' z hz).trans hmw, W, hlt⟩
  · obtain ⟨w, _, W, hlt⟩ := hL.2 0 hL.1
    exact ⟨w, fun z hz => absurd ⟨z, hz⟩ hne, W, hlt⟩

/-- At any limit `c` of walls, every `E`-row with roof `c` is reflexive. -/
theorem row_eq_at_limit_of_walls {c : O} (cof : ∀ e < c, ∃ w, e ≤ w ∧ w < c ∧ Wall w)
    {k : ℕ} {u v : ℕ → O} (r : E k u v) (hvk : v k = c) :
    ∀ i ≤ k, u i = v i := by
  intro i hik
  rcases hik.eq_or_lt with h | hilt
  · subst h
    refine le_antisymm (r.shape.le i le_rfl) ?_
    by_contra! hlt
    rw [hvk] at hlt
    obtain ⟨w, uw, wc, W⟩ := cof (u i) hlt
    exact (W.split r (hvk ▸ wc)).1.not_ge uw
  · have hvi : v i < c := hvk ▸ r.shape.right i k hilt le_rfl
    obtain ⟨w, vw, wc, W⟩ := cof (v i) hvi
    exact W.still k u v r (hvk ▸ wc) i hilt vw

/-- At any limit `c` of walls, no `a < c` reaches `c`. -/
theorem not_reach_lt_of_cofinal_walls {c : O} (cof : ∀ e < c, ∃ w, e ≤ w ∧ w < c ∧ Wall w)
    {a : O} (ha : a < c) : ¬ Reach a c := by
  intro hR
  obtain ⟨w, aw, wc, W⟩ := cof a ha
  exact hardWall_of_wall W a aw c wc hR

/-- At any positive limit `c` of walls, `Reach c (c + 1)` holds unconditionally. -/
theorem reach_succ_of_limit_of_walls {c : O} (hc : 0 < c)
    (hlim : ∀ e < c, e + 1 < c)
    (cof : ∀ e < c, ∃ w, e ≤ w ∧ w < c ∧ Wall w) :
    Reach c (c + 1) := by
  classical
  refine unfold_E.mpr ⟨⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega,
    fun _ _ => le_self_add⟩, fun F low => ?_⟩
  let Flow := F.filter (· < c)
  have hbound : ∃ b < c, ∀ z ∈ Flow, z < b := by
    by_cases hne : Flow.Nonempty
    · set m := Flow.max' hne
      have hm : m < c := (Finset.mem_filter.mp (Flow.max'_mem hne)).2
      exact ⟨m + 1, hlim m hm, fun z hz => (Flow.le_max' z hz).trans_lt (lt_add_one m)⟩
    · exact ⟨0, hc, fun z hz => absurd ⟨z, hz⟩ hne⟩
  obtain ⟨b, hbc, hb⟩ := hbound
  let f : O → O := fun z => if z < c then z else b
  have hf_mono : ∀ z ∈ F, ∀ w ∈ F, z < w → f z < f w := by
    intro z hz w hw hzw
    have hwle : w ≤ c := Order.le_of_lt_add_one (low w hw)
    rcases hwle.lt_or_eq with hwlt | hweq
    · simp only [f, if_pos (hzw.trans hwlt), if_pos hwlt]; exact hzw
    · subst hweq
      simp only [f, if_pos hzw, if_neg (lt_irrefl w)]
      exact hb z (Finset.mem_filter.mpr ⟨hz, hzw⟩)
  refine ⟨f, hf_mono, fun z _ hzc => if_pos hzc,
    fun i hi hmem => by obtain rfl := Nat.le_zero.mp hi; exact absurd (low _ hmem) (lt_irrefl _),
    fun z _ => by dsimp only [f]; split_ifs with hzc; exact hzc; exact hbc, ?_⟩
  intro k u v r inF
  have hvk_le : v k ≤ c := Order.le_of_lt_add_one (low _ (inF k le_rfl).2)
  rcases hvk_le.lt_or_eq with hvk_lt | hvk_eq
  · have hlt_all : ∀ i ≤ k, u i < c ∧ v i < c := fun i hik => by
      have hvi : v i < c := by
        rcases hik.eq_or_lt with rfl | hilt
        · exact hvk_lt
        · exact (r.shape.right i k hilt le_rfl).trans hvk_lt
      exact ⟨(r.shape.le i hik).trans_lt hvi, hvi⟩
    exact r.congr (fun i hi => (if_pos (hlt_all i hi).1).symm)
      (fun i hi => (if_pos (hlt_all i hi).2).symm)
  · have heq := row_eq_at_limit_of_walls cof r hvk_eq
    have hsh : Shape k (f ∘ u) (f ∘ v) := shape_map hf_mono r.shape inF
    have hsh' : Shape k (f ∘ v) (f ∘ v) := ⟨hsh.right, hsh.right, fun _ _ => le_rfl⟩
    exact (refl_row hsh').congr (fun i hi => congrArg f (heq i hi).symm) (fun _ _ => rfl)

/-- **Fixed-prefix replacement lemma (all ordinals):**
If `E (n - j + 1) (cons p (u ∘ (j + ·))) (cons p (v ∘ (j + ·)))` holds, then `p` can be replaced
by any strictly increasing fixed prefix `u 0, …, u (j - 1) ≤ p` using the exact same responses. -/
theorem E_replace_fixed_prefix_with_lower {n j : ℕ} {u v : ℕ → O} {p : O}
    (hsh : Shape n u v) (hj_pos : 0 < j) (hj_le : j ≤ n)
    (hfix : ∀ i < j, u i = v i ∧ v i ≤ p)
    (hE : E (n - j + 1) (cons p (fun s => u (j + s))) (cons p (fun s => v (j + s)))) :
    E n u v := by
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  have htop_eq : (cons p (fun s => v (j + s))) (n - j + 1) = v n := by
    simp [cons, show j + (n - j) = n by omega]
  have hu_top_eq : (cons p (fun s => u (j + s))) (n - j + 1) = u n := by
    simp [cons, show j + (n - j) = n by omega]
  obtain ⟨f, rf⟩ := hE.respond F (fun z hz => htop_eq.symm ▸ hlow z hz)
  refine ⟨f, rf.mono, ?_, ?_, fun z hz => hu_top_eq ▸ rf.bound z hz, rf.keep⟩
  · intro z hz hzu0
    have hu0_le : u 0 ≤ p := (hfix 0 hj_pos).1 ▸ (hfix 0 hj_pos).2
    exact rf.fix z hz (by simpa [cons] using hzu0.trans_le hu0_le)
  · intro i hi hmem
    by_cases hij : i < j
    · obtain ⟨heq, hle⟩ := hfix i hij
      rw [heq]
      rcases hle.lt_or_eq with hlt | heqp
      · exact rf.fix (v i) hmem (by simpa [cons] using hlt)
      · have hpin := rf.pin 0 (Nat.zero_le _) (by simpa [cons, heqp] using hmem)
        simpa [cons, heqp] using hpin
    · have hj_le_i : j ≤ i := not_lt.mp hij
      have hpin := rf.pin (i - j + 1) (by omega)
        (by simpa [cons, show j + (i - j) = i by omega] using hmem)
      simpa [cons, show j + (i - j) = i by omega] using hpin

/-- Prepend fixed parameters below `u j` to a tail row. -/
lemma E_params_prefix : ∀ (j n : ℕ) (u v : ℕ → O),
    Shape n u v → j ≤ n → (∀ i < j, u i = v i) →
    E (n - j) (fun s => u (j + s)) (fun s => v (j + s)) → E n u v := by
  intro j
  induction j with
  | zero =>
    intro n u v _ _ _ h
    simpa using h
  | succ j ih =>
    intro n u v hsh hjn hfix htail
    have hsh1 : Shape (n - 1) (fun s => u (1 + s)) (fun s => v (1 + s)) :=
      ⟨fun a b hab hb => hsh.left (1 + a) (1 + b) (by omega) (by omega),
       fun a b hab hb => hsh.right (1 + a) (1 + b) (by omega) (by omega),
       fun a ha => hsh.le (1 + a) (by omega)⟩
    have htail1 : E (n - 1) (fun s => u (1 + s)) (fun s => v (1 + s)) :=
      ih (n - 1) (fun s => u (1 + s)) (fun s => v (1 + s)) hsh1 (by omega)
        (fun i hi => hfix (1 + i) (by omega))
        (by
          have hsub : n - 1 - j = n - (j + 1) := by omega
          rw [hsub]
          exact htail.congr (fun s _ => by congr 1; omega) (fun s _ => by congr 1; omega))
    have hparam := htail1.param (p := u 0) (hsh.left 0 1 (by omega) (by omega))
    have hne : n - 1 + 1 = n := by omega
    rw [hne] at hparam
    refine hparam.congr (fun i _ => ?_) (fun i _ => ?_)
    · cases i with
      | zero => rfl
      | succ i => simp [cons, Nat.add_comm]
    · cases i with
      | zero => exact hfix 0 (Nat.zero_lt_succ j)
      | succ i => simp [cons, Nat.add_comm]

lemma reach_eps0_mul_omega_add_one : Reach (eps0 * ω) (eps0 * ω + 1) :=
  Reach.lower reach_eps0_mul_omega_add_two le_self_add (by rw [add_two_eq]; exact le_self_add)

/-- For any `E`-row with roof `≤ ε₀ · ω + 2`, if `ε₀ < q k` then `ε₀ ≤ p k`. -/
lemma eps0_le_top_of_eps0_lt {k : ℕ} {p q : ℕ → O} (hE : E k p q)
    (hq_gt : eps0 < q k) (hq_le : q k ≤ eps0 * ω + 2) : eps0 ≤ p k := by
  by_contra! hlt
  have hbelow : ∀ i < k, q i < eps0 := fun i hi => by
    have hpi : p i < eps0 := (hE.shape.left i k hi le_rfl).trans hlt
    have hq_le_om : q i ≤ eps0 * ω := by
      have h1 : q i < eps0 * ω + 2 := (hE.shape.right i k hi le_rfl).trans_le hq_le
      have h2 : q i ≤ eps0 * ω + 1 := Order.le_of_lt_add_one (add_two_eq _ ▸ h1)
      rcases h2.lt_or_eq with hlt1 | heq1
      · exact Order.le_of_lt_add_one hlt1
      · exfalso
        have hp_lt_om : p i < eps0 * ω := hpi.trans (by simpa using eps0_mul_nat_lt_eps0_mul_omega 1)
        rcases k with _ | k'
        · omega
        · have hik' : i = k' := by
            by_contra hne
            have hlt' : i < k' := by omega
            have hqk' : eps0 * ω + 1 < q k' := heq1 ▸ hE.shape.right i k' hlt' (Nat.le_succ k')
            have hqk'_lt : q k' < eps0 * ω + 2 :=
              (hE.shape.right k' (k' + 1) (Nat.lt_succ_self k') le_rfl).trans_le hq_le
            exact (Order.add_one_le_of_lt hqk').not_gt (add_two_eq _ ▸ hqk'_lt)
          subst i
          have hqk_eq : q (k' + 1) = eps0 * ω + 2 :=
            le_antisymm hq_le (add_two_eq _ ▸ Order.add_one_le_of_lt
              (heq1 ▸ hE.shape.right k' (k' + 1) (Nat.lt_succ_self k') le_rfl))
          exact JointPinsLowerCutAlgebra.not_E_moving_below_eps0_mul_omega hE heq1 hqk_eq hp_lt_om
    rw [← E_eq_of_y_le_eps0_mul_omega hE hi hq_le_om]
    exact hpi
  have hw := hE.weaken (e := p k) (c := eps0) le_rfl hlt.le hq_gt.le hbelow (Or.inr rfl)
  have heps0_lt : eps0 < eps0 * ω := by simpa using eps0_mul_nat_lt_eps0_mul_omega 1
  have hno_reach : ∀ r < eps0, ¬ Reach r eps0 := fun r hr hR => by
    have hsp : ReachSpec (eps0 * (0 : ℕ) + r) (eps0 * (1 : ℕ) + 0) := by
      simpa using (reach_lt_eps0_mul_omega_iff heps0_lt).mp hR
    rw [reachSpec_iff hr eps0_pos] at hsp
    rcases hsp with ⟨_, h0, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _, _⟩ <;> omega
  cases k with
  | zero =>
    exact hno_reach (p 0) hlt (hw.congr (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp)
      (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp))
  | succ k' =>
    have hq_upd : Function.update q (k' + 1) eps0 (k' + 1) < eps0 * ω := by
      simp [heps0_lt]
    obtain ⟨_, _, htop | ⟨r, _, hrp, hRr⟩⟩ := (E_succ_lt_eps0_mul_omega_iff hq_upd).mp hw
    · simp only [Function.update_self] at htop
      exact hlt.ne htop
    · simp only [Function.update_self] at hrp hRr
      exact hno_reach r (hrp.trans_lt hlt) hRr

/-- Drop any `< ε₀` prefix from an `E`-row with `j' < k`, `ε₀ ≤ p j'`, and `q k ≤ ε₀ · ω + 2`. -/
lemma E_drop_prefix_lt_eps0 {k j' : ℕ} {p q : ℕ → O} (hE : E k p q)
    (hj' : j' < k) (_hge : eps0 ≤ p j') (hqk_le : q k ≤ eps0 * ω + 2) :
    E (k - j') (fun s => p (j' + s)) (fun s => q (j' + s)) := by
  set m := k - j' - 1 with hm_def
  have hkj : k - j' = m + 1 := by omega
  have hkm : j' + m = k - 1 := by omega
  have hkm1 : j' + (m + 1) = k := by omega
  have hsh_tail : Shape (k - j') (fun s => p (j' + s)) (fun s => q (j' + s)) :=
    ⟨fun a b hab hb => hE.shape.left (j' + a) (j' + b) (by omega) (by omega),
     fun a b hab hb => hE.shape.right (j' + a) (j' + b) (by omega) (by omega),
     fun a ha => hE.shape.le (j' + a) (by omega)⟩
  have heq_lt_km1 : ∀ i < k - 1, p i = q i := fun i hi => by
    have h1 : q i < q (k - 1) := hE.shape.right i (k - 1) hi (by omega)
    have h2 : q (k - 1) < q k := hE.shape.right (k - 1) k (by omega) le_rfl
    have h3 : q (k - 1) ≤ eps0 * ω + 1 := Order.le_of_lt_add_one (add_two_eq _ ▸ h2.trans_le hqk_le)
    exact E_eq_of_y_le_eps0_mul_omega hE (by omega) (Order.le_of_lt_add_one (h1.trans_le h3))
  by_cases hmove_km1 : p (k - 1) < q (k - 1)
  · have hprop := eps0_mul_omega_lt_y_of_proper_move hE (by omega : k - 1 < k) hmove_km1
    have hqk_eq : q k = eps0 * ω + 2 := le_antisymm hqk_le hprop.2
    have hqkm1_eq : q (k - 1) = eps0 * ω + 1 :=
      le_antisymm (Order.le_of_lt_add_one (add_two_eq _ ▸
        (hqk_eq ▸ hE.shape.right (k - 1) k (by omega) le_rfl)))
        (Order.add_one_le_of_lt hprop.1)
    have hpkm1_ge : eps0 * ω ≤ p (k - 1) := by
      by_contra! hlt
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact JointPinsLowerCutAlgebra.not_E_moving_below_eps0_mul_omega hE hqkm1_eq hqk_eq hlt
    have hpkm1_eq : p (k - 1) = eps0 * ω :=
      le_antisymm (Order.le_of_lt_add_one (hqkm1_eq ▸ hmove_km1)) hpkm1_ge
    have hpk_ge : eps0 * ω + 1 ≤ p k :=
      Order.add_one_le_of_lt (hpkm1_eq ▸ hE.shape.left (k - 1) k (by omega) le_rfl)
    have hshift : E 1 (fun s => p (k - 1 + s)) (fun s => q (k - 1 + s)) := by
      have hbase := shiftRow_eps0_mul_omega.weaken (e := p k) (c := eps0 * ω + 2)
        (by simpa using hpk_ge) (by simpa [hqk_eq] using hE.shape.le k le_rfl) le_rfl
        (fun i hi => by
          obtain rfl : i = 0 := by omega
          simp [add_two_eq]) (Or.inl (by omega))
      refine hbase.congr (fun s hs => ?_) (fun s hs => ?_)
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
        · simp [Function.update, hpkm1_eq]
        · simp [Function.update, show k - 1 + 1 = k by omega]
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
        · simp [Function.update, hqkm1_eq]
        · simp [Function.update, show k - 1 + 1 = k by omega, hqk_eq]
    refine E_params_prefix m (k - j') (fun s => p (j' + s)) (fun s => q (j' + s))
      hsh_tail (by omega) (fun s hs => heq_lt_km1 (j' + s) (by omega)) ?_
    rw [show k - j' - m = 1 by omega]
    exact hshift.congr (fun s _ => by congr 1; omega) (fun s _ => by congr 1; omega)
  · have heq_lt_k : ∀ i < k, p i = q i := fun i hi => by
      rcases (Nat.le_sub_one_of_lt hi).eq_or_lt with rfl | hlt
      · exact le_antisymm (hE.shape.le _ hi.le) (not_lt.mp hmove_km1)
      · exact heq_lt_km1 i hlt
    rcases (hE.shape.le k le_rfl).eq_or_lt with htop_eq | htop_lt
    · have hall : ∀ s ≤ k - j', p (j' + s) = q (j' + s) := fun s hs => by
        rcases hs.eq_or_lt with rfl | hlt
        · rw [show j' + (k - j') = k by omega]; exact htop_eq
        · exact heq_lt_k (j' + s) (by omega)
      exact (E.refl hsh_tail.left).congr (fun _ _ => rfl) hall
    · have hbetween : ∃ r, q (k - 1) < r ∧ r ≤ p k ∧ Reach r (q k) := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        change ∃ r, q k' < r ∧ r ≤ p (k' + 1) ∧ Reach r (q (k' + 1))
        rcases lt_or_ge (q (k' + 1)) (eps0 * ω) with hlt_om | hge_om
        · obtain ⟨_, _, htop | hR⟩ := (E_succ_lt_eps0_mul_omega_iff hlt_om).mp hE
          · exact absurd htop htop_lt.ne
          · exact hR
        · rcases hge_om.eq_or_lt with hq_om | hq_gt_om
          · obtain ⟨_, _, htop | ⟨q₀, hq0, h1, h2⟩⟩ :=
              (E_succ_eps0_mul_omega_iff hq_om.symm).mp hE
            · exact absurd (hq_om.symm ▸ htop) htop_lt.ne
            · exact ⟨eps0 * (q₀ : O), h1, h2, hq_om ▸ reach_eps0_mul_omega hq0⟩
          · by_cases hpk_lt : p (k' + 1) < eps0 * ω
            · have hbelow_om : ∀ i < k' + 1, q i < eps0 * ω := fun i hi => by
                rw [← heq_lt_k i hi]
                exact (hE.shape.left i (k' + 1) hi le_rfl).trans hpk_lt
              have hlow := hE.weaken (e := p (k' + 1)) (c := eps0 * ω) le_rfl hpk_lt.le
                hq_gt_om.le hbelow_om (Or.inr rfl)
              obtain ⟨_, _, htop | ⟨q₀, hq0, h1, h2⟩⟩ :=
                (E_succ_eps0_mul_omega_iff (Function.update_self (k' + 1) (eps0 * ω) q)).mp hlow
              · simp only [Function.update_self] at htop; exact absurd htop hpk_lt.ne
              · simp only [Function.update_self] at h2
                have h1' : q k' < eps0 * (q₀ : O) := by
                  rwa [Function.update_of_ne (show k' ≠ k' + 1 by omega)] at h1
                refine ⟨eps0 * (q₀ : O), h1', h2, ?_⟩
                exact reach_trans (reach_eps0_mul_omega hq0)
                  (Reach.lower reach_eps0_mul_omega_add_two hq_gt_om.le hqk_le)
            · have hpk_ge : eps0 * ω ≤ p (k' + 1) := not_lt.mp hpk_lt
              rcases lt_or_ge (q k') (eps0 * ω) with hqk'_lt | hqk'_ge
              · exact ⟨eps0 * ω, hqk'_lt, hpk_ge,
                  Reach.lower reach_eps0_mul_omega_add_two hq_gt_om.le hqk_le⟩
              · exfalso
                have hpk'_lt : p k' < p (k' + 1) := hE.shape.left k' (k' + 1) (Nat.lt_succ_self k') le_rfl
                have hqk'_lt_pk : q k' < p (k' + 1) := heq_lt_k k' (Nat.lt_succ_self k') ▸ hpk'_lt
                have h1 : eps0 * ω + 1 ≤ p (k' + 1) := Order.add_one_le_of_lt (hqk'_ge.trans_lt hqk'_lt_pk)
                have h2 : eps0 * ω + 2 ≤ q (k' + 1) :=
                  add_two_eq _ ▸ Order.add_one_le_of_lt (h1.trans_lt htop_lt)
                have hqk_eq : q (k' + 1) = eps0 * ω + 2 := le_antisymm hqk_le h2
                have hpk_eq : p (k' + 1) = eps0 * ω + 1 :=
                  le_antisymm (Order.le_of_lt_add_one (add_two_eq _ ▸ (hqk_eq ▸ htop_lt))) h1
                have hqk'_eq : q k' = eps0 * ω :=
                  le_antisymm (Order.le_of_lt_add_one (hpk_eq ▸ hqk'_lt_pk)) hqk'_ge
                let F : Finset O := {eps0 * ω, eps0 * ω + 1}
                have hlowF : ∀ z ∈ F, z < q (k' + 1) := fun z hz => by
                  rw [hqk_eq]
                  rcases Finset.mem_insert.mp hz with rfl | hz
                  · exact (lt_add_one _).trans (add_two_eq _ ▸ lt_add_one _)
                  · obtain rfl := Finset.mem_singleton.mp hz; exact add_two_eq _ ▸ lt_add_one _
                obtain ⟨f, rf⟩ := hE.respond F hlowF
                have h0F : eps0 * ω ∈ F := Finset.mem_insert_self _ _
                have h1F : eps0 * ω + 1 ∈ F := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                have hf0 : f (eps0 * ω) = eps0 * ω := by
                  have hpin := rf.pin k' (Nat.le_succ k') (hqk'_eq.symm ▸ h0F)
                  rwa [hqk'_eq, heq_lt_k k' (Nat.lt_succ_self k'), hqk'_eq] at hpin
                have hf1_gt : eps0 * ω < f (eps0 * ω + 1) :=
                  hf0.ge.trans_lt (rf.mono _ h0F _ h1F (lt_add_one _))
                have hf1_lt : f (eps0 * ω + 1) < eps0 * ω + 1 := (rf.bound _ h1F).trans_eq hpk_eq
                exact (Order.add_one_le_of_lt hf1_gt).not_gt hf1_lt
      obtain ⟨r, hqr, hrp, hRr⟩ := hbetween
      rw [hkj]
      exact E_of_reach_between (hkj ▸ hsh_tail)
        (fun s hs => heq_lt_k (j' + s) (by omega))
        (by rw [hkm]; exact hqr) (by rw [hkm1]; exact hrp) (by rw [hkm1]; exact hRr)

/-- Shared `keep` step translating a response `f` above `L` back to `h` above `ε₀`. -/
lemma keep_L_to_eps0 {L c : O} (hc_le : c ≤ eps0 * ω + 2)
    (ihA : ∀ d < c, 0 < d → ∀ m a b, Shape m a b → b m = d →
      (E m (fun s => L + a s) (fun s => L + b s) ↔
       E m (fun s => eps0 + a s) (fun s => eps0 + b s)))
    {F F_lift : Finset O} (hlow : ∀ z ∈ F, z < eps0 + c)
    (hL_mem : L ∈ F_lift)
    (h_sub : ∀ z ∈ F, eps0 < z → L + (z - eps0) ∈ F_lift)
    {f : O → O} (hfL : L ≤ f L)
    (hf_mono : ∀ z ∈ F_lift, ∀ w ∈ F_lift, z < w → f z < f w)
    (hf_bound : ∀ z ∈ F_lift, f z < L + c)
    (hf_keep : ∀ k u v, E k u v → (∀ i ≤ k, u i ∈ F_lift ∧ v i ∈ F_lift) → E k (f ∘ u) (f ∘ v)) :
    let h : O → O := fun z => if z ≤ eps0 then z else eps0 + (f (L + (z - eps0)) - L)
    ∀ k p q, E k p q → (∀ i ≤ k, p i ∈ F ∧ q i ∈ F) → E k (h ∘ p) (h ∘ q) := by
  intro h k p q hE inF
  have hh_mono : ∀ z ∈ F, ∀ w ∈ F, z < w → h z < h w := by
    intro z hz w hw hzw
    dsimp only [h]
    by_cases hze : z ≤ eps0
    · rw [if_pos hze]
      by_cases hwe : w ≤ eps0
      · rw [if_pos hwe]; exact hzw
      · rw [if_neg hwe]
        have hw_gt : eps0 < w := not_le.mp hwe
        have hflt : L < f (L + (w - eps0)) :=
          hfL.trans_lt (hf_mono L hL_mem _ (h_sub w hw hw_gt)
            (by simpa using add_lt_add_right (ord_sub_pos hw_gt) L))
        exact hze.trans_lt (by simpa using add_lt_add_right (ord_sub_pos hflt) eps0)
    · have hz_gt : eps0 < z := not_le.mp hze
      have hw_gt : eps0 < w := hz_gt.trans hzw
      rw [if_neg hze, if_neg (not_le_of_gt hw_gt)]
      have hsub_lt : z - eps0 < w - eps0 := by
        rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hz_gt.le,
          Ordinal.add_sub_cancel_of_le hw_gt.le]; exact hzw
      have hflt : f (L + (z - eps0)) < f (L + (w - eps0)) :=
        hf_mono _ (h_sub z hz hz_gt) _ (h_sub w hw hw_gt) (add_lt_add_right hsub_lt L)
      have hge_z : L ≤ f (L + (z - eps0)) :=
        hfL.trans (hf_mono L hL_mem _ (h_sub z hz hz_gt)
          (by simpa using add_lt_add_right (ord_sub_pos hz_gt) L)).le
      have hsub2 : f (L + (z - eps0)) - L < f (L + (w - eps0)) - L := by
        rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hge_z,
          Ordinal.add_sub_cancel_of_le (hge_z.trans hflt.le)]; exact hflt
      exact add_lt_add_right hsub2 eps0
  have hsh_h : Shape k (h ∘ p) (h ∘ q) := shape_map hh_mono hE.shape inF
  by_cases hqk_le_eps0 : q k ≤ eps0
  · have h_id : ∀ i ≤ k, p i ≤ eps0 ∧ q i ≤ eps0 := fun i hi => by
      have hqi : q i ≤ eps0 := by
        rcases hi.eq_or_lt with rfl | hlt
        · exact hqk_le_eps0
        · exact (hE.shape.right i k hlt le_rfl).le.trans hqk_le_eps0
      exact ⟨(hE.shape.le i hi).trans hqi, hqi⟩
    exact hE.congr (fun i hi => (if_pos (h_id i hi).1).symm) (fun i hi => (if_pos (h_id i hi).2).symm)
  · have hqk_gt : eps0 < q k := not_le.mp hqk_le_eps0
    have hqk_lt_c : q k < eps0 + c := hlow (q k) (inF k le_rfl).2
    have hqk_le_om1 : q k ≤ eps0 * ω + 1 :=
      Order.le_of_lt_add_one (add_two_eq _ ▸ hqk_lt_c.trans_le (eps0_add_le_eps0_mul_omega_add_two hc_le))
    have hqk_le_om2 : q k ≤ eps0 * ω + 2 := hqk_le_om1.trans (by rw [add_two_eq]; exact le_self_add)
    have hpk_ge : eps0 ≤ p k := eps0_le_top_of_eps0_lt hE hqk_gt hqk_le_om2
    have heq_lt_k : ∀ i < k, p i = q i := fun i hi =>
      E_eq_of_y_le_eps0_mul_omega hE hi
        (Order.le_of_lt_add_one ((hE.shape.right i k hi le_rfl).trans_le hqk_le_om1))
    have hhqk_lt_c : h (q k) < eps0 + c := by
      dsimp only [h]; rw [if_neg (not_le_of_gt hqk_gt)]
      have hfb := hf_bound _ (h_sub (q k) (inF k le_rfl).2 hqk_gt)
      have hge_q : L ≤ f (L + (q k - eps0)) :=
        hfL.trans (hf_mono L hL_mem _ (h_sub (q k) (inF k le_rfl).2 hqk_gt)
          (by simpa using add_lt_add_right (ord_sub_pos hqk_gt) L)).le
      have hsub_lt : f (L + (q k - eps0)) - L < c := by
        rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hge_q]; exact hfb
      exact add_lt_add_right hsub_lt eps0
    have hhqk_le_om2 : h (q k) ≤ eps0 * ω + 2 :=
      (Order.le_of_lt_add_one (add_two_eq _ ▸ hhqk_lt_c.trans_le (eps0_add_le_eps0_mul_omega_add_two hc_le))).trans
        (by rw [add_two_eq]; exact le_self_add)
    have hreach_hqk : Reach eps0 (h (q k)) := by
      have hhqk_ge : eps0 ≤ h (q k) := by
        dsimp only [h]; rw [if_neg (not_le_of_gt hqk_gt)]; exact le_self_add
      exact Reach.lower reach_eps0_to_eps0_mul_omega_add_two hhqk_ge hhqk_le_om2
    rcases hpk_ge.eq_or_lt with hpk_eq | hpk_gt
    · cases k with
      | zero =>
        exact hreach_hqk.congr
          (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp [Function.comp, h, ← hpk_eq])
          (fun i hi => by obtain rfl := Nat.le_zero.mp hi; rfl)
      | succ k' =>
        have hqk'_lt : q k' < eps0 := by
          rw [← heq_lt_k k' (Nat.lt_succ_self k'), hpk_eq]
          exact hE.shape.left k' (k' + 1) (Nat.lt_succ_self k') le_rfl
        exact E_of_reach_between hsh_h
          (fun i hi => by simp [Function.comp, heq_lt_k i (Nat.lt_succ_of_le hi)])
          (by simp [Function.comp, h, hqk'_lt.le, hqk'_lt])
          (by simp [Function.comp, h, ← hpk_eq]) hreach_hqk
    · classical
      have hex : ∃ j', j' ≤ k ∧ eps0 < p j' := ⟨k, le_rfl, hpk_gt⟩
      set j' := Nat.find hex
      have hj'_spec : j' ≤ k ∧ eps0 < p j' := Nat.find_spec hex
      have hj'_min : ∀ i < j', p i ≤ eps0 := fun i hi => by
        by_contra! hgt
        exact Nat.find_min hex hi ⟨hi.le.trans hj'_spec.1, hgt⟩
      rcases hj'_spec.1.eq_or_lt with hj'_eq | hj'_lt
      · cases k with
        | zero =>
          let a' : ℕ → O := fun _ => p 0 - eps0
          let b' : ℕ → O := fun _ => q 0 - eps0
          have hsh' : Shape 0 a' b' := ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega,
            fun i hi => by
              obtain rfl := Nat.le_zero.mp hi
              rw [← add_le_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hpk_gt.le,
                Ordinal.add_sub_cancel_of_le hqk_gt.le]
              exact hE.shape.le 0 le_rfl⟩
          have hb0_pos : 0 < b' 0 := ord_sub_pos hqk_gt
          have hb0_lt : b' 0 < c := by
            rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hqk_gt.le]; exact hqk_lt_c
          have hE_eps : E 0 (fun s => eps0 + a' s) (fun s => eps0 + b' s) :=
            hE.congr (fun i hi => by obtain rfl := Nat.le_zero.mp hi; exact (Ordinal.add_sub_cancel_of_le hpk_gt.le).symm)
              (fun i hi => by obtain rfl := Nat.le_zero.mp hi; exact (Ordinal.add_sub_cancel_of_le hqk_gt.le).symm)
          have hE_L := (ihA (b' 0) hb0_lt hb0_pos 0 a' b' hsh' rfl).mpr hE_eps
          have hE_fL := hf_keep 0 (fun s => L + a' s) (fun s => L + b' s) hE_L (fun i hi => by
            obtain rfl := Nat.le_zero.mp hi
            exact ⟨h_sub (p 0) (inF 0 le_rfl).1 hpk_gt, h_sub (q 0) (inF 0 le_rfl).2 hqk_gt⟩)
          have hfp_gt : L < f (L + a' 0) :=
            hfL.trans_lt (hf_mono L hL_mem _ (h_sub (p 0) (inF 0 le_rfl).1 hpk_gt)
              (by simpa using add_lt_add_right (ord_sub_pos hpk_gt) L))
          have hfq_gt : L < f (L + b' 0) := hfp_gt.trans_le (hE_fL.shape.le 0 le_rfl)
          let a'' : ℕ → O := fun _ => f (L + a' 0) - L
          let b'' : ℕ → O := fun _ => f (L + b' 0) - L
          have hsh'' : Shape 0 a'' b'' := ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega,
            fun i hi => by
              obtain rfl := Nat.le_zero.mp hi
              rw [← add_le_add_iff_left L, Ordinal.add_sub_cancel_of_le hfp_gt.le,
                Ordinal.add_sub_cancel_of_le hfq_gt.le]
              exact hE_fL.shape.le 0 le_rfl⟩
          have hb''_pos : 0 < b'' 0 := ord_sub_pos hfq_gt
          have hb''_lt : b'' 0 < c := by
            rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hfq_gt.le]
            exact hf_bound _ (h_sub (q 0) (inF 0 le_rfl).2 hqk_gt)
          have hE_L2 : E 0 (fun s => L + a'' s) (fun s => L + b'' s) :=
            hE_fL.congr (fun i hi => by obtain rfl := Nat.le_zero.mp hi; exact (Ordinal.add_sub_cancel_of_le hfp_gt.le).symm)
              (fun i hi => by obtain rfl := Nat.le_zero.mp hi; exact (Ordinal.add_sub_cancel_of_le hfq_gt.le).symm)
          have hE_eps2 := (ihA (b'' 0) hb''_lt hb''_pos 0 a'' b'' hsh'' rfl).mp hE_L2
          exact hE_eps2.congr
            (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp [Function.comp, h, not_le_of_gt hpk_gt, a'', a'])
            (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp [Function.comp, h, not_le_of_gt hqk_gt, b'', b'])
        | succ k' =>
          have hpk'_le : p k' ≤ eps0 := hj'_min k' (by omega)
          have hqk'_le : q k' ≤ eps0 := heq_lt_k k' (Nat.lt_succ_self k') ▸ hpk'_le
          rcases hqk'_le.lt_or_eq with hqk'_lt | hqk'_eq
          · exact E_of_reach_between hsh_h
              (fun i hi => by simp [Function.comp, heq_lt_k i (Nat.lt_succ_of_le hi)])
              (by simp [Function.comp, h, hqk'_le, hqk'_lt])
              (by dsimp only [Function.comp, h]; rw [if_neg (not_le_of_gt hpk_gt)]; exact le_self_add)
              hreach_hqk
          · have hpk'_eq : p k' = eps0 := (heq_lt_k k' (Nat.lt_succ_self k')).trans hqk'_eq
            have htail := E_drop_prefix_lt_eps0 hE (Nat.lt_succ_self k') hpk'_eq.ge hqk_le_om2
            rw [Nat.add_sub_cancel_left] at htail
            let a' : ℕ → O := fun s => p (k' + s) - eps0
            let b' : ℕ → O := fun s => q (k' + s) - eps0
            have ha'0 : a' 0 = 0 := by simp [a', hpk'_eq]
            have hb'0 : b' 0 = 0 := by simp [b', hqk'_eq]
            have hsh' : Shape 1 a' b' :=
              ⟨fun s t hst ht => by
                 obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 1 := by omega
                 rw [ha'0]; exact ord_sub_pos hpk_gt,
               fun s t hst ht => by
                 obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 1 := by omega
                 rw [hb'0]; exact ord_sub_pos hqk_gt,
               fun s hs => by
                 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
                 · rw [ha'0, hb'0]
                 · rw [← add_le_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hpk_gt.le,
                     Ordinal.add_sub_cancel_of_le hqk_gt.le]
                   exact hE.shape.le (k' + 1) le_rfl⟩
            have hb1_pos : 0 < b' 1 := ord_sub_pos hqk_gt
            have hb1_lt : b' 1 < c := by
              rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hqk_gt.le]; exact hqk_lt_c
            have hE_eps : E 1 (fun s => eps0 + a' s) (fun s => eps0 + b' s) :=
              htail.congr (fun s hs => by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
                · simp [a', hpk'_eq]
                · exact (Ordinal.add_sub_cancel_of_le hpk_gt.le).symm)
                (fun s hs => by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
                · simp [b', hqk'_eq]
                · exact (Ordinal.add_sub_cancel_of_le hqk_gt.le).symm)
            have hE_L := (ihA (b' 1) hb1_lt hb1_pos 1 a' b' hsh' rfl).mpr hE_eps
            have hE_fL := hf_keep 1 (fun s => L + a' s) (fun s => L + b' s) hE_L (fun s hs => by
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
              · simp [ha'0, hb'0, hL_mem]
              · exact ⟨h_sub (p (k' + 1)) (inF (k' + 1) le_rfl).1 hpk_gt,
                  h_sub (q (k' + 1)) (inF (k' + 1) le_rfl).2 hqk_gt⟩)
            have hfp_gt : L < f (L + a' 1) :=
              hfL.trans_lt (hf_mono L hL_mem _ (h_sub (p (k' + 1)) (inF (k' + 1) le_rfl).1 hpk_gt)
                (by simpa using add_lt_add_right (ord_sub_pos hpk_gt) L))
            have hfq_gt : L < f (L + b' 1) := hfp_gt.trans_le (hE_fL.shape.le 1 le_rfl)
            let a'' : ℕ → O := fun s => f (L + a' s) - L
            let b'' : ℕ → O := fun s => f (L + b' s) - L
            have hsh'' : Shape 1 a'' b'' :=
              ⟨fun s t hst ht => by
                 obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 1 := by omega
                 rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le (by simpa [ha'0] using hfL),
                   Ordinal.add_sub_cancel_of_le hfp_gt.le]
                 exact hE_fL.shape.left 0 1 (by omega) le_rfl,
               fun s t hst ht => by
                 obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 1 := by omega
                 rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le (by simpa [hb'0] using hfL),
                   Ordinal.add_sub_cancel_of_le hfq_gt.le]
                 exact hE_fL.shape.right 0 1 (by omega) le_rfl,
               fun s hs => by
                 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
                 · simp [a'', b'', ha'0, hb'0]
                 · rw [← add_le_add_iff_left L, Ordinal.add_sub_cancel_of_le hfp_gt.le,
                     Ordinal.add_sub_cancel_of_le hfq_gt.le]
                   exact hE_fL.shape.le 1 le_rfl⟩
            have hb''_pos : 0 < b'' 1 := ord_sub_pos hfq_gt
            have hb''_lt : b'' 1 < c := by
              rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hfq_gt.le]
              exact hf_bound _ (h_sub (q (k' + 1)) (inF (k' + 1) le_rfl).2 hqk_gt)
            have hE_L2 : E 1 (fun s => L + a'' s) (fun s => L + b'' s) :=
              hE_fL.congr (fun s hs => by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
                · exact (Ordinal.add_sub_cancel_of_le (by simpa [ha'0] using hfL)).symm
                · exact (Ordinal.add_sub_cancel_of_le hfp_gt.le).symm)
                (fun s hs => by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
                · exact (Ordinal.add_sub_cancel_of_le (by simpa [hb'0] using hfL)).symm
                · exact (Ordinal.add_sub_cancel_of_le hfq_gt.le).symm)
            have hE_eps2 := (ihA (b'' 1) hb''_lt hb''_pos 1 a'' b'' hsh'' rfl).mp hE_L2
            refine E_replace_fixed_prefix_with_lower (j := k' + 1) (p := eps0 + (f L - L)) hsh_h
              (Nat.succ_pos k') le_rfl (fun i hi => ?_) ?_
            · have hpi_le : p i ≤ eps0 := hj'_min i (by omega)
              have hqi_le : q i ≤ eps0 := heq_lt_k i hi ▸ hpi_le
              exact ⟨by simp [Function.comp, heq_lt_k i hi],
                by simp only [Function.comp, h, if_pos hqi_le]; exact hqi_le.trans le_self_add⟩
            · rw [Nat.sub_self, zero_add]
              exact hE_eps2.congr
                (fun s hs => by
                  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
                  · simp [cons, a'', ha'0]
                  · simp [cons, Function.comp, h, not_le_of_gt hpk_gt, a'', a'])
                (fun s hs => by
                  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
                  · simp [cons, b'', hb'0]
                  · simp [cons, Function.comp, h, not_le_of_gt hqk_gt, b'', b'])
      · have htail := E_drop_prefix_lt_eps0 hE hj'_lt hj'_spec.2.le hqk_le_om2
        have hgt_all : ∀ s ≤ k - j', eps0 < p (j' + s) ∧ eps0 < q (j' + s) := fun s hs => by
          have hp_gt : eps0 < p (j' + s) := by
            rcases (Nat.zero_le s).eq_or_lt with h0 | hpos
            · simpa [← h0] using hj'_spec.2
            · exact hj'_spec.2.trans (hE.shape.left j' (j' + s) (by omega) (by omega))
          exact ⟨hp_gt, hp_gt.trans_le (hE.shape.le (j' + s) (by omega))⟩
        let a' : ℕ → O := fun s => p (j' + s) - eps0
        let b' : ℕ → O := fun s => q (j' + s) - eps0
        have hsh' : Shape (k - j') a' b' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left eps0,
               Ordinal.add_sub_cancel_of_le (hgt_all s (hst.le.trans ht)).1.le,
               Ordinal.add_sub_cancel_of_le (hgt_all t ht).1.le]
             exact hE.shape.left (j' + s) (j' + t) (by omega) (by omega),
           fun s t hst ht => by
             rw [← add_lt_add_iff_left eps0,
               Ordinal.add_sub_cancel_of_le (hgt_all s (hst.le.trans ht)).2.le,
               Ordinal.add_sub_cancel_of_le (hgt_all t ht).2.le]
             exact hE.shape.right (j' + s) (j' + t) (by omega) (by omega),
           fun s hs => by
             rw [← add_le_add_iff_left eps0,
               Ordinal.add_sub_cancel_of_le (hgt_all s hs).1.le,
               Ordinal.add_sub_cancel_of_le (hgt_all s hs).2.le]
             exact hE.shape.le (j' + s) (by omega)⟩
        have hbtop_pos : 0 < b' (k - j') := by
          dsimp only [b']; rw [show j' + (k - j') = k by omega]; exact ord_sub_pos hqk_gt
        have hbtop_lt : b' (k - j') < c := by
          dsimp only [b']; rw [show j' + (k - j') = k by omega, ← add_lt_add_iff_left eps0,
            Ordinal.add_sub_cancel_of_le hqk_gt.le]; exact hqk_lt_c
        have hE_eps : E (k - j') (fun s => eps0 + a' s) (fun s => eps0 + b' s) :=
          htail.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hgt_all s hs).1.le).symm)
            (fun s hs => (Ordinal.add_sub_cancel_of_le (hgt_all s hs).2.le).symm)
        have hE_L := (ihA (b' (k - j')) hbtop_lt hbtop_pos (k - j') a' b' hsh' rfl).mpr hE_eps
        have hE_fL := hf_keep (k - j') (fun s => L + a' s) (fun s => L + b' s) hE_L (fun s hs =>
          ⟨h_sub (p (j' + s)) (inF (j' + s) (by omega)).1 (hgt_all s hs).1,
           h_sub (q (j' + s)) (inF (j' + s) (by omega)).2 (hgt_all s hs).2⟩)
        have hf_gt : ∀ s ≤ k - j', L < f (L + a' s) ∧ L < f (L + b' s) := fun s hs => by
          have ha_gt : L < f (L + a' s) :=
            hfL.trans_lt (hf_mono L hL_mem _ (h_sub (p (j' + s)) (inF (j' + s) (by omega)).1 (hgt_all s hs).1)
              (by simpa using add_lt_add_right (ord_sub_pos (hgt_all s hs).1) L))
          exact ⟨ha_gt, ha_gt.trans_le (hE_fL.shape.le s hs)⟩
        let a'' : ℕ → O := fun s => f (L + a' s) - L
        let b'' : ℕ → O := fun s => f (L + b' s) - L
        have hsh'' : Shape (k - j') a'' b'' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left L,
               Ordinal.add_sub_cancel_of_le (hf_gt s (hst.le.trans ht)).1.le,
               Ordinal.add_sub_cancel_of_le (hf_gt t ht).1.le]
             exact hE_fL.shape.left s t hst ht,
           fun s t hst ht => by
             rw [← add_lt_add_iff_left L,
               Ordinal.add_sub_cancel_of_le (hf_gt s (hst.le.trans ht)).2.le,
               Ordinal.add_sub_cancel_of_le (hf_gt t ht).2.le]
             exact hE_fL.shape.right s t hst ht,
           fun s hs => by
             rw [← add_le_add_iff_left L,
               Ordinal.add_sub_cancel_of_le (hf_gt s hs).1.le,
               Ordinal.add_sub_cancel_of_le (hf_gt s hs).2.le]
             exact hE_fL.shape.le s hs⟩
        have hb''_pos : 0 < b'' (k - j') := ord_sub_pos (hf_gt (k - j') le_rfl).2
        have hb''_lt : b'' (k - j') < c := by
          rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le (hf_gt (k - j') le_rfl).2.le]
          exact hf_bound _ (h_sub (q (j' + (k - j'))) (inF (j' + (k - j')) (by omega)).2 (hgt_all (k - j') le_rfl).2)
        have hE_L2 : E (k - j') (fun s => L + a'' s) (fun s => L + b'' s) :=
          hE_fL.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hf_gt s hs).1.le).symm)
            (fun s hs => (Ordinal.add_sub_cancel_of_le (hf_gt s hs).2.le).symm)
        have hE_eps2 := (ihA (b'' (k - j')) hb''_lt hb''_pos (k - j') a'' b'' hsh'' rfl).mp hE_L2
        refine E_params_prefix j' k (h ∘ p) (h ∘ q) hsh_h hj'_lt.le
          (fun i hi => by simp [Function.comp, heq_lt_k i (hi.trans hj'_lt)]) ?_
        exact hE_eps2.congr
          (fun s hs => by simp [Function.comp, h, not_le_of_gt (hgt_all s hs).1, a'', a'])
          (fun s hs => by simp [Function.comp, h, not_le_of_gt (hgt_all s hs).2, b'', b'])

/-- Joint well-founded induction for ANY `ClosedUnderD L`:
(A) Exact equivalence between `E` on `[L, L + c]` and `E` on `[ε₀, ε₀ + c]` for `0 < c ≤ ε₀ · ω + 2`;
(B) Pin-dropping for rows with roof `L + c` and pins `< L` (`0 < j < n`). -/
theorem E_L_iff_eps0_joint {L : O} (hL : ClosedUnderD L) :
    ∀ (c : O), c ≤ eps0 * ω + 2 → 0 < c →
    (∀ (m : ℕ) (a b : ℕ → O), Shape m a b → b m = c →
      (E m (fun s => L + a s) (fun s => L + b s) ↔
       E m (fun s => eps0 + a s) (fun s => eps0 + b s))) ∧
    (∀ (n j : ℕ) (u v : ℕ → O), Shape n u v → 0 < j → j < n →
      (∀ i < j, u i = v i ∧ v i < L) → L ≤ u j → v n = L + c →
      E n u v →
      E (n - j) (fun s => eps0 + (u (j + s) - L)) (fun s => eps0 + (v (j + s) - L))) := by
  have hcof := hL.walls_cofinal
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro hc_le hc_pos
    have ihA : ∀ d < c, 0 < d → ∀ m a b, Shape m a b → b m = d →
        (E m (fun s => L + a s) (fun s => L + b s) ↔
         E m (fun s => eps0 + a s) (fun s => eps0 + b s)) :=
      fun d hd hd_pos => (ih d hd (hd.le.trans hc_le) hd_pos).1
    have ihB : ∀ d < c, 0 < d → ∀ n j u v, Shape n u v → 0 < j → j < n →
        (∀ i < j, u i = v i ∧ v i < L) → L ≤ u j → v n = L + d →
        E n u v →
        E (n - j) (fun s => eps0 + (u (j + s) - L)) (fun s => eps0 + (v (j + s) - L)) :=
      fun d hd hd_pos => (ih d hd (hd.le.trans hc_le) hd_pos).2
    have hreach_L_lt : ∀ d < c, 0 < d → Reach L (L + d) := fun d hd hd_pos => by
      have hsh0 : Shape 0 (fun _ => (0 : O)) (fun _ => d) :=
        ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => zero_le⟩
      have hR_eps : E 0 (fun _ => eps0 + (0 : O)) (fun _ => eps0 + d) := by
        have hR := Reach.lower reach_eps0_to_eps0_mul_omega_add_two le_self_add
          (eps0_add_le_eps0_mul_omega_add_two (hd.le.trans hc_le))
        exact hR.congr (fun _ _ => by simp) (fun _ _ => rfl)
      have hE_L := (ihA d hd hd_pos 0 (fun _ => 0) (fun _ => d) hsh0 rfl).mpr hR_eps
      exact hE_L.congr (fun _ _ => by simp) (fun _ _ => rfl)
    have hsh_add : ∀ {base : O} {m : ℕ} {a b : ℕ → O}, Shape m a b →
        Shape m (fun s => base + a s) (fun s => base + b s) := fun hsh =>
      ⟨fun i j hij hj => add_lt_add_right (hsh.left i j hij hj) _,
       fun i j hij hj => add_lt_add_right (hsh.right i j hij hj) _,
       fun i hi => add_le_add_right (hsh.le i hi) _⟩
    have hbelow_L : ∀ {k : ℕ} {p q : ℕ → O}, E k p q → L < q k →
        L ≤ p k ∧ ∀ i < k, q i < L → p i = q i := fun {k p q} hE hqk => by
      refine ⟨?_, fun i hi hqi => ?_⟩
      · by_contra! hlt
        obtain ⟨w, pw, wL, W⟩ := hcof (p k) hlt
        exact (W.split hE (wL.trans hqk)).1.not_ge pw
      · obtain ⟨w, qw, wL, W⟩ := hcof (q i) hqi
        exact W.still _ _ _ hE (wL.trans hqk) i hi qw
    constructor
    · -- PART A: Unpinned equivalence at `c`.
      intro m a b hsh hbm
      constructor
      · -- Part A Forward: `E m (L + a) (L + b) → E m (eps0 + a) (eps0 + b)`.
        intro hE
        by_cases h0 : m = 0 ∧ a 0 = 0
        · obtain ⟨rfl, ha0⟩ := h0
          have hR := Reach.lower reach_eps0_to_eps0_mul_omega_add_two le_self_add
            (eps0_add_le_eps0_mul_omega_add_two hc_le)
          exact hR.congr
            (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp [ha0])
            (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp [hbm])
        · by_cases hbad : 0 < m ∧ a 0 = 0 ∧ 0 < b 0
          · exfalso
            obtain ⟨hm_pos, ha0, hb0_pos⟩ := hbad
            have hb0_lt : b 0 < c := hbm ▸ hsh.right 0 m hm_pos le_rfl
            have hR_L : Reach L (L + b 0) := hreach_L_lt (b 0) hb0_lt hb0_pos
            let F : Finset O := {L, L + b 0}
            have hlowF : ∀ z ∈ F, z < L + b m := fun z hz => by
              rcases Finset.mem_insert.mp hz with h | hz
              · rw [h]; simpa using add_lt_add_right (hbm ▸ hc_pos) L
              · obtain rfl := Finset.mem_singleton.mp hz
                exact add_lt_add_right (hbm ▸ hb0_lt) L
            obtain ⟨f, rf⟩ := hE.respond F hlowF
            have hLF : L ∈ F := Finset.mem_insert_self _ _
            have hLbF : L + b 0 ∈ F := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have hf_Lb : f (L + b 0) = L := by
              have hpin := rf.pin 0 (Nat.zero_le m) hLbF
              simpa [ha0] using hpin
            have hfL_lt : f L < L :=
              (rf.mono L hLF (L + b 0) hLbF (by simpa using add_lt_add_right hb0_pos L)).trans_eq hf_Lb
            have hR_f : Reach (f L) L :=
              (rf.keep 0 (fun _ => L) (fun _ => L + b 0) hR_L (fun _ _ => ⟨hLF, hLbF⟩)).congr
                (fun _ _ => rfl) (fun _ _ => hf_Lb)
            exact not_reach_lt_of_cofinal_walls hcof hfL_lt hR_f
          · have hcase : 0 < a 0 ∨ (0 < m ∧ a 0 = 0 ∧ b 0 = 0) := by
              rcases (zero_le : (0 : O) ≤ a 0).eq_or_lt with ha0 | ha0_pos
              · right
                have hm_pos : 0 < m := by by_contra h; exact h0 ⟨by omega, ha0.symm⟩
                have hb0_eq : b 0 = 0 := by
                  by_contra hne
                  exact hbad ⟨hm_pos, ha0.symm, (zero_le : (0 : O) ≤ b 0).lt_of_ne' hne⟩
                exact ⟨hm_pos, ha0.symm, hb0_eq⟩
              · exact Or.inl ha0_pos
            refine unfold_E.mpr ⟨hsh_add hsh, fun F hlow => ?_⟩
            classical
            let F_lift : Finset O :=
              insert L ((F.filter (eps0 < ·)).image (fun z => L + (z - eps0)))
            have hL_mem : L ∈ F_lift := Finset.mem_insert_self _ _
            have h_sub : ∀ z ∈ F, eps0 < z → L + (z - eps0) ∈ F_lift := fun z hz hze =>
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hze⟩, rfl⟩)
            have hlow_lift : ∀ z ∈ F_lift, z < L + b m := fun z hz => by
              rcases Finset.mem_insert.mp hz with h | hz
              · rw [h]; simpa using add_lt_add_right (hbm ▸ hc_pos) L
              · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
                obtain ⟨hwF, hwe⟩ := Finset.mem_filter.mp hw
                have hlt : w - eps0 < b m := by
                  rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hwe.le]; exact hlow w hwF
                exact add_lt_add_right hlt L
            obtain ⟨f, rf⟩ := hE.respond F_lift hlow_lift
            have hfL : f L = L := by
              rcases hcase with ha0_pos | ⟨_, ha0, hb0⟩
              · exact rf.fix L hL_mem (by simpa using add_lt_add_right ha0_pos L)
              · have hpin := rf.pin 0 (Nat.zero_le m) (by simpa [hb0] using hL_mem)
                simpa [ha0, hb0] using hpin
            let h : O → O := fun z => if z ≤ eps0 then z else eps0 + (f (L + (z - eps0)) - L)
            have hf_bound_c : ∀ z ∈ F_lift, f z < L + c := fun z hz =>
              (rf.bound z hz).trans_le (add_le_add_right (hbm ▸ hsh.le m le_rfl) L)
            have hh_mono : ∀ z ∈ F, ∀ w ∈ F, z < w → h z < h w := fun z hz w hw hzw => by
              dsimp only [h]
              by_cases hze : z ≤ eps0
              · rw [if_pos hze]
                by_cases hwe : w ≤ eps0
                · rw [if_pos hwe]; exact hzw
                · rw [if_neg hwe]
                  have hw_gt := not_le.mp hwe
                  have hflt : L < f (L + (w - eps0)) :=
                    hfL.ge.trans_lt (rf.mono L hL_mem _ (h_sub w hw hw_gt)
                      (by simpa using add_lt_add_right (ord_sub_pos hw_gt) L))
                  exact hze.trans_lt (by simpa using add_lt_add_right (ord_sub_pos hflt) eps0)
              · have hz_gt := not_le.mp hze
                have hw_gt := hz_gt.trans hzw
                rw [if_neg hze, if_neg (not_le_of_gt hw_gt)]
                have hsub_lt : z - eps0 < w - eps0 := by
                  rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hz_gt.le,
                    Ordinal.add_sub_cancel_of_le hw_gt.le]; exact hzw
                have hflt := rf.mono _ (h_sub z hz hz_gt) _ (h_sub w hw hw_gt) (add_lt_add_right hsub_lt L)
                have hge_z : L ≤ f (L + (z - eps0)) :=
                  hfL.ge.trans (rf.mono L hL_mem _ (h_sub z hz hz_gt)
                    (by simpa using add_lt_add_right (ord_sub_pos hz_gt) L)).le
                have hsub2 : f (L + (z - eps0)) - L < f (L + (w - eps0)) - L := by
                  rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hge_z,
                    Ordinal.add_sub_cancel_of_le (hge_z.trans hflt.le)]; exact hflt
                exact add_lt_add_right hsub2 eps0
            refine ⟨h, hh_mono, ?_, ?_, ?_,
              keep_L_to_eps0 hc_le ihA (hbm ▸ hlow) hL_mem h_sub hfL.ge rf.mono hf_bound_c rf.keep⟩
            · intro z hz hzlt
              dsimp only [h]
              split_ifs with hze
              · rfl
              · have hz_gt := not_le.mp hze
                have hsub_lt : z - eps0 < a 0 := by
                  rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hz_gt.le]; exact hzlt
                have hfix := rf.fix _ (h_sub z hz hz_gt) (add_lt_add_right hsub_lt L)
                rw [hfix, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel_of_le hz_gt.le]
            · intro s hs hmem
              dsimp only [h]
              rcases (zero_le : (0 : O) ≤ b s).eq_or_lt with hbs | hbs_pos
              · have has : a s = 0 := le_antisymm ((hsh.le s hs).trans hbs.symm.le) zero_le
                simp [← hbs, has]
              · have hgt : eps0 < eps0 + b s := by simpa using add_lt_add_right hbs_pos eps0
                rw [if_neg (not_le_of_gt hgt), Ordinal.add_sub_cancel]
                have hpin := rf.pin s hs (by simpa [Ordinal.add_sub_cancel] using h_sub _ hmem hgt)
                rw [hpin, Ordinal.add_sub_cancel]
            · intro z hz
              dsimp only [h]
              split_ifs with hze
              · have ham_pos : 0 < a m := by
                  rcases hcase with ha0_pos | ⟨hm_pos, _, _⟩
                  · rcases (Nat.zero_le m).eq_or_lt with h0' | hm_pos
                    · exact h0' ▸ ha0_pos
                    · exact ha0_pos.trans (hsh.left 0 m hm_pos le_rfl)
                  · exact (zero_le : (0 : O) ≤ a 0).trans_lt (hsh.left 0 m hm_pos le_rfl)
                exact hze.trans_lt (by simpa using add_lt_add_right ham_pos eps0)
              · have hz_gt := not_le.mp hze
                have hfb := rf.bound _ (h_sub z hz hz_gt)
                have hge : L ≤ f (L + (z - eps0)) :=
                  hfL.ge.trans (rf.mono L hL_mem _ (h_sub z hz hz_gt)
                    (by simpa using add_lt_add_right (ord_sub_pos hz_gt) L)).le
                have hsub_lt : f (L + (z - eps0)) - L < a m := by
                  rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hge]; exact hfb
                exact add_lt_add_right hsub_lt eps0
      · -- Part A Reverse: `E m (eps0 + a) (eps0 + b) → E m (L + a) (L + b)`.
        intro hE
        by_cases h0 : m = 0 ∧ a 0 = 0
        · obtain ⟨rfl, ha0⟩ := h0
          refine unfold_E.mpr ⟨hsh_add hsh, fun F hlow => ?_⟩
          classical
          obtain ⟨w, hw_bound, hW, hw_D_lt⟩ :=
            hL.finset_bound (F.filter (· < L)) (fun z hz => (Finset.mem_filter.mp hz).2)
          let base : O := w + 1
          have hshW := wall_shift hW
          let f : O → O := fun z => if z < L then z else base + (eps0 + (z - L))
          have hf_mono : ∀ z ∈ F, ∀ u ∈ F, z < u → f z < f u := fun z hz u hu hzu => by
            dsimp only [f]
            by_cases hzL : z < L
            · rw [if_pos hzL]
              by_cases huL : u < L
              · rw [if_pos huL]; exact hzu
              · rw [if_neg huL]
                exact (hw_bound z (Finset.mem_filter.mpr ⟨hz, hzL⟩)).trans_lt
                  ((lt_add_one w).trans_le le_self_add)
            · have hge_z := not_lt.mp hzL
              have hge_u := hge_z.trans hzu.le
              rw [if_neg hzL, if_neg (not_lt_of_ge hge_u)]
              have hsub_lt : z - L < u - L := by
                rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hge_z,
                  Ordinal.add_sub_cancel_of_le hge_u]; exact hzu
              exact add_lt_add_right (add_lt_add_right hsub_lt eps0) base
          refine ⟨f, hf_mono, ?_, ?_, ?_, ?_⟩
          · intro z _ hzL
            simp only [f, ha0, add_zero] at hzL ⊢
            exact if_pos hzL
          · intro i hi hmem
            obtain rfl := Nat.le_zero.mp hi
            exact absurd (hlow _ hmem) (lt_irrefl _)
          · intro z hz
            dsimp only [f]
            rw [ha0, add_zero]
            split_ifs with hzL
            · exact hzL
            · have hge := not_lt.mp hzL
              have hsub_lt : z - L < c := by
                rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hge]
                exact hbm ▸ hlow z hz
              exact (add_lt_add_right (eps0_add_lt_D (hsub_lt.le.trans hc_le)) base).trans hw_D_lt
          · intro k p q hEpq inF
            have hsh_f : Shape k (f ∘ p) (f ∘ q) := shape_map hf_mono hEpq.shape inF
            rcases lt_trichotomy (q k) L with hqk_lt | hqk_eq | hqk_gt
            · have hlt_all : ∀ i ≤ k, p i < L ∧ q i < L := fun i hi => by
                have hqi : q i < L := by
                  rcases hi.eq_or_lt with rfl | hlt
                  · exact hqk_lt
                  · exact (hEpq.shape.right i k hlt le_rfl).trans hqk_lt
                exact ⟨(hEpq.shape.le i hi).trans_lt hqi, hqi⟩
              exact hEpq.congr (fun i hi => (if_pos (hlt_all i hi).1).symm)
                (fun i hi => (if_pos (hlt_all i hi).2).symm)
            · have heq := row_eq_at_limit_of_walls hcof hEpq hqk_eq
              exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => congrArg f (heq i hi))
            · have ⟨hpk_ge, hfix_lt⟩ := hbelow_L hEpq hqk_gt
              have hqk_sub_pos : 0 < q k - L := ord_sub_pos hqk_gt
              have hqk_sub_lt : q k - L < c := by
                rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hqk_gt.le]
                exact hbm ▸ hlow (q k) (inF k le_rfl).2
              have hex : ∃ j', j' ≤ k ∧ L ≤ p j' := ⟨k, le_rfl, hpk_ge⟩
              set j' := Nat.find hex
              have hj'_spec : j' ≤ k ∧ L ≤ p j' := Nat.find_spec hex
              have hj'_min : ∀ i < j', p i = q i ∧ q i < L := fun i hi => by
                have hpi_lt : p i < L := by
                  by_contra! hge
                  exact Nat.find_min hex hi ⟨hi.le.trans hj'_spec.1, hge⟩
                have hqi_lt : q i < L := by
                  by_contra! hge
                  obtain ⟨w', pw', w'L, W'⟩ := hcof (p i) hpi_lt
                  exact (hpi_lt.trans_le hge).ne ((W'.split hEpq (w'L.trans hqk_gt)).2 i (hi.le.trans hj'_spec.1) pw')
                exact ⟨hfix_lt i (hi.trans_le hj'_spec.1) hqi_lt, hqi_lt⟩
              rcases (Nat.zero_le j').eq_or_lt with hj'0 | hj'_pos
              · have hp0_ge : L ≤ p 0 := hj'0 ▸ hj'_spec.2
                have hge_all : ∀ s ≤ k, L ≤ p s ∧ L ≤ q s := fun s hs => by
                  have hps : L ≤ p s := by
                    rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
                    · exact h0' ▸ hp0_ge
                    · exact hp0_ge.trans (hEpq.shape.left 0 s hpos hs).le
                  exact ⟨hps, hps.trans (hEpq.shape.le s hs)⟩
                let a' : ℕ → O := fun s => p s - L
                let b' : ℕ → O := fun s => q s - L
                have hsh' : Shape k a' b' :=
                  ⟨fun s t hst ht => by
                     rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).1,
                       Ordinal.add_sub_cancel_of_le (hge_all t ht).1]; exact hEpq.shape.left s t hst ht,
                   fun s t hst ht => by
                     rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).2,
                       Ordinal.add_sub_cancel_of_le (hge_all t ht).2]; exact hEpq.shape.right s t hst ht,
                   fun s hs => by
                     rw [← add_le_add_iff_left L, Ordinal.add_sub_cancel_of_le (hge_all s hs).1,
                       Ordinal.add_sub_cancel_of_le (hge_all s hs).2]; exact hEpq.shape.le s hs⟩
                have hE_L : E k (fun s => L + a' s) (fun s => L + b' s) :=
                  hEpq.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).1).symm)
                    (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).2).symm)
                have hE_eps := (ihA (q k - L) hqk_sub_lt hqk_sub_pos k a' b' hsh' rfl).mp hE_L
                have hE_sh := (hshW k (fun s => eps0 + a' s) (fun s => eps0 + b' s)).mpr hE_eps
                exact hE_sh.congr
                  (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_all s hs).1, a'])
                  (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_all s hs).2, b'])
              · rcases hj'_spec.1.eq_or_lt with hj'_eq | hj'_lt
                · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
                  have hR_base : Reach (base + eps0) (base + (eps0 + (q (k' + 1) - L))) := by
                    have hR := Reach.lower reach_eps0_to_eps0_mul_omega_add_two le_self_add
                      (eps0_add_le_eps0_mul_omega_add_two (hqk_sub_lt.le.trans hc_le))
                    exact (hshW 0 (fun _ => eps0) (fun _ => eps0 + (q (k' + 1) - L))).mpr hR
                  have hqk'_lt_L : q k' < L := (hj'_min k' (by omega)).2
                  exact E_of_reach_between (r := base + eps0) hsh_f
                    (fun i hi => by simp [Function.comp, (hj'_min i (by omega)).1])
                    (by
                      simp only [Function.comp, f, if_pos hqk'_lt_L]
                      exact (hw_bound (q k') (Finset.mem_filter.mpr ⟨(inF k' (Nat.le_succ k')).2, hqk'_lt_L⟩)).trans_lt
                        ((lt_add_one w).trans_le le_self_add))
                    (by simp only [Function.comp, f, if_neg (not_lt_of_ge hpk_ge)]; exact add_le_add_right le_self_add base)
                    (by simp only [Function.comp, f, if_neg (not_lt_of_ge hqk_gt.le)]; exact hR_base)
                · have hE_eps := ihB (q k - L) hqk_sub_lt hqk_sub_pos k j' p q hEpq.shape
                    hj'_pos hj'_lt hj'_min hj'_spec.2 (Ordinal.add_sub_cancel_of_le hqk_gt.le).symm hEpq
                  have hE_sh := (hshW (k - j')
                    (fun s => eps0 + (p (j' + s) - L))
                    (fun s => eps0 + (q (j' + s) - L))).mpr hE_eps
                  refine E_params_prefix j' k (f ∘ p) (f ∘ q) hsh_f hj'_lt.le
                    (fun i hi => by simp [Function.comp, (hj'_min i hi).1]) ?_
                  have hge_tail : ∀ s ≤ k - j', L ≤ p (j' + s) ∧ L ≤ q (j' + s) := fun s hs => by
                    have hps : L ≤ p (j' + s) := by
                      rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
                      · simpa [← h0'] using hj'_spec.2
                      · exact hj'_spec.2.trans (hEpq.shape.left j' (j' + s) (by omega) (by omega)).le
                    exact ⟨hps, hps.trans (hEpq.shape.le (j' + s) (by omega))⟩
                  exact hE_sh.congr
                    (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_tail s hs).1])
                    (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_tail s hs).2])
        · have hcase : 0 < a 0 ∨ (0 < m ∧ a 0 = 0 ∧ b 0 = 0) := by
            rcases (zero_le : (0 : O) ≤ a 0).eq_or_lt with ha0 | ha0_pos
            · right
              have hm_pos : 0 < m := by by_contra h; exact h0 ⟨by omega, ha0.symm⟩
              have hb0_eq : b 0 = 0 := by
                by_contra hne
                have hb0_pos : 0 < b 0 := (zero_le : (0 : O) ≤ b 0).lt_of_ne' hne
                have hmove : eps0 + a 0 < eps0 + b 0 := by
                  rw [← ha0, add_zero]; simpa using add_lt_add_right hb0_pos eps0
                have hprop := eps0_mul_omega_lt_y_of_proper_move hE hm_pos hmove
                have hbm_le : eps0 + b m ≤ eps0 * ω + 2 := eps0_add_le_eps0_mul_omega_add_two (hbm ▸ hc_le)
                have hbm_eq : eps0 + b m = eps0 * ω + 2 := le_antisymm hbm_le hprop.2
                have hb0_le1 : eps0 + b 0 ≤ eps0 * ω + 1 :=
                  Order.le_of_lt_add_one (add_two_eq _ ▸ (hbm_eq ▸ hE.shape.right 0 m hm_pos le_rfl))
                have hb0_eq1 : eps0 + b 0 = eps0 * ω + 1 :=
                  le_antisymm hb0_le1 (Order.add_one_le_of_lt hprop.1)
                have hm1 : m = 1 := by
                  by_contra hne1
                  have h1m : 1 < m := by omega
                  have h1_gt : eps0 * ω + 1 < eps0 + b 1 := hb0_eq1 ▸ hE.shape.right 0 1 (by omega) h1m.le
                  have h1_lt : eps0 + b 1 < eps0 * ω + 2 := hbm_eq ▸ hE.shape.right 1 m h1m le_rfl
                  exact (Order.add_one_le_of_lt h1_gt).not_gt (add_two_eq _ ▸ h1_lt)
                subst hm1
                have ha0_lt_om : eps0 + a 0 < eps0 * ω := by
                  rw [← ha0, add_zero]; simpa using eps0_mul_nat_lt_eps0_mul_omega 1
                exact JointPinsLowerCutAlgebra.not_E_moving_below_eps0_mul_omega hE hb0_eq1 hbm_eq ha0_lt_om
              exact ⟨hm_pos, ha0.symm, hb0_eq⟩
            · exact Or.inl ha0_pos
          refine unfold_E.mpr ⟨hsh_add hsh, fun F hlow => ?_⟩
          classical
          let F_dn : Finset O :=
            insert eps0 ((F.filter (L < ·)).image (fun z => eps0 + (z - L)))
          have heps0_mem : eps0 ∈ F_dn := Finset.mem_insert_self _ _
          have h_sub : ∀ z ∈ F, L < z → eps0 + (z - L) ∈ F_dn := fun z hz hzL =>
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzL⟩, rfl⟩)
          have hlow_dn : ∀ z ∈ F_dn, z < eps0 + b m := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz
            · simpa using add_lt_add_right (hbm ▸ hc_pos) eps0
            · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
              obtain ⟨hwF, hwL⟩ := Finset.mem_filter.mp hw
              have hlt : w - L < b m := by
                rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hwL.le]; exact hlow w hwF
              exact add_lt_add_right hlt eps0
          obtain ⟨h, rh⟩ := hE.respond F_dn hlow_dn
          have hheps0 : h eps0 = eps0 := by
            rcases hcase with ha0_pos | ⟨_, ha0, hb0⟩
            · exact rh.fix eps0 heps0_mem (by simpa using add_lt_add_right ha0_pos eps0)
            · have hpin := rh.pin 0 (Nat.zero_le m) (by simpa [hb0] using heps0_mem)
              simpa [ha0, hb0] using hpin
          let f : O → O := fun z => if z < L then z else L + (h (eps0 + (z - L)) - eps0)
          have hf_mono : ∀ z ∈ F, ∀ w ∈ F, z < w → f z < f w := fun z hz w hw hzw => by
            dsimp only [f]
            by_cases hzL : z < L
            · rw [if_pos hzL]
              by_cases hwL : w < L
              · rw [if_pos hwL]; exact hzw
              · rw [if_neg hwL]; exact hzL.trans_le le_self_add
            · have hge_z := not_lt.mp hzL
              have hge_w := hge_z.trans hzw.le
              rw [if_neg hzL, if_neg (not_lt_of_ge hge_w)]
              have hsub_lt : z - L < w - L := by
                rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hge_z,
                  Ordinal.add_sub_cancel_of_le hge_w]; exact hzw
              have hz_mem : eps0 + (z - L) ∈ F_dn := by
                rcases hge_z.eq_or_lt with rfl | hgt
                · simpa using heps0_mem
                · exact h_sub z hz hgt
              have hw_mem : eps0 + (w - L) ∈ F_dn := h_sub w hw (hge_z.trans_lt hzw)
              have hhlt := rh.mono _ hz_mem _ hw_mem (add_lt_add_right hsub_lt eps0)
              have hge_hz : eps0 ≤ h (eps0 + (z - L)) := by
                rcases hge_z.eq_or_lt with rfl | hgt
                · simp [hheps0]
                · exact (hheps0 ▸ rh.mono eps0 heps0_mem _ hz_mem
                    (by simpa using add_lt_add_right (ord_sub_pos hgt) eps0)).le
              have hsub2 : h (eps0 + (z - L)) - eps0 < h (eps0 + (w - L)) - eps0 := by
                rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hge_hz,
                  Ordinal.add_sub_cancel_of_le (hge_hz.trans hhlt.le)]; exact hhlt
              exact add_lt_add_right hsub2 L
          refine ⟨f, hf_mono, ?_, ?_, ?_, ?_⟩
          · intro z hz hzlt
            dsimp only [f]
            split_ifs with hzL
            · rfl
            · have hge := not_lt.mp hzL
              have hsub_lt : z - L < a 0 := by
                rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hge]; exact hzlt
              have hz_mem : eps0 + (z - L) ∈ F_dn := by
                rcases hge.eq_or_lt with rfl | hgt
                · simpa using heps0_mem
                · exact h_sub z hz hgt
              have hfix := rh.fix _ hz_mem (add_lt_add_right hsub_lt eps0)
              rw [hfix, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel_of_le hge]
          · intro s hs hmem
            dsimp only [f]
            rw [if_neg (not_lt_of_ge (le_self_add : L ≤ L + b s)), Ordinal.add_sub_cancel]
            have hm_dn : eps0 + b s ∈ F_dn := by
              rcases (zero_le : (0 : O) ≤ b s).eq_or_lt with hbs | hbs_pos
              · simpa [← hbs] using heps0_mem
              · simpa [Ordinal.add_sub_cancel] using h_sub _ hmem (by simpa using add_lt_add_right hbs_pos L)
            rw [rh.pin s hs hm_dn, Ordinal.add_sub_cancel]
          · intro z hz
            dsimp only [f]
            split_ifs with hzL
            · exact hzL.trans_le le_self_add
            · have hge := not_lt.mp hzL
              have hz_mem : eps0 + (z - L) ∈ F_dn := by
                rcases hge.eq_or_lt with rfl | hgt
                · simpa using heps0_mem
                · exact h_sub z hz hgt
              have hhb := rh.bound _ hz_mem
              have hge_hz : eps0 ≤ h (eps0 + (z - L)) := by
                rcases hge.eq_or_lt with rfl | hgt
                · simp [hheps0]
                · exact (hheps0 ▸ rh.mono eps0 heps0_mem _ hz_mem
                    (by simpa using add_lt_add_right (ord_sub_pos hgt) eps0)).le
              have hsub_lt : h (eps0 + (z - L)) - eps0 < a m := by
                rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hge_hz]; exact hhb
              exact add_lt_add_right hsub_lt L
          · intro k p q hEpq inF
            have hsh_f : Shape k (f ∘ p) (f ∘ q) := shape_map hf_mono hEpq.shape inF
            rcases lt_trichotomy (q k) L with hqk_lt | hqk_eq | hqk_gt
            · have hlt_all : ∀ i ≤ k, p i < L ∧ q i < L := fun i hi => by
                have hqi : q i < L := by
                  rcases hi.eq_or_lt with rfl | hlt
                  · exact hqk_lt
                  · exact (hEpq.shape.right i k hlt le_rfl).trans hqk_lt
                exact ⟨(hEpq.shape.le i hi).trans_lt hqi, hqi⟩
              exact hEpq.congr (fun i hi => (if_pos (hlt_all i hi).1).symm)
                (fun i hi => (if_pos (hlt_all i hi).2).symm)
            · have heq := row_eq_at_limit_of_walls hcof hEpq hqk_eq
              exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => congrArg f (heq i hi))
            · have ⟨hpk_ge, hfix_lt⟩ := hbelow_L hEpq hqk_gt
              have hqk_sub_pos : 0 < q k - L := ord_sub_pos hqk_gt
              have hqk_sub_lt : q k - L < c := by
                rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hqk_gt.le]
                exact hbm ▸ hlow (q k) (inF k le_rfl).2
              have hfqk_gt : L < f (q k) := by
                dsimp only [f]; rw [if_neg (not_lt_of_ge hqk_gt.le)]
                have hhgt : eps0 < h (eps0 + (q k - L)) :=
                  hheps0.ge.trans_lt (rh.mono eps0 heps0_mem _ (h_sub (q k) (inF k le_rfl).2 hqk_gt)
                    (by simpa using add_lt_add_right hqk_sub_pos eps0))
                simpa using add_lt_add_right (ord_sub_pos hhgt) L
              have hfqk_lt_c : f (q k) - L < c := by
                dsimp only [f]; rw [if_neg (not_lt_of_ge hqk_gt.le), Ordinal.add_sub_cancel]
                have hhb := rh.bound _ (h_sub (q k) (inF k le_rfl).2 hqk_gt)
                have hge_hq : eps0 ≤ h (eps0 + (q k - L)) :=
                  hheps0.ge.trans (rh.mono eps0 heps0_mem _ (h_sub (q k) (inF k le_rfl).2 hqk_gt)
                    (by simpa using add_lt_add_right hqk_sub_pos eps0)).le
                rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hge_hq]
                exact hhb.trans_le (add_le_add_right (hbm ▸ hsh.le m le_rfl) eps0)
              have hex : ∃ j', j' ≤ k ∧ L ≤ p j' := ⟨k, le_rfl, hpk_ge⟩
              set j' := Nat.find hex
              have hj'_spec : j' ≤ k ∧ L ≤ p j' := Nat.find_spec hex
              have hj'_min : ∀ i < j', p i = q i ∧ q i < L := fun i hi => by
                have hpi_lt : p i < L := by
                  by_contra! hge
                  exact Nat.find_min hex hi ⟨hi.le.trans hj'_spec.1, hge⟩
                have hqi_lt : q i < L := by
                  by_contra! hge
                  obtain ⟨w', pw', w'L, W'⟩ := hcof (p i) hpi_lt
                  exact (hpi_lt.trans_le hge).ne ((W'.split hEpq (w'L.trans hqk_gt)).2 i (hi.le.trans hj'_spec.1) pw')
                exact ⟨hfix_lt i (hi.trans_le hj'_spec.1) hqi_lt, hqi_lt⟩
              rcases (Nat.zero_le j').eq_or_lt with hj'0 | hj'_pos
              · have hp0_ge : L ≤ p 0 := hj'0 ▸ hj'_spec.2
                have hge_all : ∀ s ≤ k, L ≤ p s ∧ L ≤ q s := fun s hs => by
                  have hps : L ≤ p s := by
                    rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
                    · exact h0' ▸ hp0_ge
                    · exact hp0_ge.trans (hEpq.shape.left 0 s hpos hs).le
                  exact ⟨hps, hps.trans (hEpq.shape.le s hs)⟩
                let a' : ℕ → O := fun s => p s - L
                let b' : ℕ → O := fun s => q s - L
                have hsh' : Shape k a' b' :=
                  ⟨fun s t hst ht => by
                     rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).1,
                       Ordinal.add_sub_cancel_of_le (hge_all t ht).1]; exact hEpq.shape.left s t hst ht,
                   fun s t hst ht => by
                     rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).2,
                       Ordinal.add_sub_cancel_of_le (hge_all t ht).2]; exact hEpq.shape.right s t hst ht,
                   fun s hs => by
                     rw [← add_le_add_iff_left L, Ordinal.add_sub_cancel_of_le (hge_all s hs).1,
                       Ordinal.add_sub_cancel_of_le (hge_all s hs).2]; exact hEpq.shape.le s hs⟩
                have hE_L : E k (fun s => L + a' s) (fun s => L + b' s) :=
                  hEpq.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).1).symm)
                    (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).2).symm)
                have hE_eps := (ihA (q k - L) hqk_sub_lt hqk_sub_pos k a' b' hsh' rfl).mp hE_L
                have hE_h := rh.keep k (fun s => eps0 + a' s) (fun s => eps0 + b' s) hE_eps (fun s hs => by
                  refine ⟨?_, ?_⟩
                  · rcases (hge_all s hs).1.eq_or_lt with heq | hgt
                    · simpa [a', ← heq] using heps0_mem
                    · exact h_sub (p s) (inF s hs).1 hgt
                  · rcases (hge_all s hs).2.eq_or_lt with heq | hgt
                    · simpa [b', ← heq] using heps0_mem
                    · exact h_sub (q s) (inF s hs).2 hgt)
                have hh_ge : ∀ s ≤ k, eps0 ≤ h (eps0 + a' s) ∧ eps0 ≤ h (eps0 + b' s) := fun s hs => by
                  have h1 : eps0 ≤ h (eps0 + a' s) := by
                    rcases (hge_all s hs).1.eq_or_lt with heq | hgt
                    · simp [a', ← heq, hheps0]
                    · exact (hheps0 ▸ rh.mono eps0 heps0_mem _ (h_sub (p s) (inF s hs).1 hgt)
                        (by simpa using add_lt_add_right (ord_sub_pos hgt) eps0)).le
                  exact ⟨h1, h1.trans (hE_h.shape.le s hs)⟩
                let a'' : ℕ → O := fun s => h (eps0 + a' s) - eps0
                let b'' : ℕ → O := fun s => h (eps0 + b' s) - eps0
                have hsh'' : Shape k a'' b'' :=
                  ⟨fun s t hst ht => by
                     rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le (hh_ge s (hst.le.trans ht)).1,
                       Ordinal.add_sub_cancel_of_le (hh_ge t ht).1]; exact hE_h.shape.left s t hst ht,
                   fun s t hst ht => by
                     rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le (hh_ge s (hst.le.trans ht)).2,
                       Ordinal.add_sub_cancel_of_le (hh_ge t ht).2]; exact hE_h.shape.right s t hst ht,
                   fun s hs => by
                     rw [← add_le_add_iff_left eps0, Ordinal.add_sub_cancel_of_le (hh_ge s hs).1,
                       Ordinal.add_sub_cancel_of_le (hh_ge s hs).2]; exact hE_h.shape.le s hs⟩
                have hb''_eq : b'' k = f (q k) - L := by simp [b'', b', f, not_lt_of_ge hqk_gt.le]
                have hE_eps2 : E k (fun s => eps0 + a'' s) (fun s => eps0 + b'' s) :=
                  hE_h.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hh_ge s hs).1).symm)
                    (fun s hs => (Ordinal.add_sub_cancel_of_le (hh_ge s hs).2).symm)
                have hE_L2 := (ihA (f (q k) - L) hfqk_lt_c (ord_sub_pos hfqk_gt) k a'' b'' hsh'' hb''_eq).mpr hE_eps2
                exact hE_L2.congr
                  (fun s hs => by simp [Function.comp, f, not_lt_of_ge (hge_all s hs).1, a'', a'])
                  (fun s hs => by simp [Function.comp, f, not_lt_of_ge (hge_all s hs).2, b'', b'])
              · rcases hj'_spec.1.eq_or_lt with hj'_eq | hj'_lt
                · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
                  have hR_L : Reach L (f (q (k' + 1))) := by
                    have hR := hreach_L_lt (f (q (k' + 1)) - L) hfqk_lt_c (ord_sub_pos hfqk_gt)
                    rwa [Ordinal.add_sub_cancel_of_le hfqk_gt.le] at hR
                  have hqk'_lt_L : q k' < L := (hj'_min k' (by omega)).2
                  exact E_of_reach_between hsh_f
                    (fun i hi => by simp [Function.comp, (hj'_min i (by omega)).1])
                    (by simp [Function.comp, f, hqk'_lt_L])
                    (by simp [Function.comp, f, not_lt_of_ge hpk_ge]) hR_L
                · have hE_eps := ihB (q k - L) hqk_sub_lt hqk_sub_pos k j' p q hEpq.shape
                    hj'_pos hj'_lt hj'_min hj'_spec.2 (Ordinal.add_sub_cancel_of_le hqk_gt.le).symm hEpq
                  have hge_tail : ∀ s ≤ k - j', L ≤ p (j' + s) ∧ L ≤ q (j' + s) := fun s hs => by
                    have hps : L ≤ p (j' + s) := by
                      rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
                      · simpa [← h0'] using hj'_spec.2
                      · exact hj'_spec.2.trans (hEpq.shape.left j' (j' + s) (by omega) (by omega)).le
                    exact ⟨hps, hps.trans (hEpq.shape.le (j' + s) (by omega))⟩
                  have hE_h := rh.keep (k - j')
                    (fun s => eps0 + (p (j' + s) - L))
                    (fun s => eps0 + (q (j' + s) - L)) hE_eps (fun s hs => by
                      refine ⟨?_, ?_⟩
                      · rcases (hge_tail s hs).1.eq_or_lt with heq | hgt
                        · simpa [← heq] using heps0_mem
                        · exact h_sub (p (j' + s)) (inF (j' + s) (by omega)).1 hgt
                      · rcases (hge_tail s hs).2.eq_or_lt with heq | hgt
                        · simpa [← heq] using heps0_mem
                        · exact h_sub (q (j' + s)) (inF (j' + s) (by omega)).2 hgt)
                  have hh_ge : ∀ s ≤ k - j',
                      eps0 ≤ h (eps0 + (p (j' + s) - L)) ∧ eps0 ≤ h (eps0 + (q (j' + s) - L)) := fun s hs => by
                    have h1 : eps0 ≤ h (eps0 + (p (j' + s) - L)) := by
                      rcases (hge_tail s hs).1.eq_or_lt with heq | hgt
                      · simp [← heq, hheps0]
                      · exact (hheps0 ▸ rh.mono eps0 heps0_mem _ (h_sub (p (j' + s)) (inF (j' + s) (by omega)).1 hgt)
                          (by simpa using add_lt_add_right (ord_sub_pos hgt) eps0)).le
                    exact ⟨h1, h1.trans (hE_h.shape.le s hs)⟩
                  let a'' : ℕ → O := fun s => h (eps0 + (p (j' + s) - L)) - eps0
                  let b'' : ℕ → O := fun s => h (eps0 + (q (j' + s) - L)) - eps0
                  have hsh'' : Shape (k - j') a'' b'' :=
                    ⟨fun s t hst ht => by
                       rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le (hh_ge s (hst.le.trans ht)).1,
                         Ordinal.add_sub_cancel_of_le (hh_ge t ht).1]; exact hE_h.shape.left s t hst ht,
                     fun s t hst ht => by
                       rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le (hh_ge s (hst.le.trans ht)).2,
                         Ordinal.add_sub_cancel_of_le (hh_ge t ht).2]; exact hE_h.shape.right s t hst ht,
                     fun s hs => by
                       rw [← add_le_add_iff_left eps0, Ordinal.add_sub_cancel_of_le (hh_ge s hs).1,
                         Ordinal.add_sub_cancel_of_le (hh_ge s hs).2]; exact hE_h.shape.le s hs⟩
                  have hb''_eq : b'' (k - j') = f (q k) - L := by
                    dsimp only [b'']; rw [show j' + (k - j') = k by omega]; simp [f, not_lt_of_ge hqk_gt.le]
                  have hE_eps2 : E (k - j') (fun s => eps0 + a'' s) (fun s => eps0 + b'' s) :=
                    hE_h.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hh_ge s hs).1).symm)
                      (fun s hs => (Ordinal.add_sub_cancel_of_le (hh_ge s hs).2).symm)
                  have hE_L2 := (ihA (f (q k) - L) hfqk_lt_c (ord_sub_pos hfqk_gt) (k - j') a'' b'' hsh'' hb''_eq).mpr hE_eps2
                  refine E_params_prefix j' k (f ∘ p) (f ∘ q) hsh_f hj'_lt.le
                    (fun i hi => by simp [Function.comp, (hj'_min i hi).1]) ?_
                  exact hE_L2.congr
                    (fun s hs => by simp [Function.comp, f, not_lt_of_ge (hge_tail s hs).1, a''])
                    (fun s hs => by simp [Function.comp, f, not_lt_of_ge (hge_tail s hs).2, b''])
    · -- PART B: Pin-dropping at `c` (`0 < j < n`).
      intro n j u v hsh hj_pos hj_lt hfix huj hvn hE
      set m := n - j with hm_def
      have hm_pos : 0 < m := by omega
      have hge_tail : ∀ s ≤ m, L ≤ u (j + s) ∧ L ≤ v (j + s) := fun s hs => by
        have hus : L ≤ u (j + s) := by
          rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
          · simpa [← h0'] using huj
          · exact huj.trans (hsh.left j (j + s) (by omega) (by omega)).le
        exact ⟨hus, hus.trans (hsh.le (j + s) (by omega))⟩
      let a : ℕ → O := fun s => u (j + s) - L
      let b : ℕ → O := fun s => v (j + s) - L
      have hbm : b m = c := by
        dsimp only [b]; rw [show j + m = n by omega, hvn, Ordinal.add_sub_cancel]
      have hsh_ab : Shape m a b :=
        ⟨fun s t hst ht => by
           rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le (hge_tail s (hst.le.trans ht)).1,
             Ordinal.add_sub_cancel_of_le (hge_tail t ht).1]; exact hsh.left (j + s) (j + t) (by omega) (by omega),
         fun s t hst ht => by
           rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le (hge_tail s (hst.le.trans ht)).2,
             Ordinal.add_sub_cancel_of_le (hge_tail t ht).2]; exact hsh.right (j + s) (j + t) (by omega) (by omega),
         fun s hs => by
           rw [← add_le_add_iff_left L, Ordinal.add_sub_cancel_of_le (hge_tail s hs).1,
             Ordinal.add_sub_cancel_of_le (hge_tail s hs).2]; exact hsh.le (j + s) (by omega)⟩
      have hsh_cons : Shape (m + 1) (cons 0 (fun s => eps0 + a s)) (cons 0 (fun s => eps0 + b s)) :=
        ⟨fun s t hst ht => by
           cases s with
           | zero =>
             cases t with
             | zero => omega
             | succ t' => simpa [cons] using eps0_pos.trans_le le_self_add
           | succ s' =>
             cases t with
             | zero => omega
             | succ t' => simpa [cons] using add_lt_add_right (hsh_ab.left s' t' (by omega) (by omega)) eps0,
         fun s t hst ht => by
           cases s with
           | zero =>
             cases t with
             | zero => omega
             | succ t' => simpa [cons] using eps0_pos.trans_le le_self_add
           | succ s' =>
             cases t with
             | zero => omega
             | succ t' => simpa [cons] using add_lt_add_right (hsh_ab.right s' t' (by omega) (by omega)) eps0,
         fun s hs => by
           cases s with
           | zero => simp [cons]
           | succ s' => simpa [cons] using add_le_add_right (hsh_ab.le s' (by omega)) eps0⟩
      have hE_cons : E (m + 1) (cons 0 (fun s => eps0 + a s)) (cons 0 (fun s => eps0 + b s)) := by
        refine unfold_E.mpr ⟨hsh_cons, fun F hlow => ?_⟩
        classical
        let F_lift : Finset O :=
          insert L (insert (v j) ((F.filter (eps0 < ·)).image (fun z => L + (z - eps0))))
        have hL_mem : L ∈ F_lift := Finset.mem_insert_self _ _
        have hvj_mem : v j ∈ F_lift := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have h_sub : ∀ z ∈ F, eps0 < z → L + (z - eps0) ∈ F_lift := fun z hz hze =>
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hze⟩, rfl⟩))
        have hlow_lift : ∀ z ∈ F_lift, z < v n := fun z hz => by
          rw [hvn]
          rcases Finset.mem_insert.mp hz with h | hz
          · rw [h]; simpa using add_lt_add_right hc_pos L
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hvn ▸ hsh.right j n hj_lt le_rfl
            · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
              obtain ⟨hwF, hwe⟩ := Finset.mem_filter.mp hw
              have hlt : w - eps0 < c := by
                rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hwe.le]
                simpa [cons, hbm] using hlow w hwF
              exact add_lt_add_right hlt L
        obtain ⟨f, rf⟩ := hE.respond F_lift hlow_lift
        have hfvj : f (v j) = u j := rf.pin j hj_lt.le hvj_mem
        have hfL_ge : L ≤ f L := by
          rcases (hge_tail 0 (Nat.zero_le m)).2.eq_or_lt with hLvj | hLvj_lt
          · have hLvj' : L = v j := by simpa using hLvj
            rw [← hLvj'] at hfvj
            rw [hfvj]; exact huj
          · have hLvj' : L < v j := by simpa using hLvj_lt
            have hsub_pos : 0 < v j - L := ord_sub_pos hLvj'
            have hsub_lt : v j - L < c := by
              rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hLvj'.le, ← hvn]
              exact hsh.right j n hj_lt le_rfl
            have hR_Lvj : Reach L (v j) := by
              have hR := hreach_L_lt (v j - L) hsub_lt hsub_pos
              rwa [Ordinal.add_sub_cancel_of_le hLvj'.le] at hR
            have hR_f : Reach (f L) (u j) :=
              (rf.keep 0 (fun _ => L) (fun _ => v j) hR_Lvj (fun _ _ => ⟨hL_mem, hvj_mem⟩)).congr
                (fun _ _ => rfl) (fun _ _ => hfvj)
            by_contra! hlt
            obtain ⟨w, fLw, wL, W⟩ := hcof (f L) hlt
            exact hardWall_of_wall W (f L) fLw (u j) (wL.trans_le huj) hR_f
        let h : O → O := fun z => if z ≤ eps0 then z else eps0 + (f (L + (z - eps0)) - L)
        have hf_bound_c : ∀ z ∈ F_lift, f z < L + c := fun z hz =>
          (rf.bound z hz).trans_le (hvn ▸ hsh.le n le_rfl)
        have hh_mono : ∀ z ∈ F, ∀ w ∈ F, z < w → h z < h w := fun z hz w hw hzw => by
          dsimp only [h]
          by_cases hze : z ≤ eps0
          · rw [if_pos hze]
            by_cases hwe : w ≤ eps0
            · rw [if_pos hwe]; exact hzw
            · rw [if_neg hwe]
              have hw_gt := not_le.mp hwe
              have hflt : L < f (L + (w - eps0)) :=
                hfL_ge.trans_lt (rf.mono L hL_mem _ (h_sub w hw hw_gt)
                  (by simpa using add_lt_add_right (ord_sub_pos hw_gt) L))
              exact hze.trans_lt (by simpa using add_lt_add_right (ord_sub_pos hflt) eps0)
          · have hz_gt := not_le.mp hze
            have hw_gt := hz_gt.trans hzw
            rw [if_neg hze, if_neg (not_le_of_gt hw_gt)]
            have hsub_lt : z - eps0 < w - eps0 := by
              rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hz_gt.le,
                Ordinal.add_sub_cancel_of_le hw_gt.le]; exact hzw
            have hflt := rf.mono _ (h_sub z hz hz_gt) _ (h_sub w hw hw_gt) (add_lt_add_right hsub_lt L)
            have hge_z : L ≤ f (L + (z - eps0)) :=
              hfL_ge.trans (rf.mono L hL_mem _ (h_sub z hz hz_gt)
                (by simpa using add_lt_add_right (ord_sub_pos hz_gt) L)).le
            have hsub2 : f (L + (z - eps0)) - L < f (L + (w - eps0)) - L := by
              rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hge_z,
                Ordinal.add_sub_cancel_of_le (hge_z.trans hflt.le)]; exact hflt
            exact add_lt_add_right hsub2 eps0
        refine ⟨h, hh_mono, fun _ _ hzlt => absurd hzlt (not_lt_of_ge zero_le), ?_, ?_,
          keep_L_to_eps0 hc_le ihA (fun z hz => by simpa [cons, hbm] using hlow z hz)
            hL_mem h_sub hfL_ge rf.mono hf_bound_c rf.keep⟩
        · intro i hi hmem
          cases i with
          | zero => simp [cons, h, eps0_pos.le]
          | succ s =>
            have hsm : s ≤ m := by omega
            dsimp only [cons, h] at hmem ⊢
            rcases (zero_le : (0 : O) ≤ b s).eq_or_lt with hbs | hbs_pos
            · have has : a s = 0 := le_antisymm ((hsh_ab.le s hsm).trans hbs.symm.le) zero_le
              simp [← hbs, has]
            · have hgt : eps0 < eps0 + b s := by simpa using add_lt_add_right hbs_pos eps0
              rw [if_neg (not_le_of_gt hgt), Ordinal.add_sub_cancel]
              have hv_eq : L + b s = v (j + s) := Ordinal.add_sub_cancel_of_le (hge_tail s hsm).2
              have hu_eq : L + a s = u (j + s) := Ordinal.add_sub_cancel_of_le (hge_tail s hsm).1
              have hmem_lift : v (j + s) ∈ F_lift := by
                rw [← hv_eq]; simpa [Ordinal.add_sub_cancel] using h_sub _ hmem hgt
              have hpin := rf.pin (j + s) (by omega) hmem_lift
              rw [hv_eq, hpin, ← hu_eq, Ordinal.add_sub_cancel]
        · intro z hz
          dsimp only [cons, h]
          split_ifs with hze
          · have ham_pos : 0 < a m := (zero_le : (0 : O) ≤ a 0).trans_lt (hsh_ab.left 0 m hm_pos le_rfl)
            exact hze.trans_lt (by simpa using add_lt_add_right ham_pos eps0)
          · have hz_gt := not_le.mp hze
            have hfb := rf.bound _ (h_sub z hz hz_gt)
            have hge : L ≤ f (L + (z - eps0)) :=
              hfL_ge.trans (rf.mono L hL_mem _ (h_sub z hz hz_gt)
                (by simpa using add_lt_add_right (ord_sub_pos hz_gt) L)).le
            have hun_eq : L + a m = u n := by
              dsimp only [a]; rw [show j + m = n by omega]
              exact Ordinal.add_sub_cancel_of_le (by simpa [show j + m = n by omega] using (hge_tail m le_rfl).1)
            have hsub_lt : f (L + (z - eps0)) - L < a m := by
              rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hge, hun_eq]; exact hfb
            exact add_lt_add_right hsub_lt eps0
      have hdrop := E_drop_prefix_lt_eps0 hE_cons (by omega : 1 < m + 1)
        (by simp [cons]) (by simpa [cons, hbm] using eps0_add_le_eps0_mul_omega_add_two hc_le)
      rw [Nat.add_sub_cancel] at hdrop
      exact hdrop.congr (fun s _ => by simp [cons, Nat.add_comm, a]) (fun s _ => by simp [cons, Nat.add_comm, b])

/-- Exact equivalence between `E` on `[L, L + ε₀ · ω + 2]` and `E` on `[ε₀, ε₀ · ω + 2]`
for any `ClosedUnderD L`. -/
theorem E_L_iff_eps0 {L : O} (hL : ClosedUnderD L) {m : ℕ} {a b : ℕ → O} (hsh : Shape m a b)
    (hb_pos : 0 < b m) (hb_le : b m ≤ eps0 * ω + 2) :
    E m (fun s => L + a s) (fun s => L + b s) ↔
    E m (fun s => eps0 + a s) (fun s => eps0 + b s) :=
  (E_L_iff_eps0_joint hL (b m) hb_le hb_pos).1 m a b hsh rfl

/-- Pin-dropping for `E`-rows with roof in `(L, L + ε₀ · ω + 2]` and pins `< L`. -/
theorem E_L_drop_pin {L : O} (hL : ClosedUnderD L) {n j : ℕ} {u v : ℕ → O} (hsh : Shape n u v)
    (hj_pos : 0 < j) (hj_lt : j < n) (hfix : ∀ i < j, u i = v i ∧ v i < L) (huj : L ≤ u j)
    (hvn_gt : L < v n) (hvn_le : v n ≤ L + (eps0 * ω + 2)) (hE : E n u v) :
    E (n - j) (fun s => eps0 + (u (j + s) - L)) (fun s => eps0 + (v (j + s) - L)) := by
  have hsub_pos : 0 < v n - L := ord_sub_pos hvn_gt
  have hsub_le : v n - L ≤ eps0 * ω + 2 := by
    rw [← add_le_add_iff_left L, Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact hvn_le
  exact (E_L_iff_eps0_joint hL (v n - L) hsub_le hsub_pos).2 n j u v hsh hj_pos hj_lt hfix huj
    (Ordinal.add_sub_cancel_of_le hvn_gt.le).symm hE

/-- For any `ClosedUnderD L`, `Reach L (L + D)` holds unconditionally. -/
theorem reach_L_add_D {L : O} (hL : ClosedUnderD L) : Reach L (L + D) := by
  classical
  have hcof := hL.walls_cofinal
  have hsh : Shape 0 (fun _ => L) (fun _ => L + D) :=
    ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => le_self_add⟩
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  obtain ⟨w, hw_bound, hW, hw_D_lt⟩ :=
    hL.finset_bound (F.filter (· < L)) (fun z hz => (Finset.mem_filter.mp hz).2)
  set base : O := w + 1
  have hshW := wall_shift hW
  let f : O → O := fun z => if z < L then z else base + (eps0 + (z - L))
  have hf_mono : ∀ z ∈ F, ∀ u ∈ F, z < u → f z < f u := fun z hz u hu hzu => by
    dsimp only [f]
    split_ifs with hzL huL huL
    · exact hzu
    · exact (hw_bound z (Finset.mem_filter.mpr ⟨hz, hzL⟩)).trans_lt
        ((lt_add_one w).trans_le le_self_add)
    · exact absurd (hzu.trans huL) hzL
    · have hz_ge := not_lt.mp hzL
      have hu_ge := not_lt.mp huL
      have hsub : z - L < u - L := by
        rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hz_ge,
          Ordinal.add_sub_cancel_of_le hu_ge]; exact hzu
      exact add_lt_add_right (add_lt_add_right hsub eps0) base
  have hbelow_L : ∀ {k : ℕ} {p q : ℕ → O}, E k p q → L < q k →
      L ≤ p k ∧ ∀ i ≤ k, p i < L → p i = q i := by
    intro k p q hEpq hqk_gt
    refine ⟨?_, fun i hi hpi => ?_⟩
    · by_contra! hlt
      obtain ⟨w', pw', w'L, W'⟩ := hcof (p k) hlt
      exact (W'.split hEpq (w'L.trans hqk_gt)).1.not_ge pw'
    · obtain ⟨w', pw', w'L, W'⟩ := hcof (p i) hpi
      exact (W'.split hEpq (w'L.trans hqk_gt)).2 i hi pw'
  refine ⟨f, hf_mono, fun z _ hzL => if_pos hzL,
    fun i hi hmem => by obtain rfl := Nat.le_zero.mp hi; exact absurd (hlow _ hmem) (lt_irrefl _),
    ?_, ?_⟩
  · intro z hz
    dsimp only [f]
    split_ifs with hzL
    · exact hzL
    · have hz_ge := not_lt.mp hzL
      have hsub_le : z - L ≤ eps0 * ω + 2 := by
        have hlt : z - L < D := by
          rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hz_ge]; exact hlow z hz
        rw [D_eq] at hlt; exact Order.le_of_lt_add_one hlt
      exact (add_lt_add_right (eps0_add_lt_D hsub_le) base).trans hw_D_lt
  · intro k p q hEpq inF
    have hsh_f : Shape k (f ∘ p) (f ∘ q) := shape_map hf_mono hEpq.shape inF
    rcases lt_trichotomy (q k) L with hqk_lt | hqk_eq | hqk_gt
    · have hlt_all : ∀ i ≤ k, p i < L ∧ q i < L := fun i hi => by
        have hqi : q i < L := by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hqk_lt
          · exact (hEpq.shape.right i k hlt le_rfl).trans hqk_lt
        exact ⟨(hEpq.shape.le i hi).trans_lt hqi, hqi⟩
      exact hEpq.congr (fun i hi => (if_pos (hlt_all i hi).1).symm)
        (fun i hi => (if_pos (hlt_all i hi).2).symm)
    · have heq := row_eq_at_limit_of_walls hcof hEpq hqk_eq
      exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => congrArg f (heq i hi))
    · have ⟨hpk_ge, hfix_lt⟩ := hbelow_L hEpq hqk_gt
      have hqk_sub_pos : 0 < q k - L := ord_sub_pos hqk_gt
      have hqk_sub_le : q k - L ≤ eps0 * ω + 2 := by
        have hlt : q k - L < D := by
          rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hqk_gt.le]
          exact hlow (q k) (inF k le_rfl).2
        rw [D_eq] at hlt; exact Order.le_of_lt_add_one hlt
      have hqk_le_top : q k ≤ L + (eps0 * ω + 2) := by
        rw [← Ordinal.add_sub_cancel_of_le hqk_gt.le]; exact add_le_add_right hqk_sub_le L
      have hex : ∃ j', j' ≤ k ∧ L ≤ p j' := ⟨k, le_rfl, hpk_ge⟩
      set j' := Nat.find hex
      have hj'_spec : j' ≤ k ∧ L ≤ p j' := Nat.find_spec hex
      have hj'_min : ∀ i < j', p i = q i ∧ q i < L := fun i hi => by
        have hpi_lt : p i < L := by
          by_contra! hge
          exact Nat.find_min hex hi ⟨hi.le.trans hj'_spec.1, hge⟩
        have heq := hfix_lt i (hi.le.trans hj'_spec.1) hpi_lt
        exact ⟨heq, heq ▸ hpi_lt⟩
      rcases (Nat.zero_le j').eq_or_lt with hj'0 | hj'_pos
      · have hp0_ge : L ≤ p 0 := hj'0 ▸ hj'_spec.2
        have hge_all : ∀ s ≤ k, L ≤ p s ∧ L ≤ q s := fun s hs => by
          have hps : L ≤ p s := by
            rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
            · exact h0' ▸ hp0_ge
            · exact hp0_ge.trans (hEpq.shape.left 0 s hpos hs).le
          exact ⟨hps, hps.trans (hEpq.shape.le s hs)⟩
        let a' : ℕ → O := fun s => p s - L
        let b' : ℕ → O := fun s => q s - L
        have hsh' : Shape k a' b' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).1,
               Ordinal.add_sub_cancel_of_le (hge_all t ht).1]; exact hEpq.shape.left s t hst ht,
           fun s t hst ht => by
             rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).2,
               Ordinal.add_sub_cancel_of_le (hge_all t ht).2]; exact hEpq.shape.right s t hst ht,
           fun s hs => by
             rw [← add_le_add_iff_left L, Ordinal.add_sub_cancel_of_le (hge_all s hs).1,
               Ordinal.add_sub_cancel_of_le (hge_all s hs).2]; exact hEpq.shape.le s hs⟩
        have hE_L : E k (fun s => L + a' s) (fun s => L + b' s) :=
          hEpq.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).1).symm)
            (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).2).symm)
        have hE_eps := (E_L_iff_eps0 hL hsh' hqk_sub_pos hqk_sub_le).mp hE_L
        have hE_sh := (hshW k (fun s => eps0 + a' s) (fun s => eps0 + b' s)).mpr hE_eps
        exact hE_sh.congr
          (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_all s hs).1, a'])
          (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_all s hs).2, b'])
      · rcases hj'_spec.1.eq_or_lt with hj'_eq | hj'_lt
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have hR_base : Reach (base + eps0) (base + (eps0 + (q (k' + 1) - L))) := by
            have hR := Reach.lower reach_eps0_to_eps0_mul_omega_add_two le_self_add
              (eps0_add_le_eps0_mul_omega_add_two hqk_sub_le)
            exact (hshW 0 (fun _ => eps0) (fun _ => eps0 + (q (k' + 1) - L))).mpr hR
          have hqk'_lt_L : q k' < L := (hj'_min k' (by omega)).2
          exact E_of_reach_between (r := base + eps0) hsh_f
            (fun i hi => by simp [Function.comp, (hj'_min i (by omega)).1])
            (by
              simp only [Function.comp, f, if_pos hqk'_lt_L]
              exact (hw_bound (q k') (Finset.mem_filter.mpr ⟨(inF k' (Nat.le_succ k')).2, hqk'_lt_L⟩)).trans_lt
                ((lt_add_one w).trans_le le_self_add))
            (by simp only [Function.comp, f, if_neg (not_lt_of_ge hpk_ge)]; exact add_le_add_right le_self_add base)
            (by simp only [Function.comp, f, if_neg (not_lt_of_ge hqk_gt.le)]; exact hR_base)
        · have hE_eps := E_L_drop_pin hL hEpq.shape hj'_pos hj'_lt hj'_min hj'_spec.2
            hqk_gt hqk_le_top hEpq
          have hE_sh := (hshW (k - j')
            (fun s => eps0 + (p (j' + s) - L))
            (fun s => eps0 + (q (j' + s) - L))).mpr hE_eps
          refine E_params_prefix j' k (f ∘ p) (f ∘ q) hsh_f hj'_lt.le
            (fun i hi => by simp [Function.comp, (hj'_min i hi).1]) ?_
          have hge_tail : ∀ s ≤ k - j', L ≤ p (j' + s) ∧ L ≤ q (j' + s) := fun s hs => by
            have hps : L ≤ p (j' + s) := by
              rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
              · simpa [← h0'] using hj'_spec.2
              · exact hj'_spec.2.trans (hEpq.shape.left j' (j' + s) (by omega) (by omega)).le
            exact ⟨hps, hps.trans (hEpq.shape.le (j' + s) (by omega))⟩
          exact hE_sh.congr
            (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_tail s hs).1])
            (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_tail s hs).2])

/-- The shifted shift-row `E 1 (L + ε₀ · ω, L + ε₀ · ω + 1) (L + ε₀ · ω + 1, L + ε₀ · ω + 2)`. -/
theorem shiftRow_L {L : O} (hL : ClosedUnderD L) :
    E 1 (fun i => if i = 0 then L + eps0 * ω else L + (eps0 * ω + 1))
        (fun i => if i = 0 then L + (eps0 * ω + 1) else L + (eps0 * ω + 2)) := by
  let a : ℕ → O := fun i => if i = 0 then eps0 * ω else eps0 * ω + 1
  let b : ℕ → O := fun i => if i = 0 then eps0 * ω + 1 else eps0 * ω + 2
  have hsh : Shape 1 a b := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      simp [a]
    · intro i j hij hj
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      simp only [b, ↓reduceIte, one_ne_zero]; rw [add_two_eq]; exact lt_add_one _
    · intro i hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [a, b, (lt_add_one _).le]
      · simp only [a, b, one_ne_zero, ↓reduceIte]; rw [add_two_eq]; exact (lt_add_one _).le
  have hbm_pos : 0 < b 1 := by
    simp only [b, one_ne_zero, ↓reduceIte]
    exact eps0_mul_omega_pos.trans (by rw [add_two_eq]; exact (lt_add_one _).trans (lt_add_one _))
  have hE_eps : E 1 (fun s => eps0 + a s) (fun s => eps0 + b s) :=
    shiftRow_eps0_mul_omega.congr
      (fun i hi => by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · simp [a, eps0_add_eps0_mul_omega]
        · simp [a, ← add_assoc, eps0_add_eps0_mul_omega])
      (fun i hi => by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · simp [b, ← add_assoc, eps0_add_eps0_mul_omega]
        · simp [b, ← add_assoc, eps0_add_eps0_mul_omega])
  have hE_L := (E_L_iff_eps0 hL hsh hbm_pos (by simp [b])).mpr hE_eps
  exact hE_L.congr
    (fun i hi => by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [a])
    (fun i hi => by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [b])

theorem not_guard_between_L {L : O} (hL : ClosedUnderD L) {t : O} (hLt : L ≤ t) (ht : t < L + D) :
    ¬ Guard t t := by
  rintro ⟨V, tV, hV, gd⟩
  obtain ⟨f, rf⟩ := (reach_L_add_D hL).respond V (fun z hz => (hV z hz).trans_lt ht)
  exact ((gd f (posMap_of_response rf)).trans_lt (rf.bound t tV)).not_ge hLt

theorem not_hardWallE_between_L {L : O} (hL : ClosedUnderD L) {t : O} (hLt : L ≤ t) (ht : t < L + D) :
    ¬ HardWallE t :=
  fun hW => hW L hLt (L + D) ht (reach_L_add_D hL)

theorem not_wall_between_L {L : O} (hL : ClosedUnderD L) {t : O} (hLt : L ≤ t) (ht : t < L + D) :
    ¬ Wall t :=
  fun hW => not_guard_between_L hL hLt ht hW.top

/-- **No-crossing lemma at any `ClosedUnderD L`:**
No row `E k u v` with roof `> L` can move an interior entry `u i ≤ L` to `v i ∈ (L, L + D]`. -/
theorem no_move_across_L {L : O} (hL : ClosedUnderD L) {k : ℕ} {u v : ℕ → O} (hE : E k u v)
    (hvk : L < v k) {i : ℕ} (hi : i < k) (hui : u i ≤ L) (hvi_le : v i ≤ L + D) :
    u i = v i := by
  rcases hui.lt_or_eq with hui_lt | hui_eq
  · obtain ⟨w, uw, wL, W⟩ := hL.walls_cofinal (u i) hui_lt
    exact (W.split hE (wL.trans hvk)).2 i hi.le uw
  · by_contra hne
    have hvi_gt : L < v i := hui_eq ▸ (hE.shape.le i hi.le).lt_of_ne hne
    have hR : Reach L (v i) := Reach.lower (reach_L_add_D hL) hvi_gt.le hvi_le
    let F : Finset O := {L, v i}
    have hlowF : ∀ z ∈ F, z < v k := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hvk
      · obtain rfl := Finset.mem_singleton.mp hz; exact hE.shape.right i k hi le_rfl
    obtain ⟨f, rf⟩ := hE.respond F hlowF
    have hLF : L ∈ F := Finset.mem_insert_self _ _
    have hviF : v i ∈ F := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hfvi : f (v i) = L := hui_eq ▸ rf.pin i hi.le hviF
    have hfL_lt : f L < L := (rf.mono L hLF (v i) hviF hvi_gt).trans_eq hfvi
    have hRf : Reach (f L) L :=
      (rf.keep 0 (fun _ => L) (fun _ => v i) hR (fun _ _ => ⟨hLF, hviF⟩)).congr
        (fun _ _ => rfl) (fun _ _ => hfvi)
    exact not_reach_lt_of_cofinal_walls hL.walls_cofinal hfL_lt hRf

end ClosedUnderDTheory

/-! ### Section 2: `Wall W₁`, All Finite Multiples `l₁ · (n + 1) + D`, and `ClosedUnderD l_ω` -/

section FiniteMultiples

lemma wall_D_mul_add (n : ℕ) : Wall (D * (n : O) + (eps0 * ω + 2)) := by
  rw [D_eq]; exact wall_mul n

theorem closedUnderD_l1 : ClosedUnderD l1 := by
  refine ⟨l1_pos, fun e he => ?_⟩
  obtain ⟨n, hn⟩ := lt_l1_iff.mp he
  refine ⟨D * (n : O) + (eps0 * ω + 2), hn.le.trans le_self_add, wall_D_mul_add n, ?_⟩
  have h1 : D * (n : O) + (eps0 * ω + 2) + 1 + D = D * ((n + 2 : ℕ) : O) := by
    calc D * (n : O) + (eps0 * ω + 2) + 1 + D
        = D * (n : O) + ((eps0 * ω + 2) + 1) + D := by rw [add_assoc (D * (n : O))]
      _ = D * (n : O) + D + D := by rw [← D_eq]
      _ = D * ((n + 1 : ℕ) : O) + D := by rw [D_mul_succ]
      _ = D * ((n + 2 : ℕ) : O) := (D_mul_succ (n + 1)).symm
  rw [h1]
  exact D_mul_nat_lt_l1 (n + 2)

theorem guard_l1_add_D_both :
    ∃ V : Finset O, l1 ∈ V ∧ W1 ∈ V ∧ (∀ z ∈ V, z ≤ W1) ∧
      ∀ g, PosMap V g → W1 ≤ g W1 ∧ l1 ≤ g l1 := by
  classical
  let p0 : O := l1
  let p1 : O := l1 + eps0 * ω
  let p2 : O := l1 + (eps0 * ω + 1)
  let p3 : O := l1 + (eps0 * ω + 2)
  let p4 : O := W1
  let V : Finset O := {p0, p1, p2, p3, p4}
  have hp0 : p0 ∈ V := by simp [V]
  have hp1 : p1 ∈ V := by simp [V]
  have hp2 : p2 ∈ V := by simp [V]
  have hp3 : p3 ∈ V := by simp [V]
  have hp4 : p4 ∈ V := by simp [V]
  have h01 : p0 < p1 := by simpa [p0, p1] using add_lt_add_right eps0_mul_omega_pos l1
  have h12 : p1 < p2 := add_lt_add_right (lt_add_one _) l1
  have h23 : p2 < p3 := add_lt_add_right (by rw [add_two_eq]; exact lt_add_one _) l1
  have h34 : p3 < p4 := by dsimp only [p3, p4, W1]; rw [D_eq]; exact add_lt_add_right (lt_add_one _) l1
  have hV_le : ∀ z ∈ V, z ≤ W1 := by
    intro z hz
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact (h01.trans (h12.trans (h23.trans h34))).le
    · exact (h12.trans (h23.trans h34)).le
    · exact (h23.trans h34).le
    · exact h34.le
    · exact le_rfl
  refine ⟨V, hp0, hp4, hV_le, fun g hg => ?_⟩
  have hR : Reach (g p0) (g p4) :=
    hg.keep 0 (fun _ => p0) (fun _ => p4) (reach_L_add_D closedUnderD_l1) (fun _ _ => ⟨hp0, hp4⟩)
  have hS : E 1 (fun i => if i = 0 then g p1 else g p2)
      (fun i => if i = 0 then g p2 else g p3) := by
    have h1 := hg.keep 1 (fun i => if i = 0 then p1 else p2) (fun i => if i = 0 then p2 else p3)
      (shiftRow_L closedUnderD_l1) (fun i hi => by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact ⟨hp1, hp2⟩
        · exact ⟨hp2, hp3⟩)
    exact h1.congr
      (fun i hi => by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp)
      (fun i hi => by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp)
  have hg01 : g p0 < g p1 := hg.mono _ hp0 _ hp1 h01
  have hg12 : g p1 < g p2 := hg.mono _ hp1 _ hp2 h12
  have hg23 : g p2 < g p3 := hg.mono _ hp2 _ hp3 h23
  have hg34 : g p3 < g p4 := hg.mono _ hp3 _ hp4 h34
  have htop : W1 ≤ g p4 := by
    by_contra! hlt_top
    have hgp4_le : g p4 ≤ l1 + (eps0 * ω + 2) := by
      have : g p4 < l1 + (eps0 * ω + 2) + 1 := by rwa [add_assoc, ← D_eq]
      exact Order.le_of_lt_add_one this
    have hgp3_le : g p3 ≤ l1 + (eps0 * ω + 1) := by
      have : g p3 < l1 + (eps0 * ω + 1) + 1 := by
        rw [add_assoc, ← add_two_eq]; exact hg34.trans_le hgp4_le
      exact Order.le_of_lt_add_one this
    rcases lt_or_ge (g p3) l1 with hgp3_lt | hgp3_ge
    · have hex : ∃ k : ℕ, g p3 < D * ((k + 1 : ℕ) : O) := by
        obtain ⟨n, hn⟩ := lt_l1_iff.mp hgp3_lt
        exact ⟨n, hn.trans ((Ordinal.isNormal_mul_right D_pos).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self n)))⟩
      set k := Nat.find hex
      have hk_lt : g p3 < D * ((k + 1 : ℕ) : O) := Nat.find_spec hex
      have hW_gp3 : Wall (g p3) := by
        cases hk : k with
        | zero =>
          have hgp3_le2 : g p3 ≤ eps0 * ω + 2 := by
            have : g p3 < (eps0 * ω + 2) + 1 := by simpa [hk, D_eq] using hk_lt
            exact Order.le_of_lt_add_one this
          have hgp3_ge2 : eps0 * ω + 2 ≤ g p3 :=
            (eps0_mul_omega_lt_y_of_proper_move hS (by omega : 0 < 1) (by simpa using hg12)).2
          exact (le_antisymm hgp3_le2 hgp3_ge2) ▸ wall_eps0_mul_omega_add_two
        | succ k' =>
          have hgp3_ge_block : D * ((k' + 1 : ℕ) : O) ≤ g p3 :=
            not_lt.mp (Nat.find_min hex (show k' < Nat.find hex by omega))
          set Wk' : O := D * (k' : O) + (eps0 * ω + 2)
          have hWk' : Wall Wk' := wall_D_mul_add k'
          have hbase_eq : Wk' + 1 = D * ((k' + 1 : ℕ) : O) := by
            dsimp only [Wk']; rw [D_mul_succ, add_assoc, D_eq]
          have hWk'_lt_gp3 : Wk' < g p3 := (lt_add_one Wk').trans_le (hbase_eq.symm ▸ hgp3_ge_block)
          have hWk'_lt_gp1 : Wk' < g p1 := by
            by_contra! hle
            have heq := (hWk'.split hS hWk'_lt_gp3).2 0 (Nat.zero_le 1) (by simpa using hle)
            simp only [↓reduceIte] at heq; exact hg12.ne heq
          have hbase_le_gp1 : Wk' + 1 ≤ g p1 := Order.add_one_le_of_lt hWk'_lt_gp1
          have hbase_le_gp2 : Wk' + 1 ≤ g p2 := hbase_le_gp1.trans hg12.le
          have hbase_le_gp3 : Wk' + 1 ≤ g p3 := hbase_le_gp2.trans hg23.le
          have hS_dn : E 1 (fun i => if i = 0 then g p1 - (Wk' + 1) else g p2 - (Wk' + 1))
              (fun i => if i = 0 then g p2 - (Wk' + 1) else g p3 - (Wk' + 1)) := by
            refine (wall_shift hWk' 1 _ _).mp (hS.congr ?_ ?_)
            · intro i hi; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
              · simp [Ordinal.add_sub_cancel_of_le hbase_le_gp1]
              · simp [Ordinal.add_sub_cancel_of_le hbase_le_gp2]
            · intro i hi; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
              · simp [Ordinal.add_sub_cancel_of_le hbase_le_gp2]
              · simp [Ordinal.add_sub_cancel_of_le hbase_le_gp3]
          have hsub12 : g p1 - (Wk' + 1) < g p2 - (Wk' + 1) := by
            rw [← add_lt_add_iff_left (Wk' + 1), Ordinal.add_sub_cancel_of_le hbase_le_gp1,
              Ordinal.add_sub_cancel_of_le hbase_le_gp2]; exact hg12
          have hge2 : eps0 * ω + 2 ≤ g p3 - (Wk' + 1) :=
            (eps0_mul_omega_lt_y_of_proper_move hS_dn (by omega : 0 < 1) (by simpa using hsub12)).2
          have hgp3_ge_W : D * ((k' + 1 : ℕ) : O) + (eps0 * ω + 2) ≤ g p3 := by
            rw [← hbase_eq]
            calc Wk' + 1 + (eps0 * ω + 2) ≤ Wk' + 1 + (g p3 - (Wk' + 1)) := add_le_add_right hge2 _
              _ = g p3 := Ordinal.add_sub_cancel_of_le hbase_le_gp3
          have hgp3_le_W : g p3 ≤ D * ((k' + 1 : ℕ) : O) + (eps0 * ω + 2) := by
            have : g p3 < D * ((k' + 1 : ℕ) : O) + (eps0 * ω + 2) + 1 := by
              rw [add_assoc, ← D_eq, ← D_mul_succ]; exact hk ▸ hk_lt
            exact Order.le_of_lt_add_one this
          exact (le_antisymm hgp3_le_W hgp3_ge_W) ▸ wall_D_mul_add (k' + 1)
      exact hardWall_of_wall hW_gp3 (g p0) (hg01.trans (hg12.trans hg23)).le (g p4) hg34 hR
    · have hgp1_ge : l1 ≤ g p1 := by
        by_contra! hlt
        obtain ⟨w, hw1, hwl, W⟩ := closedUnderD_l1.walls_cofinal (g p1) hlt
        have heq := (W.split hS (hwl.trans_le hgp3_ge)).2 0 (Nat.zero_le 1) (by simpa using hw1)
        simp only [↓reduceIte] at heq; exact hg12.ne heq
      have hgp2_ge : l1 ≤ g p2 := hgp1_ge.trans hg12.le
      let a' : ℕ → O := fun i => if i = 0 then g p1 - l1 else g p2 - l1
      let b' : ℕ → O := fun i => if i = 0 then g p2 - l1 else g p3 - l1
      have hsub12 : g p1 - l1 < g p2 - l1 := by
        rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le hgp1_ge,
          Ordinal.add_sub_cancel_of_le hgp2_ge]; exact hg12
      have hsub23 : g p2 - l1 < g p3 - l1 := by
        rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le hgp2_ge,
          Ordinal.add_sub_cancel_of_le hgp3_ge]; exact hg23
      have hsh' : Shape 1 a' b' := by
        refine ⟨?_, ?_, ?_⟩
        · intro i j hij hj
          obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
          simpa [a'] using hsub12
        · intro i j hij hj
          obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
          simpa [b'] using hsub23
        · intro i hi; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · simpa [a', b'] using hsub12.le
          · simpa [a', b'] using hsub23.le
      have hb1_pos : 0 < b' 1 := by
        simp only [b', one_ne_zero, ↓reduceIte]
        exact (zero_le : (0 : O) ≤ g p1 - l1).trans_lt (hsub12.trans hsub23)
      have hb1_le1 : b' 1 ≤ eps0 * ω + 1 := by
        simp only [b', one_ne_zero, ↓reduceIte]
        rw [← add_le_add_iff_left l1, Ordinal.add_sub_cancel_of_le hgp3_ge]; exact hgp3_le
      have hb1_le2 : b' 1 ≤ eps0 * ω + 2 := hb1_le1.trans (by rw [add_two_eq]; exact (lt_add_one _).le)
      have hS_l : E 1 (fun s => l1 + a' s) (fun s => l1 + b' s) :=
        hS.congr
          (fun i hi => by
            obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
            · simp [a', Ordinal.add_sub_cancel_of_le hgp1_ge]
            · simp [a', Ordinal.add_sub_cancel_of_le hgp2_ge])
          (fun i hi => by
            obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
            · simp [b', Ordinal.add_sub_cancel_of_le hgp2_ge]
            · simp [b', Ordinal.add_sub_cancel_of_le hgp3_ge])
      have hS_eps := (E_L_iff_eps0 closedUnderD_l1 hsh' hb1_pos hb1_le2).mp hS_l
      have hmove : eps0 + a' 0 < eps0 + b' 0 := add_lt_add_right (by simpa [a', b'] using hsub12) eps0
      have hge2 : eps0 * ω + 2 ≤ eps0 + b' 1 :=
        (eps0_mul_omega_lt_y_of_proper_move hS_eps (by omega : 0 < 1) hmove).2
      have hle1 : eps0 + b' 1 ≤ eps0 * ω + 1 := by
        calc eps0 + b' 1 ≤ eps0 + (eps0 * ω + 1) := add_le_add_right hb1_le1 eps0
          _ = eps0 * ω + 1 := by rw [← add_assoc, eps0_add_eps0_mul_omega]
      exact (hge2.trans hle1).not_gt (by rw [add_two_eq]; exact lt_add_one _)
  refine ⟨htop, ?_⟩
  by_contra! hlt_l
  obtain ⟨w, hwl0, hwl, W⟩ := closedUnderD_l1.walls_cofinal (g p0) hlt_l
  exact hardWall_of_wall W (g p0) hwl0 (g p4)
    (hwl.trans ((lt_add_of_pos_right l1 D_pos).trans_le htop)) hR

theorem guard_W1 : Guard W1 W1 := by
  obtain ⟨V, _, hp4, hV_le, hgd⟩ := guard_l1_add_D_both
  exact ⟨V, hp4, hV_le, fun g hg => (hgd g hg).1⟩

private lemma pureR1_zero_right_eq {v : O} (h : R1Calculator.PureR1.R1 0 v) : v = 0 := by
  have h1 := (R1Calculator.PureR1.endpoint_semantic ⟨0, ONote.NF.zero⟩ v).mp
    (by simpa [NONote.repr] using h)
  have hep0 : (R1Calculator.endpointNF ⟨0, ONote.NF.zero⟩).repr = 0 := by
    simp [R1Calculator.endpointNF, R1Calculator.endpoint, NONote.repr]
  rw [hep0] at h1
  exact le_antisymm h1.2 zero_le

private noncomputable def mulL1 (j : ℕ) : O := l1 + (eps0 * (j : O) - eps0)

private lemma eps0_le_eps0_mul_nat {j : ℕ} (hj : 1 ≤ j) : eps0 ≤ eps0 * (j : O) := by
  simpa using mul_le_mul_right (Nat.cast_le.mpr hj) eps0

private lemma eps0_add_mulL1_sub {j : ℕ} (hj : 1 ≤ j) : eps0 + (eps0 * (j : O) - eps0) = eps0 * (j : O) :=
  Ordinal.add_sub_cancel_of_le (eps0_le_eps0_mul_nat hj)

private lemma mulL1_one : mulL1 1 = l1 := by simp [mulL1]
private lemma mulL1_ge_l1 (j : ℕ) : l1 ≤ mulL1 j := le_self_add

private lemma mulL1_add_eps0 {j : ℕ} (hj : 1 ≤ j) : mulL1 j + eps0 = mulL1 (j + 1) := by
  dsimp only [mulL1]; rw [add_assoc]; congr 1
  apply (add_right_inj eps0).mp
  rw [← add_assoc, eps0_add_mulL1_sub hj, eps0_add_mulL1_sub (by omega : 1 ≤ j + 1)]
  push_cast; rw [mul_add, mul_one]

private lemma mulL1_strictMono {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) : mulL1 j < mulL1 k := by
  dsimp only [mulL1]; apply add_lt_add_right
  rw [← add_lt_add_iff_left eps0, eps0_add_mulL1_sub hj, eps0_add_mulL1_sub (by omega : 1 ≤ k)]
  exact (Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr hjk)

private lemma mulL1_le_mulL1 {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : mulL1 j ≤ mulL1 k := by
  rcases hjk.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (mulL1_strictMono hj hlt).le

private lemma mulL1_add_lt_l1_add_eps0_mul_omega {j : ℕ} (hj : 1 ≤ j) {r : O} (hr : r < eps0) :
    mulL1 j + r < l1 + eps0 * ω := by
  dsimp only [mulL1]; rw [add_assoc]; apply add_lt_add_right
  rw [← add_lt_add_iff_left eps0, ← add_assoc, eps0_add_mulL1_sub hj, eps0_add_eps0_mul_omega]
  exact eps0_mul_nat_add_lt_eps0_mul_omega j hr

private lemma eps0_add_sub_l1_mulL1_add {j : ℕ} (hj : 1 ≤ j) (r : O) :
    eps0 + (mulL1 j + r - l1) = eps0 * (j : O) + r := by
  dsimp only [mulL1]; rw [add_assoc, Ordinal.add_sub_cancel, ← add_assoc, eps0_add_mulL1_sub hj]

private lemma lt_l1_add_eps0_mul_omega_decomp {z : O} (hl : l1 ≤ z) (hz : z < l1 + eps0 * ω) :
    ∃ q : ℕ, ∃ r : O, 1 ≤ q ∧ r < eps0 ∧ z = mulL1 q + r := by
  have hsub_lt : z - l1 < eps0 * ω := by
    rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le hl]; exact hz
  have heps_lt : eps0 + (z - l1) < eps0 * ω := by
    calc eps0 + (z - l1) < eps0 + eps0 * ω := add_lt_add_right hsub_lt eps0
      _ = eps0 * ω := eps0_add_eps0_mul_omega
  obtain ⟨q, r, hr, heq⟩ := lt_eps0_mul_omega_iff.mp heps_lt
  have hq1 : 1 ≤ q := by
    by_contra! hq0
    have hqz : q = 0 := by omega
    rw [hqz] at heq; simp only [Nat.cast_zero, mul_zero, zero_add] at heq
    exact (le_self_add.trans_eq heq).not_gt hr
  refine ⟨q, r, hq1, hr, ?_⟩
  have hsub_eq : z - l1 = (eps0 * (q : O) - eps0) + r := by
    apply (add_right_inj eps0).mp; rw [heq, ← add_assoc, eps0_add_mulL1_sub hq1]
  rw [← Ordinal.add_sub_cancel_of_le hl, hsub_eq, ← add_assoc]; rfl

private lemma reach_mulL1 {j : ℕ} (hj : 1 ≤ j) {v : O} (hv_ge : mulL1 j ≤ v)
    (hv_le : v ≤ l1 + eps0 * ω) : Reach (mulL1 j) v := by
  rcases hv_ge.eq_or_lt with rfl | hlt
  · exact reach_refl _
  · have hv_gt_l : l1 < v := (mulL1_ge_l1 j).trans_lt hlt
    have hv_sub_pos : 0 < v - l1 := ord_sub_pos hv_gt_l
    have hv_sub_le : v - l1 ≤ eps0 * ω := by
      rw [← add_le_add_iff_left l1, Ordinal.add_sub_cancel_of_le hv_gt_l.le]; exact hv_le
    have hsh : Shape 0 (fun _ => eps0 * (j : O) - eps0) (fun _ => v - l1) :=
      ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => by
        rw [← add_le_add_iff_left l1, Ordinal.add_sub_cancel_of_le hv_gt_l.le]; exact hv_ge⟩
    have hE_eps : Reach (eps0 * (j : O)) (eps0 + (v - l1)) := by
      rcases hv_le.eq_or_lt with rfl | hv_lt
      · rw [Ordinal.add_sub_cancel, eps0_add_eps0_mul_omega]; exact reach_eps0_mul_omega hj
      · obtain ⟨qv, rv, hqv1, hrv, hv_eq⟩ := lt_l1_add_eps0_mul_omega_decomp hv_gt_l.le hv_lt
        rw [hv_eq, eps0_add_sub_l1_mulL1_add hqv1]
        have hj_le_qv : j ≤ qv := by
          by_contra! hlt_qv
          have h1 : mulL1 qv + rv < mulL1 (qv + 1) := by
            rw [← mulL1_add_eps0 hqv1]; exact add_lt_add_right hrv _
          have h2 : mulL1 (qv + 1) ≤ mulL1 j := mulL1_le_mulL1 (by omega) hlt_qv
          exact (h1.trans_le h2).not_gt (hv_eq ▸ hlt)
        exact reach_eps0_mul_of_le hj hj_le_qv hrv
    have hE_l := (E_L_iff_eps0 closedUnderD_l1 hsh hv_sub_pos
      (hv_sub_le.trans (by rw [add_two_eq]; exact (lt_add_one _).le.trans (lt_add_one _).le))).mpr
      (hE_eps.congr (fun _ _ => (eps0_add_mulL1_sub hj).symm) (fun _ _ => rfl))
    exact hE_l.congr (fun _ _ => rfl) (fun _ _ => Ordinal.add_sub_cancel_of_le hv_gt_l.le)

private lemma push_multiples_at_l1 {F : Finset O} {f : O → O}
    (hf_mono : ∀ z ∈ F, ∀ w ∈ F, z < w → f z < f w)
    (hf_keep : ∀ a ∈ F, ∀ b ∈ F, Reach a b → Reach (f a) (f b))
    {q₁ : ℕ} (_hq1 : 1 ≤ q₁) {u_target v_target : O}
    (hv_mem : v_target ∈ F) (hv_le : v_target ≤ l1 + eps0 * ω)
    (huv : u_target < v_target) (hu_ge : mulL1 q₁ ≤ u_target)
    (hfu : f v_target = u_target) (hfl : l1 ≤ f l1)
    (hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → mulL1 j ∈ F) :
    ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → mulL1 j ≤ f (mulL1 j) := by
  have hu_lt : u_target < l1 + eps0 * ω := huv.trans_le hv_le
  have hu_ge_l : l1 ≤ u_target := (mulL1_ge_l1 q₁).trans hu_ge
  obtain ⟨qu, ru, hqu1, hru, hu_eq⟩ := lt_l1_add_eps0_mul_omega_decomp hu_ge_l hu_lt
  have hq1_le_qu : q₁ ≤ qu := by
    by_contra! hlt_qu
    have h1 : mulL1 qu + ru < mulL1 (qu + 1) := by
      rw [← mulL1_add_eps0 hqu1]; exact add_lt_add_right hru _
    have h2 : mulL1 (qu + 1) ≤ mulL1 q₁ := mulL1_le_mulL1 (by omega) hlt_qu
    exact (h1.trans_le h2).not_ge (hu_eq ▸ hu_ge)
  intro j hj1 hjq
  induction j with
  | zero => omega
  | succ j ihj =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa [mulL1_one] using hfl
    · have hprev : mulL1 j ≤ f (mulL1 j) := ihj hjpos (by omega)
      have hlt_step : f (mulL1 j) < f (mulL1 (j + 1)) :=
        hf_mono _ (hF_mul j hjpos (by omega)) _ (hF_mul (j + 1) (by omega) hjq)
          (mulL1_strictMono hjpos (Nat.lt_succ_self j))
      by_contra! hlt_next
      have hge_j : mulL1 j < f (mulL1 (j + 1)) := hprev.trans_lt hlt_step
      set s : O := f (mulL1 (j + 1)) - mulL1 j
      have hs_eq : f (mulL1 (j + 1)) = mulL1 j + s := (Ordinal.add_sub_cancel_of_le hge_j.le).symm
      have hs_pos : 0 < s := ord_sub_pos hge_j
      have hs_lt : s < eps0 := by
        rw [← add_lt_add_iff_left (mulL1 j), ← hs_eq, mulL1_add_eps0 hjpos]; exact hlt_next
      have hR_mv : Reach (mulL1 (j + 1)) v_target :=
        reach_mulL1 (by omega) ((mulL1_le_mulL1 (by omega) hjq).trans (hu_ge.trans huv.le)) hv_le
      have hRf : Reach (mulL1 j + s) (mulL1 qu + ru) := by
        rw [← hs_eq, ← hu_eq, ← hfu]
        exact hf_keep _ (hF_mul (j + 1) (by omega) hjq) _ hv_mem hR_mv
      have hsh : Shape 0 (fun _ => (eps0 * (j : O) - eps0) + s) (fun _ => (eps0 * (qu : O) - eps0) + ru) :=
        ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => by
          rw [← add_le_add_iff_left l1, ← add_assoc, ← add_assoc]; exact reach_le hRf⟩
      have hru_top_pos : 0 < (eps0 * (qu : O) - eps0) + ru := by
        have h1 : mulL1 j + s < mulL1 qu + ru := by
          have hj_lt_qu : j < qu := by omega
          exact (add_lt_add_right hs_lt (mulL1 j)).trans_le
            ((mulL1_add_eps0 hjpos).symm ▸ (mulL1_le_mulL1 (by omega) hj_lt_qu).trans le_self_add)
        have h2 : l1 < mulL1 qu + ru := (mulL1_ge_l1 j).trans_lt (hge_j.trans (hs_eq ▸ h1))
        rw [← add_lt_add_iff_left l1, add_zero, ← add_assoc]; exact h2
      have hru_top_le : (eps0 * (qu : O) - eps0) + ru ≤ eps0 * ω + 2 := by
        have h1 : mulL1 qu + ru < l1 + eps0 * ω := mulL1_add_lt_l1_add_eps0_mul_omega hqu1 hru
        rw [mulL1, add_assoc] at h1
        exact ((add_lt_add_iff_left l1).mp h1).le.trans
          (by rw [add_two_eq]; exact (lt_add_one _).le.trans (lt_add_one _).le)
      have hRf_l : E 0 (fun _ => l1 + ((eps0 * (j : O) - eps0) + s))
          (fun _ => l1 + ((eps0 * (qu : O) - eps0) + ru)) :=
        hRf.congr (fun _ _ => by dsimp only [mulL1]; rw [add_assoc])
          (fun _ _ => by dsimp only [mulL1]; rw [add_assoc])
      have hRf_eps : Reach (eps0 * (j : O) + s) (eps0 * (qu : O) + ru) :=
        ((E_L_iff_eps0 closedUnderD_l1 hsh hru_top_pos hru_top_le).mp hRf_l).congr
          (fun _ _ => by rw [← add_assoc, eps0_add_mulL1_sub hjpos])
          (fun _ _ => by rw [← add_assoc, eps0_add_mulL1_sub hqu1])
      have hspec := (reach_lt_eps0_mul_omega_iff (eps0_mul_nat_add_lt_eps0_mul_omega qu hru)).mp hRf_eps
      rcases (reachSpec_iff hs_lt hru).mp hspec with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, hs0⟩
      · omega
      · omega
      · exact hs_pos.ne' hs0

private lemma respond_ge_l1 {m : ℕ} {u v : ℕ → O} (hE : E m u v)
    (hguard : l1 < u 0 ∨ W1 < v m) {F : Finset O} (hlow : ∀ z ∈ F, z < v m) (hlF : l1 ∈ F) :
    ∃ f : O → O, Response m u v E E F f ∧ l1 ≤ f l1 := by
  classical
  rcases hguard with hlu0 | htop
  · obtain ⟨f, rf⟩ := hE.respond F hlow
    exact ⟨f, rf, (rf.fix l1 hlF hlu0).ge⟩
  · obtain ⟨V, hlV, _, hV_le, hgd⟩ := guard_l1_add_D_both
    have hlow' : ∀ z ∈ F ∪ V, z < v m := fun z hz => by
      rcases Finset.mem_union.mp hz with hz | hz
      · exact hlow z hz
      · exact (hV_le z hz).trans_lt htop
    obtain ⟨f, rf⟩ := hE.respond (F ∪ V) hlow'
    have hfl : l1 ≤ f l1 := (hgd f ((posMap_of_response rf).sub Finset.subset_union_right)).2
    have rf_sub : Response m u v E E F f :=
      ⟨fun z hz w hw hzw => rf.mono z (Finset.mem_union_left _ hz) w (Finset.mem_union_left _ hw) hzw,
       fun z hz hlt => rf.fix z (Finset.mem_union_left _ hz) hlt,
       fun i hi hmem => rf.pin i hi (Finset.mem_union_left _ hmem),
       fun z hz => rf.bound z (Finset.mem_union_left _ hz),
       fun k p q hEpq inF => rf.keep k p q hEpq (fun i hi =>
         ⟨Finset.mem_union_left _ (inF i hi).1, Finset.mem_union_left _ (inF i hi).2⟩)⟩
    exact ⟨f, rf_sub, hfl⟩

private lemma E_eq_of_l1_lt_y_le_l1_add_eps0_mul_omega {m : ℕ} {u v : ℕ → O} (hE : E m u v)
    {i : ℕ} (hi : i < m) (hvi_gt : l1 < v i) (hvi_le : v i ≤ l1 + eps0 * ω)
    (hguard : l1 < u 0 ∨ W1 < v m) : u i = v i := by
  classical
  by_contra hne
  have hlt_uv : u i < v i := (hE.shape.le i hi.le).lt_of_ne hne
  have hu_ge_l : l1 ≤ u i := by
    by_contra! hlt
    obtain ⟨w, hwu, hwl, W⟩ := closedUnderD_l1.walls_cofinal (u i) hlt
    exact hne ((W.split hE (hwl.trans (hvi_gt.trans (hE.shape.right i m hi le_rfl)))).2 i hi.le hwu)
  obtain ⟨q₁, r₁, hq1, hr₁, hu_eq⟩ := lt_l1_add_eps0_mul_omega_decomp hu_ge_l (hlt_uv.trans_le hvi_le)
  have hsplit : (∀ x < eps0, mulL1 q₁ + x < v i) ∨
      ∃ r₂, r₁ < r₂ ∧ r₂ < eps0 ∧ v i = mulL1 q₁ + r₂ := by
    rcases hvi_le.eq_or_lt with hvi_eq | hvi_lt
    · left; intro x hx; rw [hvi_eq]; exact mulL1_add_lt_l1_add_eps0_mul_omega hq1 hx
    · obtain ⟨q₂, r₂, hq2, hr₂, hv_eq⟩ := lt_l1_add_eps0_mul_omega_decomp hvi_gt.le hvi_lt
      have hlt' : eps0 * (q₁ : O) + r₁ < eps0 * (q₂ : O) + r₂ := by
        rw [← eps0_add_sub_l1_mulL1_add hq1, ← eps0_add_sub_l1_mulL1_add hq2]
        apply add_lt_add_right
        rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le (hu_eq ▸ hu_ge_l),
          Ordinal.add_sub_cancel_of_le (hv_eq ▸ hvi_gt.le)]
        rwa [← hu_eq, ← hv_eq]
      rcases (eps0_mul_add_lt_iff hr₁ hr₂).mp hlt' with hq_lt | ⟨rfl, hr_lt⟩
      · left; intro x hx; rw [hv_eq]
        have hlt2 : eps0 * (q₁ : O) + x < eps0 * (q₂ : O) + r₂ :=
          (eps0_mul_add_lt_iff hx hr₂).mpr (Or.inl hq_lt)
        rw [← eps0_add_sub_l1_mulL1_add hq1, ← eps0_add_sub_l1_mulL1_add hq2] at hlt2
        have hsub := (add_lt_add_iff_left eps0).mp hlt2
        rw [← add_lt_add_iff_left l1,
          Ordinal.add_sub_cancel_of_le ((mulL1_ge_l1 q₁).trans le_self_add),
          Ordinal.add_sub_cancel_of_le ((mulL1_ge_l1 q₂).trans le_self_add)] at hsub
        exact hsub
      · exact Or.inr ⟨r₂, hr_lt, hr₂, hv_eq⟩
  have hR1_to_E : ∀ {x y : O}, 0 < x → x < eps0 → y < eps0 →
      R1Calculator.PureR1.R1 x y → Reach (mulL1 q₁ + x) (mulL1 q₁ + y) := by
    intro x y hxpos hx hy hRxy
    have hRxy_E : Reach (eps0 * (q₁ : O) + x) (eps0 * (q₁ : O) + y) := by
      rw [reach_lt_eps0_mul_omega_iff (eps0_mul_nat_add_lt_eps0_mul_omega q₁ hy), reachSpec_iff hx hy]
      exact Or.inr (Or.inl ⟨hq1, rfl, Or.inr hRxy⟩)
    have hsh : Shape 0 (fun _ => (eps0 * (q₁ : O) - eps0) + x) (fun _ => (eps0 * (q₁ : O) - eps0) + y) :=
      ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ =>
        add_le_add_right (R1Calculator.PureR1.R1_le hRxy) _⟩
    have hy_pos : 0 < (eps0 * (q₁ : O) - eps0) + y :=
      (zero_le : (0 : O) ≤ eps0 * (q₁ : O) - eps0).trans_lt
        (by simpa using add_lt_add_right (hxpos.trans_le (R1Calculator.PureR1.R1_le hRxy)) (eps0 * (q₁ : O) - eps0))
    have hy_le : (eps0 * (q₁ : O) - eps0) + y ≤ eps0 * ω + 2 := by
      have h1 : mulL1 q₁ + y < l1 + eps0 * ω := mulL1_add_lt_l1_add_eps0_mul_omega hq1 hy
      rw [mulL1, add_assoc] at h1
      exact ((add_lt_add_iff_left l1).mp h1).le.trans
        (by rw [add_two_eq]; exact (lt_add_one _).le.trans (lt_add_one _).le)
    have hE_l := (E_L_iff_eps0 closedUnderD_l1 hsh hy_pos hy_le).mpr
      (hRxy_E.congr (fun _ _ => by rw [← add_assoc, eps0_add_mulL1_sub hq1])
        (fun _ _ => by rw [← add_assoc, eps0_add_mulL1_sub hq1]))
    exact hE_l.congr (fun _ _ => by dsimp only [mulL1]; rw [add_assoc])
      (fun _ _ => by dsimp only [mulL1]; rw [add_assoc])
  have hE_to_R1 : ∀ {gx gy : O}, 0 < gx → gx < eps0 → gy < eps0 →
      Reach (mulL1 q₁ + gx) (mulL1 q₁ + gy) → R1Calculator.PureR1.R1 gx gy := by
    intro gx gy hgx_pos hgx hgy hRf
    have hsh : Shape 0 (fun _ => (eps0 * (q₁ : O) - eps0) + gx) (fun _ => (eps0 * (q₁ : O) - eps0) + gy) :=
      ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => by
        rw [← add_le_add_iff_left l1, ← add_assoc, ← add_assoc]; exact reach_le hRf⟩
    have hgy_pos : 0 < (eps0 * (q₁ : O) - eps0) + gy := by
      have h1 : l1 < mulL1 q₁ + gx := (mulL1_ge_l1 q₁).trans_lt (by simpa using add_lt_add_right hgx_pos (mulL1 q₁))
      have h2 : l1 < mulL1 q₁ + gy := h1.trans_le (reach_le hRf)
      rw [mulL1, add_assoc] at h2; exact (add_lt_add_iff_left l1).mp (by simpa using h2)
    have hgy_le : (eps0 * (q₁ : O) - eps0) + gy ≤ eps0 * ω + 2 := by
      have h1 : mulL1 q₁ + gy < l1 + eps0 * ω := mulL1_add_lt_l1_add_eps0_mul_omega hq1 hgy
      rw [mulL1, add_assoc] at h1
      exact ((add_lt_add_iff_left l1).mp h1).le.trans
        (by rw [add_two_eq]; exact (lt_add_one _).le.trans (lt_add_one _).le)
    have hRf_l : E 0 (fun _ => l1 + ((eps0 * (q₁ : O) - eps0) + gx))
        (fun _ => l1 + ((eps0 * (q₁ : O) - eps0) + gy)) :=
      hRf.congr (fun _ _ => by dsimp only [mulL1]; rw [add_assoc])
        (fun _ _ => by dsimp only [mulL1]; rw [add_assoc])
    have hRf_eps : Reach (eps0 * (q₁ : O) + gx) (eps0 * (q₁ : O) + gy) :=
      ((E_L_iff_eps0 closedUnderD_l1 hsh hgy_pos hgy_le).mp hRf_l).congr
        (fun _ _ => by rw [← add_assoc, eps0_add_mulL1_sub hq1])
        (fun _ _ => by rw [← add_assoc, eps0_add_mulL1_sub hq1])
    have hspec := (reach_lt_eps0_mul_omega_iff (eps0_mul_nat_add_lt_eps0_mul_omega q₁ hgy)).mp hRf_eps
    rcases (reachSpec_iff hgx hgy).mp hspec with ⟨_, _, _⟩ | ⟨_, _, hgx0 | hR⟩ | ⟨_, _, _⟩
    · omega
    · exact absurd hgx0 hgx_pos.ne'
    · exact hR
    · omega
  rcases hsplit with hall_lt | ⟨r₂, hr_lt, hr₂, hv_eq⟩
  · have hr1s_lt : r₁ + 1 < eps0 := by
      rw [← omega_opow_eps0]
      exact Ordinal.isPrincipal_add_omega0_opow eps0 (by simpa [omega_opow_eps0] using hr₁)
        (by have h1 : (1 : O) < omegaTower 1 := by simp [omegaTower]
            simpa [omega_opow_eps0] using h1.trans (omegaTower_lt_eps0 1))
    obtain ⟨n, hn⟩ : ∃ n : ℕ, r₁ + 1 < omegaTower n := by
      by_contra! hall; exact not_le_of_gt hr1s_lt (Ordinal.iSup_le hall)
    let c : O := omegaTower (n + 1)
    have hc_lt : c < eps0 := omegaTower_lt_eps0 (n + 1)
    have hr1s_c : r₁ + 1 < c := hn.trans (omegaTower_strictMono (Nat.lt_succ_self n))
    have hend : ∀ s ≤ r₁ + 1, ∀ rn : NONote, rn.repr = s → (R1Calculator.endpointNF rn).repr < c := by
      intro s hs rn hrn
      have hs_lt : rn.repr < ω ^ omegaTower n := by
        rw [hrn]; exact (hs.trans_lt hn).trans (omegaTower_strictMono (Nat.lt_succ_self n))
      change (R1Calculator.endpoint rn.val).repr < ω ^ omegaTower n
      exact R1Calculator.endpoint_lt_principal_bound rn.2 hs_lt
    obtain ⟨U, hUc, hr1sU, hU⟩ := exists_isominimal_below hr1s_c hc_lt hend
    let Mset : Finset O := (Finset.Icc 1 q₁).image mulL1
    let F : Finset O := insert (v i) (Mset ∪ U.image (fun x => mulL1 q₁ + x))
    have hlowF : ∀ p ∈ F, p < v m := by
      intro p hp
      have hvi_lt : v i < v m := hE.shape.right i m hi le_rfl
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hvi_lt
      · rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
          have hle : mulL1 j ≤ u i :=
            (mulL1_le_mulL1 (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).trans (hu_eq ▸ le_self_add)
          exact (hle.trans_lt hlt_uv).trans hvi_lt
        · rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
          exact (hall_lt x ((hUc x hx).trans hc_lt)).trans hvi_lt
    have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → mulL1 j ∈ F := fun j hj1 hjq =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩))
    have hlF : l1 ∈ F := mulL1_one ▸ hF_mul 1 le_rfl hq1
    obtain ⟨f, rf, hfl⟩ := respond_ge_l1 hE hguard hlowF hlF
    have hviF : v i ∈ F := Finset.mem_insert_self _ _
    have hF_U : ∀ x ∈ U, mulL1 q₁ + x ∈ F := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    have hf_vi : f (v i) = u i := rf.pin i hi.le hviF
    have hf_q1 : mulL1 q₁ ≤ f (mulL1 q₁) :=
      push_multiples_at_l1 rf.mono
        (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
        hq1 hviF hvi_le hlt_uv (hu_eq ▸ le_self_add) hf_vi hfl hF_mul q₁ hq1 le_rfl
    have hf_U_range : ∀ x ∈ U, mulL1 q₁ ≤ f (mulL1 q₁ + x) ∧ f (mulL1 q₁ + x) < mulL1 q₁ + r₁ := by
      intro x hx
      have hge : mulL1 q₁ ≤ f (mulL1 q₁ + x) := by
        rcases (zero_le : (0 : O) ≤ x).eq_or_lt with h0 | hpos
        · simpa [← h0] using hf_q1
        · exact hf_q1.trans (rf.mono _ (hF_mul q₁ hq1 le_rfl) _ (hF_U x hx)
            (by simpa using add_lt_add_right hpos (mulL1 q₁))).le
      have hlt : f (mulL1 q₁ + x) < mulL1 q₁ + r₁ := by
        rw [← hu_eq, ← hf_vi]; exact rf.mono _ (hF_U x hx) _ hviF (hall_lt x ((hUc x hx).trans hc_lt))
      exact ⟨hge, hlt⟩
    let g : O → O := fun x => f (mulL1 q₁ + x) - mulL1 q₁
    have hg_add : ∀ x ∈ U, mulL1 q₁ + g x = f (mulL1 q₁ + x) := fun x hx =>
      Ordinal.add_sub_cancel_of_le (hf_U_range x hx).1
    have hg_lt_r1 : ∀ x ∈ U, g x < r₁ := fun x hx => by
      have h := (hf_U_range x hx).2; rw [← hg_add x hx] at h; exact (add_lt_add_iff_left _).mp h
    have hg_mono : ∀ x ∈ U, ∀ y ∈ U, x < y → g x < g y := fun x hx y hy hxy => by
      rw [← add_lt_add_iff_left (mulL1 q₁), hg_add x hx, hg_add y hy]
      exact rf.mono _ (hF_U x hx) _ (hF_U y hy) (add_lt_add_right hxy _)
    have hg_keep : ∀ x ∈ U, ∀ y ∈ U,
        R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (g x) (g y) := by
      intro x hx y hy hRxy
      rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
      · have hy0 : y = 0 := pureR1_zero_right_eq (hx0 ▸ hRxy)
        rw [← hx0, hy0]; exact R1Calculator.PureR1.R1_refl _
      · have hRf : Reach (mulL1 q₁ + g x) (mulL1 q₁ + g y) := by
          rw [hg_add x hx, hg_add y hy]
          exact rf.keep 0 (fun _ => mulL1 q₁ + x) (fun _ => mulL1 q₁ + y)
            (hR1_to_E hxpos ((hUc x hx).trans hc_lt) ((hUc y hy).trans hc_lt) hRxy)
            (fun _ _ => ⟨hF_U x hx, hF_U y hy⟩)
        have hgx_pos : 0 < g x := by
          have h1 : mulL1 q₁ < mulL1 q₁ + g x := by
            rw [hg_add x hx]
            exact hf_q1.trans_lt (rf.mono _ (hF_mul q₁ hq1 le_rfl) _ (hF_U x hx)
              (by simpa using add_lt_add_right hxpos (mulL1 q₁)))
          exact (add_lt_add_iff_left (mulL1 q₁)).mp (by simpa using h1)
        exact hE_to_R1 hgx_pos ((hg_lt_r1 x hx).trans hr₁) ((hg_lt_r1 y hy).trans hr₁) hRf
    exact not_lt_of_ge (hU g hg_mono hg_keep) ((hg_lt_r1 (r₁ + 1) hr1sU).trans (lt_add_one r₁))
  · obtain ⟨G, hGle, hr2G, hG⟩ := JointPinsEps0StageOneClosure.not_eq_of_R1_preserving hr_lt hr₂
    let Mset : Finset O := (Finset.Icc 1 q₁).image mulL1
    let F : Finset O := Mset ∪ G.image (fun x => mulL1 q₁ + x)
    have hlowF : ∀ p ∈ F, p < v m := by
      intro p hp
      have hvi_lt : v i < v m := hE.shape.right i m hi le_rfl
      rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
        have hle : mulL1 j ≤ v i :=
          (mulL1_le_mulL1 (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).trans (hv_eq ▸ le_self_add)
        exact hle.trans_lt hvi_lt
      · rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        exact (hv_eq ▸ add_le_add_right (hGle x hx) (mulL1 q₁)).trans_lt hvi_lt
    have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → mulL1 j ∈ F := fun j hj1 hjq =>
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩)
    have hlF : l1 ∈ F := mulL1_one ▸ hF_mul 1 le_rfl hq1
    obtain ⟨f, rf, hfl⟩ := respond_ge_l1 hE hguard hlowF hlF
    have hF_G : ∀ x ∈ G, mulL1 q₁ + x ∈ F := fun x hx =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have hviF : v i ∈ F := hv_eq ▸ hF_G r₂ hr2G
    have hf_vi : f (v i) = u i := rf.pin i hi.le hviF
    have hf_q1 : mulL1 q₁ ≤ f (mulL1 q₁) :=
      push_multiples_at_l1 rf.mono
        (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
        hq1 hviF hvi_le hlt_uv (hu_eq ▸ le_self_add) hf_vi hfl hF_mul q₁ hq1 le_rfl
    have hf_G_range : ∀ x ∈ G, mulL1 q₁ ≤ f (mulL1 q₁ + x) ∧ f (mulL1 q₁ + x) ≤ mulL1 q₁ + r₁ := by
      intro x hx
      have hge : mulL1 q₁ ≤ f (mulL1 q₁ + x) := by
        rcases (zero_le : (0 : O) ≤ x).eq_or_lt with h0 | hpos
        · simpa [← h0] using hf_q1
        · exact hf_q1.trans (rf.mono _ (hF_mul q₁ hq1 le_rfl) _ (hF_G x hx)
            (by simpa using add_lt_add_right hpos (mulL1 q₁))).le
      have hle : f (mulL1 q₁ + x) ≤ mulL1 q₁ + r₁ := by
        rw [← hu_eq, ← hf_vi]
        rcases (hGle x hx).eq_or_lt with rfl | hlt
        · rw [hv_eq]
        · exact (rf.mono _ (hF_G x hx) _ hviF (hv_eq ▸ add_lt_add_right hlt (mulL1 q₁))).le
      exact ⟨hge, hle⟩
    let g : O → O := fun x => f (mulL1 q₁ + x) - mulL1 q₁
    have hg_add : ∀ x ∈ G, mulL1 q₁ + g x = f (mulL1 q₁ + x) := fun x hx =>
      Ordinal.add_sub_cancel_of_le (hf_G_range x hx).1
    have hg_le_r1 : ∀ x ∈ G, g x ≤ r₁ := fun x hx => by
      have h := (hf_G_range x hx).2; rw [← hg_add x hx] at h; exact (add_le_add_iff_left _).mp h
    have hg_mono : ∀ x ∈ G, ∀ y ∈ G, x < y → g x < g y := fun x hx y hy hxy => by
      rw [← add_lt_add_iff_left (mulL1 q₁), hg_add x hx, hg_add y hy]
      exact rf.mono _ (hF_G x hx) _ (hF_G y hy) (add_lt_add_right hxy _)
    have hg_keep : ∀ x ∈ G, ∀ y ∈ G,
        R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (g x) (g y) := by
      intro x hx y hy hRxy
      rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
      · have hy0 : y = 0 := pureR1_zero_right_eq (hx0 ▸ hRxy)
        rw [← hx0, hy0]; exact R1Calculator.PureR1.R1_refl _
      · have hRf : Reach (mulL1 q₁ + g x) (mulL1 q₁ + g y) := by
          rw [hg_add x hx, hg_add y hy]
          exact rf.keep 0 (fun _ => mulL1 q₁ + x) (fun _ => mulL1 q₁ + y)
            (hR1_to_E hxpos ((hGle x hx).trans_lt hr₂) ((hGle y hy).trans_lt hr₂) hRxy)
            (fun _ _ => ⟨hF_G x hx, hF_G y hy⟩)
        have hgx_pos : 0 < g x := by
          have h1 : mulL1 q₁ < mulL1 q₁ + g x := by
            rw [hg_add x hx]
            exact hf_q1.trans_lt (rf.mono _ (hF_mul q₁ hq1 le_rfl) _ (hF_G x hx)
              (by simpa using add_lt_add_right hxpos (mulL1 q₁)))
          exact (add_lt_add_iff_left (mulL1 q₁)).mp (by simpa using h1)
        exact hE_to_R1 hgx_pos ((hg_le_r1 x hx).trans_lt hr₁) ((hg_le_r1 y hy).trans_lt hr₁) hRf
    have hgr2 : g r₂ = r₁ := by
      apply (add_right_inj (mulL1 q₁)).mp
      rw [hg_add r₂ hr2G, ← hv_eq, hf_vi, hu_eq]
    exact hG g hg_mono hg_keep hgr2

/-- `W₁ = l₁ + D = ε₀ · ω² + ε₀ · ω + 3` is a `Wall` unconditionally in ZFC. -/
theorem wall_W1 : Wall W1 where
  top := guard_W1
  still := by
    classical
    intro n x y hE htop i hi hyi
    rcases lt_trichotomy (y i) l1 with hlt_l | heq_l | hgt_l
    · obtain ⟨w, hwy, hwl, W⟩ := closedUnderD_l1.walls_cofinal (y i) hlt_l
      exact W.still n x y hE (hwl.trans ((lt_add_of_pos_right l1 D_pos).trans htop)) i hi hwy
    · by_contra hne
      have hxi_lt : x i < l1 := heq_l ▸ (hE.shape.le i hi.le).lt_of_ne hne
      obtain ⟨w, hwx, hwl, W⟩ := closedUnderD_l1.walls_cofinal (x i) hxi_lt
      exact hne ((W.split hE (hwl.trans ((lt_add_of_pos_right l1 D_pos).trans htop))).2 i hi.le hwx)
    · rcases le_or_gt (y i) (l1 + eps0 * ω) with hle_om | hgt_om
      · exact E_eq_of_l1_lt_y_le_l1_add_eps0_mul_omega hE hi hgt_l hle_om (Or.inr htop)
      · let p0 : O := l1
        let p1 : O := l1 + eps0 * ω
        let p2 : O := l1 + (eps0 * ω + 1)
        let p3 : O := l1 + (eps0 * ω + 2)
        let p4 : O := W1
        have h01 : p0 < p1 := by simpa [p0, p1] using add_lt_add_right eps0_mul_omega_pos l1
        have h12 : p1 < p2 := add_lt_add_right (lt_add_one _) l1
        have h23 : p2 < p3 := add_lt_add_right (by rw [add_two_eq]; exact lt_add_one _) l1
        have h34 : p3 < p4 := by dsimp only [p3, p4, W1]; rw [D_eq]; exact add_lt_add_right (lt_add_one _) l1
        have hp2_le : p2 ≤ y i := by
          have : p1 + 1 ≤ y i := Order.add_one_le_of_lt hgt_om
          simpa [p1, p2, add_assoc] using this
        rcases hp2_le.eq_or_lt with hp2_eq | hp2_lt
        · by_contra hne
          have hxi_le : x i ≤ p1 := by
            have : x i < p1 + 1 := by
              have hlt := (hE.shape.le i hi.le).lt_of_ne hne
              rwa [← hp2_eq, show p2 = p1 + 1 by simp [p1, p2, add_assoc]] at hlt
            exact Order.le_of_lt_add_one this
          let F : Finset O := {p0, p1, p2, p3}
          have hlowF : ∀ z ∈ F, z < y n := by
            intro z hz
            simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact (h01.trans (h12.trans (h23.trans h34))).trans htop
            · exact (h12.trans (h23.trans h34)).trans htop
            · exact (h23.trans h34).trans htop
            · exact h34.trans htop
          obtain ⟨f, rf, hfl⟩ := respond_ge_l1 hE (Or.inr htop) hlowF (by simp [F, p0])
          have hp0F : p0 ∈ F := by simp [F]
          have hp1F : p1 ∈ F := by simp [F]
          have hp2F : p2 ∈ F := by simp [F]
          have hp3F : p3 ∈ F := by simp [F]
          have hf_p2 : f p2 = x i := by rw [hp2_eq]; exact rf.pin i hi.le (hp2_eq ▸ hp2F)
          have hS_f : E 1 (fun s => if s = 0 then f p1 else f p2)
              (fun s => if s = 0 then f p2 else f p3) :=
            (rf.keep 1 (fun s => if s = 0 then p1 else p2) (fun s => if s = 0 then p2 else p3)
              (shiftRow_L closedUnderD_l1) (fun s hs => by
                rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
                · exact ⟨hp1F, hp2F⟩
                · exact ⟨hp2F, hp3F⟩)).congr
              (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
              (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
          have hl_lt_fp1 : l1 < f p1 := hfl.trans_lt (rf.mono _ hp0F _ hp1F h01)
          have hl_lt_fp2 : l1 < f p2 := hl_lt_fp1.trans (rf.mono _ hp1F _ hp2F h12)
          have heq_f := E_eq_of_l1_lt_y_le_l1_add_eps0_mul_omega hS_f (by omega : 0 < 1)
            (by simpa using hl_lt_fp2) (by simpa [hf_p2] using hxi_le)
            (Or.inl (by simpa using hl_lt_fp1))
          simp only [↓reduceIte] at heq_f; exact (rf.mono _ hp1F _ hp2F h12).ne heq_f
        · have hp3_le : p3 ≤ y i := by
            have : p2 + 1 ≤ y i := Order.add_one_le_of_lt hp2_lt
            simpa [p2, p3, add_assoc, add_two_eq] using this
          rcases hp3_le.eq_or_lt with hp3_eq | hp3_lt
          · by_contra hne
            have hxi_le : x i ≤ p2 := by
              have : x i < p2 + 1 := by
                have hlt := (hE.shape.le i hi.le).lt_of_ne hne
                rwa [← hp3_eq, show p3 = p2 + 1 by simp [p2, p3, add_assoc, add_two_eq]] at hlt
              exact Order.le_of_lt_add_one this
            let F : Finset O := {p0, p1, p2, p3}
            have hlowF : ∀ z ∈ F, z < y n := by
              intro z hz
              simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl
              · exact (h01.trans (h12.trans (h23.trans h34))).trans htop
              · exact (h12.trans (h23.trans h34)).trans htop
              · exact (h23.trans h34).trans htop
              · exact h34.trans htop
            obtain ⟨f, rf, hfl⟩ := respond_ge_l1 hE (Or.inr htop) hlowF (by simp [F, p0])
            have hp0F : p0 ∈ F := by simp [F]
            have hp1F : p1 ∈ F := by simp [F]
            have hp2F : p2 ∈ F := by simp [F]
            have hp3F : p3 ∈ F := by simp [F]
            have hf_p3 : f p3 = x i := by rw [hp3_eq]; exact rf.pin i hi.le (hp3_eq ▸ hp3F)
            have hfp1_ge : l1 ≤ f p1 := hfl.trans (rf.mono _ hp0F _ hp1F h01).le
            have hfp2_ge : l1 ≤ f p2 := hfp1_ge.trans (rf.mono _ hp1F _ hp2F h12).le
            have hfp3_ge : l1 ≤ f p3 := hfp2_ge.trans (rf.mono _ hp2F _ hp3F h23).le
            have hS_f : E 1 (fun s => if s = 0 then f p1 else f p2)
                (fun s => if s = 0 then f p2 else f p3) :=
              (rf.keep 1 (fun s => if s = 0 then p1 else p2) (fun s => if s = 0 then p2 else p3)
                (shiftRow_L closedUnderD_l1) (fun s hs => by
                  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
                  · exact ⟨hp1F, hp2F⟩
                  · exact ⟨hp2F, hp3F⟩)).congr
                (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
                (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
            let a' : ℕ → O := fun s => if s = 0 then f p1 - l1 else f p2 - l1
            let b' : ℕ → O := fun s => if s = 0 then f p2 - l1 else f p3 - l1
            have hsub12 : f p1 - l1 < f p2 - l1 := by
              rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le hfp1_ge,
                Ordinal.add_sub_cancel_of_le hfp2_ge]; exact rf.mono _ hp1F _ hp2F h12
            have hsub23 : f p2 - l1 < f p3 - l1 := by
              rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le hfp2_ge,
                Ordinal.add_sub_cancel_of_le hfp3_ge]; exact rf.mono _ hp2F _ hp3F h23
            have hsh' : Shape 1 a' b' := by
              refine ⟨?_, ?_, ?_⟩
              · intro s t hst ht
                obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 1 := by omega
                simpa [a'] using hsub12
              · intro s t hst ht
                obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 1 := by omega
                simpa [b'] using hsub23
              · intro s hs; rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
                · simpa [a', b'] using hsub12.le
                · simpa [a', b'] using hsub23.le
            have hb1_pos : 0 < b' 1 := by
              simp only [b', one_ne_zero, ↓reduceIte]
              exact (zero_le : (0 : O) ≤ f p1 - l1).trans_lt (hsub12.trans hsub23)
            have hb1_le1 : b' 1 ≤ eps0 * ω + 1 := by
              simp only [b', one_ne_zero, ↓reduceIte]
              rw [← add_le_add_iff_left l1, Ordinal.add_sub_cancel_of_le hfp3_ge, hf_p3]; exact hxi_le
            have hb1_le2 : b' 1 ≤ eps0 * ω + 2 :=
              hb1_le1.trans (by rw [add_two_eq]; exact (lt_add_one _).le)
            have hS_l : E 1 (fun s => l1 + a' s) (fun s => l1 + b' s) :=
              hS_f.congr
                (fun s hs => by
                  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
                  · simp [a', Ordinal.add_sub_cancel_of_le hfp1_ge]
                  · simp [a', Ordinal.add_sub_cancel_of_le hfp2_ge])
                (fun s hs => by
                  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
                  · simp [b', Ordinal.add_sub_cancel_of_le hfp2_ge]
                  · simp [b', Ordinal.add_sub_cancel_of_le hfp3_ge])
            have hS_eps := (E_L_iff_eps0 closedUnderD_l1 hsh' hb1_pos hb1_le2).mp hS_l
            have hmove : eps0 + a' 0 < eps0 + b' 0 :=
              add_lt_add_right (by simpa [a', b'] using hsub12) eps0
            have hge2 : eps0 * ω + 2 ≤ eps0 + b' 1 :=
              (eps0_mul_omega_lt_y_of_proper_move hS_eps (by omega : 0 < 1) hmove).2
            have hle1 : eps0 + b' 1 ≤ eps0 * ω + 1 := by
              calc eps0 + b' 1 ≤ eps0 + (eps0 * ω + 1) := add_le_add_right hb1_le1 eps0
                _ = eps0 * ω + 1 := by rw [← add_assoc, eps0_add_eps0_mul_omega]
            exact (hge2.trans hle1).not_gt (by rw [add_two_eq]; exact lt_add_one _)
          · have hyi_eq : y i = W1 := by
              have hge : W1 ≤ y i := by
                have : p3 + 1 ≤ y i := Order.add_one_le_of_lt hp3_lt
                rwa [show p3 + 1 = W1 by simp [p3, W1, D_eq, add_assoc]] at this
              exact le_antisymm hyi hge
            by_contra hne
            have hlt : x i < W1 := hyi_eq ▸ (hE.shape.le i hi.le).lt_of_ne hne
            obtain ⟨V, hp4V, hV_le, hgd⟩ := guard_W1
            obtain ⟨f, rf⟩ := hE.respond V (fun z hz => (hV_le z hz).trans_lt htop)
            have hup : W1 ≤ f W1 := hgd f (posMap_of_response rf)
            have hpin : f W1 = x i := by rw [← hyi_eq]; exact rf.pin i hi.le (hyi_eq.symm ▸ hp4V)
            exact hlt.not_ge (hpin ▸ hup)

/-- **Complete wall periodicity below `l_ω = D₁ · ω = ε₀ · ω³`:**
for every `n : ℕ` and every ordinal `r`, `D₁ · n + r` is a `Wall` iff `r` is a `Wall`. -/
theorem wall_D1_mul_add (n : ℕ) (r : O) : Wall (D1 * (n : O) + r) ↔ Wall r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_step, add_assoc]
    change Wall (W1 + 1 + (D1 * (n : O) + r)) ↔ Wall r
    rw [wall_add wall_W1, ih]

/-- Every block top `D₁ · n + W₁` is a `Wall`. -/
theorem wall_D1_mul_add_W1 (n : ℕ) : Wall (D1 * (n : O) + W1) :=
  (wall_D1_mul_add n W1).mpr wall_W1

/-- **Wall-step theorem for all finite multiples `l₁ · (n + 1) = ε₀ · ω² · (n + 1)`:**
`l₁ · (n + 1) + D` is a `Wall` unconditionally in ZFC for every `n : ℕ`. -/
theorem wall_l1_mul_succ_add_D (n : ℕ) : Wall (l1 * ((n + 1 : ℕ) : O) + D) := by
  rw [← D1_mul_add_l1 n, add_assoc]
  exact wall_D1_mul_add_W1 n

/-- The wall pattern restarts after `l₁ · (n + 1) + D` for every `n : ℕ`. -/
theorem wall_l1_mul_succ_add_D_add (n : ℕ) (q : O) :
    Wall (l1 * ((n + 1 : ℕ) : O) + D + 1 + q) ↔ Wall q :=
  wall_add (wall_l1_mul_succ_add_D n)

/-- `l_ω = D₁ · ω = ε₀ · ω³` is closed under `D`-wall steps. -/
theorem closedUnderD_lOm : ClosedUnderD lOm := by
  refine ⟨lOm_pos, fun e he => ?_⟩
  obtain ⟨n, hn⟩ := lt_lOm_iff.mp he
  refine ⟨D1 * (n : O) + W1, hn.le.trans le_self_add, wall_D1_mul_add_W1 n, ?_⟩
  have hD_lt_D1 : D < D1 := (le_add_self : D ≤ l1 + D).trans_lt (lt_add_one W1)
  calc D1 * (n : O) + W1 + 1 + D
      = D1 * (n : O) + (W1 + 1) + D := by rw [add_assoc (D1 * (n : O))]
    _ = D1 * ((n + 1 : ℕ) : O) + D := by rw [D1_mul_succ]; rfl
    _ < D1 * ((n + 1 : ℕ) : O) + D1 := add_lt_add_right hD_lt_D1 _
    _ = D1 * ((n + 2 : ℕ) : O) := (D1_mul_succ (n + 1)).symm
    _ < lOm := D1_mul_nat_lt_lOm (n + 2)

end FiniteMultiples

/-! ### Section 3: Breakdown of the `+ D` Wall-Step Law at `l_ω = D₁ · ω = ε₀ · ω³` -/

section SecondOrderLimit

/-- Shared `keep` step translating a response `f'` above `l_ω` (bounded by `l_ω + D`)
back to `h` above `l₁` (bounded by `l₁ + D`). -/
lemma keep_lOm_to_l1 {G F_lift : Finset O}
    (hlow : ∀ z ∈ G, z < l1 + D)
    (hlOm_mem : lOm ∈ F_lift)
    (h_sub : ∀ z ∈ G, l1 < z → lOm + (z - l1) ∈ F_lift)
    {f' : O → O} (hf'lOm : lOm ≤ f' lOm)
    (hf'_mono : ∀ z ∈ F_lift, ∀ w ∈ F_lift, z < w → f' z < f' w)
    (hf'_bound : ∀ z ∈ F_lift, f' z < lOm + D)
    (hf'_keep : ∀ k u v, E k u v → (∀ i ≤ k, u i ∈ F_lift ∧ v i ∈ F_lift) → E k (f' ∘ u) (f' ∘ v)) :
    let h : O → O := fun z => if z ≤ l1 then z else l1 + (f' (lOm + (z - l1)) - lOm)
    ∀ r u v, E r u v → (∀ i ≤ r, u i ∈ G ∧ v i ∈ G) → E r (h ∘ u) (h ∘ v) := by
  intro h r u v hE inG
  have hh_mono : ∀ z ∈ G, ∀ w ∈ G, z < w → h z < h w := by
    intro z hz w hw hzw
    dsimp only [h]
    by_cases hzl : z ≤ l1
    · rw [if_pos hzl]
      by_cases hwl : w ≤ l1
      · rw [if_pos hwl]; exact hzw
      · rw [if_neg hwl]
        have hw_gt : l1 < w := not_le.mp hwl
        have hflt : lOm < f' (lOm + (w - l1)) :=
          hf'lOm.trans_lt (hf'_mono lOm hlOm_mem _ (h_sub w hw hw_gt)
            (by simpa using add_lt_add_right (ord_sub_pos hw_gt) lOm))
        exact hzl.trans_lt (by simpa using add_lt_add_right (ord_sub_pos hflt) l1)
    · have hz_gt : l1 < z := not_le.mp hzl
      have hw_gt : l1 < w := hz_gt.trans hzw
      rw [if_neg hzl, if_neg (not_le_of_gt hw_gt)]
      have hsub_lt : z - l1 < w - l1 := by
        rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le hz_gt.le,
          Ordinal.add_sub_cancel_of_le hw_gt.le]; exact hzw
      have hflt := hf'_mono _ (h_sub z hz hz_gt) _ (h_sub w hw hw_gt) (add_lt_add_right hsub_lt lOm)
      have hge_z : lOm ≤ f' (lOm + (z - l1)) :=
        hf'lOm.trans (hf'_mono lOm hlOm_mem _ (h_sub z hz hz_gt)
          (by simpa using add_lt_add_right (ord_sub_pos hz_gt) lOm)).le
      have hsub2 : f' (lOm + (z - l1)) - lOm < f' (lOm + (w - l1)) - lOm := by
        rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le hge_z,
          Ordinal.add_sub_cancel_of_le (hge_z.trans hflt.le)]; exact hflt
      exact add_lt_add_right hsub2 l1
  have hsh_h : Shape r (h ∘ u) (h ∘ v) := shape_map hh_mono hE.shape inG
  rcases lt_trichotomy (v r) l1 with hvr_lt | hvr_eq | hvr_gt
  · have hlt_all : ∀ i ≤ r, u i ≤ l1 ∧ v i ≤ l1 := fun i hi => by
      have hvi : v i < l1 := by
        rcases hi.eq_or_lt with rfl | hlt
        · exact hvr_lt
        · exact (hE.shape.right i r hlt le_rfl).trans hvr_lt
      exact ⟨((hE.shape.le i hi).trans_lt hvi).le, hvi.le⟩
    exact hE.congr (fun i hi => (if_pos (hlt_all i hi).1).symm)
      (fun i hi => (if_pos (hlt_all i hi).2).symm)
  · have heq := row_eq_at_limit_of_walls closedUnderD_l1.walls_cofinal hE hvr_eq
    exact (E.refl hsh_h.left).congr (fun _ _ => rfl) (fun i hi => congrArg h (heq i hi))
  · -- `l1 < v r < l1 + D`, so `0 < v r - l1 ≤ ε₀ · ω + 2`.
    have hvr_sub_pos : 0 < v r - l1 := ord_sub_pos hvr_gt
    have hvr_sub_le : v r - l1 ≤ eps0 * ω + 2 := by
      have hlt : v r - l1 < D := by
        rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le hvr_gt.le]
        exact hlow (v r) (inG r le_rfl).2
      rw [D_eq] at hlt; exact Order.le_of_lt_add_one hlt
    have hvr_le_top : v r ≤ l1 + (eps0 * ω + 2) := by
      rw [← Ordinal.add_sub_cancel_of_le hvr_gt.le]; exact add_le_add_right hvr_sub_le l1
    have hur_ge : l1 ≤ u r := by
      by_contra! hlt
      obtain ⟨w, uw, wl, W⟩ := closedUnderD_l1.walls_cofinal (u r) hlt
      exact (W.split hE (wl.trans hvr_gt)).1.not_ge uw
    have hhv_gt : l1 < h (v r) := by
      dsimp only [h]; rw [if_neg (not_le_of_gt hvr_gt)]
      have hflt : lOm < f' (lOm + (v r - l1)) :=
        hf'lOm.trans_lt (hf'_mono lOm hlOm_mem _ (h_sub (v r) (inG r le_rfl).2 hvr_gt)
          (by simpa using add_lt_add_right hvr_sub_pos lOm))
      simpa using add_lt_add_right (ord_sub_pos hflt) l1
    have hhv_lt_D : h (v r) < l1 + D := by
      dsimp only [h]; rw [if_neg (not_le_of_gt hvr_gt)]
      have hge : lOm ≤ f' (lOm + (v r - l1)) :=
        hf'lOm.trans (hf'_mono lOm hlOm_mem _ (h_sub (v r) (inG r le_rfl).2 hvr_gt)
          (by simpa using add_lt_add_right hvr_sub_pos lOm)).le
      have hfb := hf'_bound _ (h_sub (v r) (inG r le_rfl).2 hvr_gt)
      have hsub_lt : f' (lOm + (v r - l1)) - lOm < D := by
        rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le hge]; exact hfb
      exact add_lt_add_right hsub_lt l1
    have hhv_sub_le : h (v r) - l1 ≤ eps0 * ω + 2 := by
      have hlt : h (v r) - l1 < D := by
        rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le hhv_gt.le]; exact hhv_lt_D
      rw [D_eq] at hlt; exact Order.le_of_lt_add_one hlt
    have hreach_hv : Reach l1 (h (v r)) :=
      Reach.lower (reach_L_add_D closedUnderD_l1) hhv_gt.le hhv_lt_D.le
    classical
    have hex : ∃ j0, j0 ≤ r ∧ l1 ≤ u j0 := ⟨r, le_rfl, hur_ge⟩
    set j0 := Nat.find hex
    have hj0_spec : j0 ≤ r ∧ l1 ≤ u j0 := Nat.find_spec hex
    have hj0_min : ∀ i < j0, u i = v i ∧ v i < l1 := fun i hi => by
      have hui_lt : u i < l1 := by
        by_contra! hge
        exact Nat.find_min hex hi ⟨hi.le.trans hj0_spec.1, hge⟩
      obtain ⟨w, uw, wl, W⟩ := closedUnderD_l1.walls_cofinal (u i) hui_lt
      have heq := (W.split hE (wl.trans hvr_gt)).2 i (hi.le.trans hj0_spec.1) uw
      exact ⟨heq, heq ▸ hui_lt⟩
    rcases hj0_spec.2.lt_or_eq with huj0_gt | huj0_eq
    · -- `l1 < u j0`
      rcases (Nat.zero_le j0).eq_or_lt with hj0_zero | hj0_pos
      · -- `j0 = 0`, `l1 < u 0`
        have hu0_gt : l1 < u 0 := hj0_zero ▸ huj0_gt
        have hgt_all : ∀ s ≤ r, l1 < u s ∧ l1 < v s := fun s hs => by
          have hus : l1 < u s := by
            rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
            · exact h0' ▸ hu0_gt
            · exact hu0_gt.trans (hE.shape.left 0 s hpos hs)
          exact ⟨hus, hus.trans_le (hE.shape.le s hs)⟩
        let a' : ℕ → O := fun s => u s - l1
        let b' : ℕ → O := fun s => v s - l1
        have hsh' : Shape r a' b' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le (hgt_all s (hst.le.trans ht)).1.le,
               Ordinal.add_sub_cancel_of_le (hgt_all t ht).1.le]; exact hE.shape.left s t hst ht,
           fun s t hst ht => by
             rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le (hgt_all s (hst.le.trans ht)).2.le,
               Ordinal.add_sub_cancel_of_le (hgt_all t ht).2.le]; exact hE.shape.right s t hst ht,
           fun s hs => by
             rw [← add_le_add_iff_left l1, Ordinal.add_sub_cancel_of_le (hgt_all s hs).1.le,
               Ordinal.add_sub_cancel_of_le (hgt_all s hs).2.le]; exact hE.shape.le s hs⟩
        have hE_l1 : E r (fun s => l1 + a' s) (fun s => l1 + b' s) :=
          hE.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hgt_all s hs).1.le).symm)
            (fun s hs => (Ordinal.add_sub_cancel_of_le (hgt_all s hs).2.le).symm)
        have hE_lOm := (E_L_iff_eps0 closedUnderD_lOm hsh' hvr_sub_pos hvr_sub_le).mpr
          ((E_L_iff_eps0 closedUnderD_l1 hsh' hvr_sub_pos hvr_sub_le).mp hE_l1)
        have hE_flOm := hf'_keep r (fun s => lOm + a' s) (fun s => lOm + b' s) hE_lOm (fun s hs =>
          ⟨h_sub (u s) (inG s hs).1 (hgt_all s hs).1, h_sub (v s) (inG s hs).2 (hgt_all s hs).2⟩)
        have hf_gt : ∀ s ≤ r, lOm < f' (lOm + a' s) ∧ lOm < f' (lOm + b' s) := fun s hs => by
          have ha : lOm < f' (lOm + a' s) :=
            hf'lOm.trans_lt (hf'_mono lOm hlOm_mem _ (h_sub (u s) (inG s hs).1 (hgt_all s hs).1)
              (by simpa using add_lt_add_right (ord_sub_pos (hgt_all s hs).1) lOm))
          exact ⟨ha, ha.trans_le (hE_flOm.shape.le s hs)⟩
        let a'' : ℕ → O := fun s => f' (lOm + a' s) - lOm
        let b'' : ℕ → O := fun s => f' (lOm + b' s) - lOm
        have hsh'' : Shape r a'' b'' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hf_gt s (hst.le.trans ht)).1.le,
               Ordinal.add_sub_cancel_of_le (hf_gt t ht).1.le]; exact hE_flOm.shape.left s t hst ht,
           fun s t hst ht => by
             rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hf_gt s (hst.le.trans ht)).2.le,
               Ordinal.add_sub_cancel_of_le (hf_gt t ht).2.le]; exact hE_flOm.shape.right s t hst ht,
           fun s hs => by
             rw [← add_le_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hf_gt s hs).1.le,
               Ordinal.add_sub_cancel_of_le (hf_gt s hs).2.le]; exact hE_flOm.shape.le s hs⟩
        have hb''_pos : 0 < b'' r := ord_sub_pos (hf_gt r le_rfl).2
        have hb''_le : b'' r ≤ eps0 * ω + 2 := by
          have : b'' r = h (v r) - l1 := by simp [b'', b', h, not_le_of_gt hvr_gt]
          exact this ▸ hhv_sub_le
        have hE_lOm2 : E r (fun s => lOm + a'' s) (fun s => lOm + b'' s) :=
          hE_flOm.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hf_gt s hs).1.le).symm)
            (fun s hs => (Ordinal.add_sub_cancel_of_le (hf_gt s hs).2.le).symm)
        have hE_l12 := (E_L_iff_eps0 closedUnderD_l1 hsh'' hb''_pos hb''_le).mpr
          ((E_L_iff_eps0 closedUnderD_lOm hsh'' hb''_pos hb''_le).mp hE_lOm2)
        exact hE_l12.congr
          (fun s hs => by simp [Function.comp, h, not_le_of_gt (hgt_all s hs).1, a'', a'])
          (fun s hs => by simp [Function.comp, h, not_le_of_gt (hgt_all s hs).2, b'', b'])
      · rcases hj0_spec.1.eq_or_lt with hj0_eq | hj0_lt
        · -- `0 < j0 = r`, `l1 < u r`
          obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          have hvr'_lt : v r' < l1 := (hj0_min r' (by omega)).2
          have hur_gt : l1 < u (r' + 1) := by simpa [hj0_eq] using huj0_gt
          exact E_of_reach_between hsh_h
            (fun i hi => by simp [Function.comp, (hj0_min i (by omega)).1])
            (by simp [Function.comp, h, hvr'_lt.le, hvr'_lt])
            (by simp [Function.comp, h, not_le_of_gt hur_gt]) hreach_hv
        · -- `0 < j0 < r`, `l1 < u j0`
          have hE_eps := E_L_drop_pin closedUnderD_l1 hE.shape hj0_pos hj0_lt hj0_min hj0_spec.2
            hvr_gt hvr_le_top hE
          have hgt_all : ∀ s ≤ r - j0, l1 < u (j0 + s) ∧ l1 < v (j0 + s) := fun s hs => by
            have hus : l1 < u (j0 + s) := by
              rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
              · simpa [← h0'] using huj0_gt
              · exact huj0_gt.trans (hE.shape.left j0 (j0 + s) (by omega) (by omega))
            exact ⟨hus, hus.trans_le (hE.shape.le (j0 + s) (by omega))⟩
          let a' : ℕ → O := fun s => u (j0 + s) - l1
          let b' : ℕ → O := fun s => v (j0 + s) - l1
          have hsh' : Shape (r - j0) a' b' :=
            ⟨fun s t hst ht => by
               rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le (hgt_all s (hst.le.trans ht)).1.le,
                 Ordinal.add_sub_cancel_of_le (hgt_all t ht).1.le]; exact hE.shape.left (j0 + s) (j0 + t) (by omega) (by omega),
             fun s t hst ht => by
               rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le (hgt_all s (hst.le.trans ht)).2.le,
                 Ordinal.add_sub_cancel_of_le (hgt_all t ht).2.le]; exact hE.shape.right (j0 + s) (j0 + t) (by omega) (by omega),
             fun s hs => by
               rw [← add_le_add_iff_left l1, Ordinal.add_sub_cancel_of_le (hgt_all s hs).1.le,
                 Ordinal.add_sub_cancel_of_le (hgt_all s hs).2.le]; exact hE.shape.le (j0 + s) (by omega)⟩
          have hb'_top_eq : b' (r - j0) = v r - l1 := by dsimp only [b']; rw [show j0 + (r - j0) = r by omega]
          have hE_lOm := (E_L_iff_eps0 closedUnderD_lOm hsh' (hb'_top_eq ▸ hvr_sub_pos) (hb'_top_eq ▸ hvr_sub_le)).mpr hE_eps
          have hE_flOm := hf'_keep (r - j0) (fun s => lOm + a' s) (fun s => lOm + b' s) hE_lOm (fun s hs =>
            ⟨h_sub (u (j0 + s)) (inG (j0 + s) (by omega)).1 (hgt_all s hs).1,
             h_sub (v (j0 + s)) (inG (j0 + s) (by omega)).2 (hgt_all s hs).2⟩)
          have hf_gt : ∀ s ≤ r - j0, lOm < f' (lOm + a' s) ∧ lOm < f' (lOm + b' s) := fun s hs => by
            have ha : lOm < f' (lOm + a' s) :=
              hf'lOm.trans_lt (hf'_mono lOm hlOm_mem _ (h_sub (u (j0 + s)) (inG (j0 + s) (by omega)).1 (hgt_all s hs).1)
                (by simpa using add_lt_add_right (ord_sub_pos (hgt_all s hs).1) lOm))
            exact ⟨ha, ha.trans_le (hE_flOm.shape.le s hs)⟩
          let a'' : ℕ → O := fun s => f' (lOm + a' s) - lOm
          let b'' : ℕ → O := fun s => f' (lOm + b' s) - lOm
          have hsh'' : Shape (r - j0) a'' b'' :=
            ⟨fun s t hst ht => by
               rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hf_gt s (hst.le.trans ht)).1.le,
                 Ordinal.add_sub_cancel_of_le (hf_gt t ht).1.le]; exact hE_flOm.shape.left s t hst ht,
             fun s t hst ht => by
               rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hf_gt s (hst.le.trans ht)).2.le,
                 Ordinal.add_sub_cancel_of_le (hf_gt t ht).2.le]; exact hE_flOm.shape.right s t hst ht,
             fun s hs => by
               rw [← add_le_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hf_gt s hs).1.le,
                 Ordinal.add_sub_cancel_of_le (hf_gt s hs).2.le]; exact hE_flOm.shape.le s hs⟩
          have hb''_pos : 0 < b'' (r - j0) := ord_sub_pos (hf_gt (r - j0) le_rfl).2
          have hb''_le : b'' (r - j0) ≤ eps0 * ω + 2 := by
            have : b'' (r - j0) = h (v r) - l1 := by
              dsimp only [b'', b', h]; rw [show j0 + (r - j0) = r by omega, if_neg (not_le_of_gt hvr_gt), Ordinal.add_sub_cancel]
            exact this ▸ hhv_sub_le
          have hE_lOm2 : E (r - j0) (fun s => lOm + a'' s) (fun s => lOm + b'' s) :=
            hE_flOm.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hf_gt s hs).1.le).symm)
              (fun s hs => (Ordinal.add_sub_cancel_of_le (hf_gt s hs).2.le).symm)
          have hE_l12 := (E_L_iff_eps0 closedUnderD_l1 hsh'' hb''_pos hb''_le).mpr
            ((E_L_iff_eps0 closedUnderD_lOm hsh'' hb''_pos hb''_le).mp hE_lOm2)
          refine E_params_prefix j0 r (h ∘ u) (h ∘ v) hsh_h hj0_lt.le
            (fun i hi => by simp [Function.comp, (hj0_min i hi).1]) ?_
          exact hE_l12.congr
            (fun s hs => by simp [Function.comp, h, not_le_of_gt (hgt_all s hs).1, a'', a'])
            (fun s hs => by simp [Function.comp, h, not_le_of_gt (hgt_all s hs).2, b'', b'])
    · -- `u j0 = l1`
      rcases hj0_spec.1.eq_or_lt with hj0_eq | hj0_lt
      · -- `j0 = r`, `u r = l1`
        have hur_eq : u r = l1 := (hj0_eq ▸ huj0_eq).symm
        cases r with
        | zero =>
          exact hreach_hv.congr
            (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp [Function.comp, h, hur_eq])
            (fun i hi => by obtain rfl := Nat.le_zero.mp hi; rfl)
        | succ r' =>
          have hvr'_lt : v r' < l1 := (hj0_min r' (by omega)).2
          exact E_of_reach_between hsh_h
            (fun i hi => by simp [Function.comp, (hj0_min i (by omega)).1])
            (by simp [Function.comp, h, hvr'_lt.le, hvr'_lt])
            (by simp [Function.comp, h, hur_eq]) hreach_hv
      · -- `j0 < r`, `u j0 = l1`: by `no_move_across_L`, `v j0 = l1`!
        have hvj0_eq : v j0 = l1 := by
          have heq := no_move_across_L closedUnderD_l1 hE hvr_gt hj0_lt huj0_eq.ge
            (hlow (v j0) (inG j0 hj0_lt.le).2).le
          exact heq.symm.trans huj0_eq.symm
        have hge_tail : ∀ s ≤ r - j0, l1 ≤ u (j0 + s) ∧ l1 ≤ v (j0 + s) := fun s hs => by
          have hus : l1 ≤ u (j0 + s) := by
            rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
            · simpa [← h0'] using huj0_eq.le
            · exact huj0_eq.le.trans (hE.shape.left j0 (j0 + s) (by omega) (by omega)).le
          exact ⟨hus, hus.trans (hE.shape.le (j0 + s) (by omega))⟩
        have hgt_tail_pos : ∀ s ≤ r - j0, 0 < s → l1 < u (j0 + s) ∧ l1 < v (j0 + s) := fun s hs hspos => by
          have hus : l1 < u (j0 + s) := huj0_eq.le.trans_lt (hE.shape.left j0 (j0 + s) (by omega) (by omega))
          exact ⟨hus, hus.trans_le (hE.shape.le (j0 + s) (by omega))⟩
        let a' : ℕ → O := fun s => u (j0 + s) - l1
        let b' : ℕ → O := fun s => v (j0 + s) - l1
        have ha'0 : a' 0 = 0 := by simp [a', ← huj0_eq]
        have hb'0 : b' 0 = 0 := by simp [b', hvj0_eq]
        have hsh' : Shape (r - j0) a' b' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le (hge_tail s (hst.le.trans ht)).1,
               Ordinal.add_sub_cancel_of_le (hge_tail t ht).1]; exact hE.shape.left (j0 + s) (j0 + t) (by omega) (by omega),
           fun s t hst ht => by
             rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le (hge_tail s (hst.le.trans ht)).2,
               Ordinal.add_sub_cancel_of_le (hge_tail t ht).2]; exact hE.shape.right (j0 + s) (j0 + t) (by omega) (by omega),
           fun s hs => by
             rw [← add_le_add_iff_left l1, Ordinal.add_sub_cancel_of_le (hge_tail s hs).1,
               Ordinal.add_sub_cancel_of_le (hge_tail s hs).2]; exact hE.shape.le (j0 + s) (by omega)⟩
        have hb'_top_eq : b' (r - j0) = v r - l1 := by dsimp only [b']; rw [show j0 + (r - j0) = r by omega]
        have hE_eps : E (r - j0) (fun s => eps0 + a' s) (fun s => eps0 + b' s) := by
          rcases (Nat.zero_le j0).eq_or_lt with hj0_zero | hj0_pos
          · have h0 : j0 = 0 := hj0_zero.symm
            have hE_l1 : E (r - j0) (fun s => l1 + a' s) (fun s => l1 + b' s) := by
              rw [show r - j0 = r by omega]
              exact hE.congr
                (fun s hs => by
                  dsimp only [a']; rw [h0, Nat.zero_add]
                  exact (Ordinal.add_sub_cancel_of_le (by simpa [h0] using (hge_tail s (by omega)).1)).symm)
                (fun s hs => by
                  dsimp only [b']; rw [h0, Nat.zero_add]
                  exact (Ordinal.add_sub_cancel_of_le (by simpa [h0] using (hge_tail s (by omega)).2)).symm)
            exact (E_L_iff_eps0 closedUnderD_l1 hsh' (hb'_top_eq ▸ hvr_sub_pos) (hb'_top_eq ▸ hvr_sub_le)).mp hE_l1
          · exact E_L_drop_pin closedUnderD_l1 hE.shape hj0_pos hj0_lt hj0_min hj0_spec.2
              hvr_gt hvr_le_top hE
        have hE_lOm := (E_L_iff_eps0 closedUnderD_lOm hsh' (hb'_top_eq ▸ hvr_sub_pos) (hb'_top_eq ▸ hvr_sub_le)).mpr hE_eps
        have hE_flOm := hf'_keep (r - j0) (fun s => lOm + a' s) (fun s => lOm + b' s) hE_lOm (fun s hs => by
          rcases (Nat.zero_le s).eq_or_lt with h0' | hspos
          · subst h0'; simp [ha'0, hb'0, hlOm_mem]
          · exact ⟨h_sub (u (j0 + s)) (inG (j0 + s) (by omega)).1 (hgt_tail_pos s hs hspos).1,
              h_sub (v (j0 + s)) (inG (j0 + s) (by omega)).2 (hgt_tail_pos s hs hspos).2⟩)
        have hf_ge : ∀ s ≤ r - j0, lOm ≤ f' (lOm + a' s) ∧ lOm ≤ f' (lOm + b' s) := fun s hs => by
          have ha : lOm ≤ f' (lOm + a' s) := by
            rcases (Nat.zero_le s).eq_or_lt with h0' | hspos
            · subst h0'; simpa [ha'0] using hf'lOm
            · exact hf'lOm.trans (hf'_mono lOm hlOm_mem _
                (h_sub (u (j0 + s)) (inG (j0 + s) (by omega)).1 (hgt_tail_pos s hs hspos).1)
                (by simpa using add_lt_add_right (ord_sub_pos (hgt_tail_pos s hs hspos).1) lOm)).le
          exact ⟨ha, ha.trans (hE_flOm.shape.le s hs)⟩
        let a'' : ℕ → O := fun s => f' (lOm + a' s) - lOm
        let b'' : ℕ → O := fun s => f' (lOm + b' s) - lOm
        have hsh'' : Shape (r - j0) a'' b'' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hf_ge s (hst.le.trans ht)).1,
               Ordinal.add_sub_cancel_of_le (hf_ge t ht).1]; exact hE_flOm.shape.left s t hst ht,
           fun s t hst ht => by
             rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hf_ge s (hst.le.trans ht)).2,
               Ordinal.add_sub_cancel_of_le (hf_ge t ht).2]; exact hE_flOm.shape.right s t hst ht,
           fun s hs => by
             rw [← add_le_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hf_ge s hs).1,
               Ordinal.add_sub_cancel_of_le (hf_ge s hs).2]; exact hE_flOm.shape.le s hs⟩
        have hb''_eq_hv : b'' (r - j0) = h (v r) - l1 := by
          dsimp only [b'', b', h]; rw [show j0 + (r - j0) = r by omega, if_neg (not_le_of_gt hvr_gt), Ordinal.add_sub_cancel]
        have hb''_pos : 0 < b'' (r - j0) := hb''_eq_hv ▸ ord_sub_pos hhv_gt
        have hb''_le : b'' (r - j0) ≤ eps0 * ω + 2 := hb''_eq_hv ▸ hhv_sub_le
        have hE_lOm2 : E (r - j0) (fun s => lOm + a'' s) (fun s => lOm + b'' s) :=
          hE_flOm.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hf_ge s hs).1).symm)
            (fun s hs => (Ordinal.add_sub_cancel_of_le (hf_ge s hs).2).symm)
        have hE_l12 := (E_L_iff_eps0 closedUnderD_l1 hsh'' hb''_pos hb''_le).mpr
          ((E_L_iff_eps0 closedUnderD_lOm hsh'' hb''_pos hb''_le).mp hE_lOm2)
        refine E_replace_fixed_prefix_with_lower (j := j0 + 1) (p := l1 + (f' lOm - lOm)) hsh_h
          (Nat.succ_pos j0) hj0_lt (fun i hi => ?_) ?_
        · rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hilt | rfl
          · obtain ⟨heq, hlt⟩ := hj0_min i hilt
            exact ⟨by simp [Function.comp, heq],
              by simp only [Function.comp, h, if_pos hlt.le]; exact hlt.le.trans le_self_add⟩
          · exact ⟨by simp [Function.comp, ← huj0_eq, hvj0_eq],
              by simp only [Function.comp, h, hvj0_eq, if_pos le_rfl]; exact le_self_add⟩
        · have hsub_eq : r - (j0 + 1) + 1 = r - j0 := by omega
          rw [hsub_eq]
          exact hE_l12.congr
            (fun s hs => by
              cases s with
              | zero => simp [cons, a'', ha'0]
              | succ s' =>
                have hpos : 0 < s' + 1 := Nat.succ_pos s'
                have hgt := (hgt_tail_pos (s' + 1) hs hpos).1
                have heq_idx : j0 + 1 + s' = j0 + (s' + 1) := by omega
                simp [cons, Function.comp, heq_idx, h, not_le_of_gt hgt, a'', a'])
            (fun s hs => by
              cases s with
              | zero => simp [cons, b'', hb'0]
              | succ s' =>
                have hpos : 0 < s' + 1 := Nat.succ_pos s'
                have hgt := (hgt_tail_pos (s' + 1) hs hpos).2
                have heq_idx : j0 + 1 + s' = j0 + (s' + 1) := by omega
                simp [cons, Function.comp, heq_idx, h, not_le_of_gt hgt, b'', b'])

/-- Transfer at roof `D`: any unpinned row `E k (l_ω + a) (l_ω + b)` with `b k = D` transfers
down to `E k (l₁ + a) (l₁ + b)`. -/
theorem E_lOm_to_l1_at_D {k : ℕ} {a b : ℕ → O} (hsh : Shape k a b) (hbk : b k = D)
    (hE : E k (fun s => lOm + a s) (fun s => lOm + b s)) :
    E k (fun s => l1 + a s) (fun s => l1 + b s) := by
  by_cases h0 : k = 0 ∧ a 0 = 0
  · obtain ⟨rfl, ha0⟩ := h0
    exact (reach_L_add_D closedUnderD_l1).congr
      (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp [ha0])
      (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp [hbk])
  · have hcase : 0 < a 0 ∨ (0 < k ∧ a 0 = 0 ∧ b 0 = 0) := by
      rcases (zero_le : (0 : O) ≤ a 0).eq_or_lt with ha0 | ha0_pos
      · right
        have hk_pos : 0 < k := by by_contra h; exact h0 ⟨by omega, ha0.symm⟩
        have hb0_eq : b 0 = 0 := by
          have heq := no_move_across_L closedUnderD_lOm hE
            (by simpa [hbk] using add_lt_add_right D_pos lOm) hk_pos
            (by simp [← ha0]) (add_le_add_right (hbk ▸ (hsh.right 0 k hk_pos le_rfl).le) lOm)
          have : a 0 = b 0 := (add_right_inj lOm).mp heq
          exact this.symm.trans ha0.symm
        exact ⟨hk_pos, ha0.symm, hb0_eq⟩
      · exact Or.inl ha0_pos
    have hsh_l1 : Shape k (fun s => l1 + a s) (fun s => l1 + b s) :=
      ⟨fun i j hij hj => add_lt_add_right (hsh.left i j hij hj) l1,
       fun i j hij hj => add_lt_add_right (hsh.right i j hij hj) l1,
       fun i hi => add_le_add_right (hsh.le i hi) l1⟩
    refine unfold_E.mpr ⟨hsh_l1, fun G hlow => ?_⟩
    classical
    let F_lift : Finset O :=
      insert lOm ((G.filter (l1 < ·)).image (fun z => lOm + (z - l1)))
    have hlOm_mem : lOm ∈ F_lift := Finset.mem_insert_self _ _
    have h_sub : ∀ z ∈ G, l1 < z → lOm + (z - l1) ∈ F_lift := fun z hz hzl =>
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzl⟩, rfl⟩)
    have hlow_lift : ∀ z ∈ F_lift, z < lOm + b k := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simpa [hbk] using add_lt_add_right D_pos lOm
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hwG, hwl⟩ := Finset.mem_filter.mp hw
        have hlt : w - l1 < b k := by
          rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le hwl.le]; exact hlow w hwG
        exact add_lt_add_right hlt lOm
    obtain ⟨f', rf'⟩ := hE.respond F_lift hlow_lift
    have hf'lOm : f' lOm = lOm := by
      rcases hcase with ha0_pos | ⟨_, ha0, hb0⟩
      · exact rf'.fix lOm hlOm_mem (by simpa using add_lt_add_right ha0_pos lOm)
      · have hpin := rf'.pin 0 (Nat.zero_le k) (by simpa [hb0] using hlOm_mem)
        simpa [ha0, hb0] using hpin
    let h : O → O := fun z => if z ≤ l1 then z else l1 + (f' (lOm + (z - l1)) - lOm)
    have hf'_bound_D : ∀ z ∈ F_lift, f' z < lOm + D := fun z hz =>
      (rf'.bound z hz).trans_le (add_le_add_right (hbk ▸ hsh.le k le_rfl) lOm)
    have hh_mono : ∀ z ∈ G, ∀ w ∈ G, z < w → h z < h w := fun z hz w hw hzw => by
      dsimp only [h]
      by_cases hzl : z ≤ l1
      · rw [if_pos hzl]
        by_cases hwl : w ≤ l1
        · rw [if_pos hwl]; exact hzw
        · rw [if_neg hwl]
          have hw_gt := not_le.mp hwl
          have hflt : lOm < f' (lOm + (w - l1)) :=
            hf'lOm.ge.trans_lt (rf'.mono lOm hlOm_mem _ (h_sub w hw hw_gt)
              (by simpa using add_lt_add_right (ord_sub_pos hw_gt) lOm))
          exact hzl.trans_lt (by simpa using add_lt_add_right (ord_sub_pos hflt) l1)
      · have hz_gt := not_le.mp hzl
        have hw_gt := hz_gt.trans hzw
        rw [if_neg hzl, if_neg (not_le_of_gt hw_gt)]
        have hsub_lt : z - l1 < w - l1 := by
          rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le hz_gt.le,
            Ordinal.add_sub_cancel_of_le hw_gt.le]; exact hzw
        have hflt := rf'.mono _ (h_sub z hz hz_gt) _ (h_sub w hw hw_gt) (add_lt_add_right hsub_lt lOm)
        have hge_z : lOm ≤ f' (lOm + (z - l1)) :=
          hf'lOm.ge.trans (rf'.mono lOm hlOm_mem _ (h_sub z hz hz_gt)
            (by simpa using add_lt_add_right (ord_sub_pos hz_gt) lOm)).le
        have hsub2 : f' (lOm + (z - l1)) - lOm < f' (lOm + (w - l1)) - lOm := by
          rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le hge_z,
            Ordinal.add_sub_cancel_of_le (hge_z.trans hflt.le)]; exact hflt
        exact add_lt_add_right hsub2 l1
    refine ⟨h, hh_mono, ?_, ?_, ?_,
      keep_lOm_to_l1 (hbk ▸ hlow) hlOm_mem h_sub hf'lOm.ge rf'.mono hf'_bound_D rf'.keep⟩
    · intro z hz hzlt
      dsimp only [h]
      split_ifs with hzl
      · rfl
      · have hz_gt := not_le.mp hzl
        have hsub_lt : z - l1 < a 0 := by
          rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le hz_gt.le]; exact hzlt
        have hfix := rf'.fix _ (h_sub z hz hz_gt) (add_lt_add_right hsub_lt lOm)
        rw [hfix, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel_of_le hz_gt.le]
    · intro s hs hmem
      dsimp only [h]
      rcases (zero_le : (0 : O) ≤ b s).eq_or_lt with hbs | hbs_pos
      · have has : a s = 0 := le_antisymm ((hsh.le s hs).trans hbs.symm.le) zero_le
        simp [← hbs, has]
      · have hgt : l1 < l1 + b s := by simpa using add_lt_add_right hbs_pos l1
        rw [if_neg (not_le_of_gt hgt), Ordinal.add_sub_cancel]
        have hpin := rf'.pin s hs (by simpa [Ordinal.add_sub_cancel] using h_sub _ hmem hgt)
        rw [hpin, Ordinal.add_sub_cancel]
    · intro z hz
      dsimp only [h]
      split_ifs with hzl
      · have hak_pos : 0 < a k := by
          rcases hcase with ha0_pos | ⟨hk_pos, _, _⟩
          · rcases (Nat.zero_le k).eq_or_lt with h0' | hk_pos
            · exact h0' ▸ ha0_pos
            · exact ha0_pos.trans (hsh.left 0 k hk_pos le_rfl)
          · exact (zero_le : (0 : O) ≤ a 0).trans_lt (hsh.left 0 k hk_pos le_rfl)
        exact hzl.trans_lt (by simpa using add_lt_add_right hak_pos l1)
      · have hz_gt := not_le.mp hzl
        have hfb := rf'.bound _ (h_sub z hz hz_gt)
        have hge : lOm ≤ f' (lOm + (z - l1)) :=
          hf'lOm.ge.trans (rf'.mono lOm hlOm_mem _ (h_sub z hz hz_gt)
            (by simpa using add_lt_add_right (ord_sub_pos hz_gt) lOm)).le
        have hsub_lt : f' (lOm + (z - l1)) - lOm < a k := by
          rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le hge]; exact hfb
        exact add_lt_add_right hsub_lt l1

/-- Transfer at roof `D` with `< l_ω` fixed pins: produces a `cons 0` row above `l₁`. -/
theorem E_lOm_cons_to_l1_at_D {k j : ℕ} {p q : ℕ → O} (hsh : Shape k p q)
    (_hj_pos : 0 < j) (hj_lt : j < k) (_hfix : ∀ i < j, p i = q i ∧ q i < lOm)
    (hpj : lOm ≤ p j) (hqk : q k = lOm + D) (hE : E k p q) :
    E (k - j + 1) (cons 0 (fun s => l1 + (p (j + s) - lOm)))
      (cons 0 (fun s => l1 + (q (j + s) - lOm))) := by
  set m := k - j with hm_def
  have hm_pos : 0 < m := by omega
  have hge_tail : ∀ s ≤ m, lOm ≤ p (j + s) ∧ lOm ≤ q (j + s) := fun s hs => by
    have hps : lOm ≤ p (j + s) := by
      rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
      · simpa [← h0'] using hpj
      · exact hpj.trans (hsh.left j (j + s) (by omega) (by omega)).le
    exact ⟨hps, hps.trans (hsh.le (j + s) (by omega))⟩
  let a : ℕ → O := fun s => p (j + s) - lOm
  let b : ℕ → O := fun s => q (j + s) - lOm
  have hbm : b m = D := by
    dsimp only [b]; rw [show j + m = k by omega, hqk, Ordinal.add_sub_cancel]
  have hsh_ab : Shape m a b :=
    ⟨fun s t hst ht => by
       rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hge_tail s (hst.le.trans ht)).1,
         Ordinal.add_sub_cancel_of_le (hge_tail t ht).1]; exact hsh.left (j + s) (j + t) (by omega) (by omega),
     fun s t hst ht => by
       rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hge_tail s (hst.le.trans ht)).2,
         Ordinal.add_sub_cancel_of_le (hge_tail t ht).2]; exact hsh.right (j + s) (j + t) (by omega) (by omega),
     fun s hs => by
       rw [← add_le_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hge_tail s hs).1,
         Ordinal.add_sub_cancel_of_le (hge_tail s hs).2]; exact hsh.le (j + s) (by omega)⟩
  have hsh_cons : Shape (m + 1) (cons 0 (fun s => l1 + a s)) (cons 0 (fun s => l1 + b s)) :=
    ⟨fun s t hst ht => by
       cases s with
       | zero =>
         cases t with
         | zero => omega
         | succ t' => simpa [cons] using l1_pos.trans_le le_self_add
       | succ s' =>
         cases t with
         | zero => omega
         | succ t' => simpa [cons] using add_lt_add_right (hsh_ab.left s' t' (by omega) (by omega)) l1,
     fun s t hst ht => by
       cases s with
       | zero =>
         cases t with
         | zero => omega
         | succ t' => simpa [cons] using l1_pos.trans_le le_self_add
       | succ s' =>
         cases t with
         | zero => omega
         | succ t' => simpa [cons] using add_lt_add_right (hsh_ab.right s' t' (by omega) (by omega)) l1,
     fun s hs => by
       cases s with
       | zero => simp [cons]
       | succ s' => simpa [cons] using add_le_add_right (hsh_ab.le s' (by omega)) l1⟩
  refine unfold_E.mpr ⟨hsh_cons, fun G hlow => ?_⟩
  classical
  let F_lift : Finset O :=
    insert lOm (insert (q j) ((G.filter (l1 < ·)).image (fun z => lOm + (z - l1))))
  have hlOm_mem : lOm ∈ F_lift := Finset.mem_insert_self _ _
  have hqj_mem : q j ∈ F_lift := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h_sub : ∀ z ∈ G, l1 < z → lOm + (z - l1) ∈ F_lift := fun z hz hzl =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzl⟩, rfl⟩))
  have hlow_lift : ∀ z ∈ F_lift, z < q k := fun z hz => by
    rw [hqk]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simpa using add_lt_add_right D_pos lOm
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hqk ▸ hsh.right j k hj_lt le_rfl
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hwG, hwl⟩ := Finset.mem_filter.mp hw
        have hlt : w - l1 < D := by
          rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le hwl.le]
          have := hlow w hwG
          simpa [cons, show j + m = k by omega, hqk] using this
        exact add_lt_add_right hlt lOm
  obtain ⟨f', rf'⟩ := hE.respond F_lift hlow_lift
  have hf'qj : f' (q j) = p j := rf'.pin j hj_lt.le hqj_mem
  have hf'lOm_ge : lOm ≤ f' lOm := by
    rcases (hge_tail 0 (Nat.zero_le m)).2.eq_or_lt with hlqj | hlqj_lt
    · have hlqj' : lOm = q j := by simpa using hlqj
      rw [← hlqj'] at hf'qj
      rw [hf'qj]; exact hpj
    · have hlqj' : lOm < q j := by simpa using hlqj_lt
      have hR_lqj : Reach lOm (q j) :=
        Reach.lower (reach_L_add_D closedUnderD_lOm) hlqj'.le (hqk ▸ (hsh.right j k hj_lt le_rfl).le)
      have hR_f : Reach (f' lOm) (p j) :=
        (rf'.keep 0 (fun _ => lOm) (fun _ => q j) hR_lqj (fun _ _ => ⟨hlOm_mem, hqj_mem⟩)).congr
          (fun _ _ => rfl) (fun _ _ => hf'qj)
      by_contra! hlt
      obtain ⟨w, fw, wl, W⟩ := closedUnderD_lOm.walls_cofinal (f' lOm) hlt
      exact hardWall_of_wall W (f' lOm) fw (p j) (wl.trans_le hpj) hR_f
  let h : O → O := fun z => if z ≤ l1 then z else l1 + (f' (lOm + (z - l1)) - lOm)
  have hf'_bound_D : ∀ z ∈ F_lift, f' z < lOm + D := fun z hz =>
    (rf'.bound z hz).trans_le (hqk ▸ hsh.le k le_rfl)
  have hh_mono : ∀ z ∈ G, ∀ w ∈ G, z < w → h z < h w := fun z hz w hw hzw => by
    dsimp only [h]
    by_cases hzl : z ≤ l1
    · rw [if_pos hzl]
      by_cases hwl : w ≤ l1
      · rw [if_pos hwl]; exact hzw
      · rw [if_neg hwl]
        have hw_gt := not_le.mp hwl
        have hflt : lOm < f' (lOm + (w - l1)) :=
          hf'lOm_ge.trans_lt (rf'.mono lOm hlOm_mem _ (h_sub w hw hw_gt)
            (by simpa using add_lt_add_right (ord_sub_pos hw_gt) lOm))
        exact hzl.trans_lt (by simpa using add_lt_add_right (ord_sub_pos hflt) l1)
    · have hz_gt := not_le.mp hzl
      have hw_gt := hz_gt.trans hzw
      rw [if_neg hzl, if_neg (not_le_of_gt hw_gt)]
      have hsub_lt : z - l1 < w - l1 := by
        rw [← add_lt_add_iff_left l1, Ordinal.add_sub_cancel_of_le hz_gt.le,
          Ordinal.add_sub_cancel_of_le hw_gt.le]; exact hzw
      have hflt := rf'.mono _ (h_sub z hz hz_gt) _ (h_sub w hw hw_gt) (add_lt_add_right hsub_lt lOm)
      have hge_z : lOm ≤ f' (lOm + (z - l1)) :=
        hf'lOm_ge.trans (rf'.mono lOm hlOm_mem _ (h_sub z hz hz_gt)
          (by simpa using add_lt_add_right (ord_sub_pos hz_gt) lOm)).le
      have hsub2 : f' (lOm + (z - l1)) - lOm < f' (lOm + (w - l1)) - lOm := by
        rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le hge_z,
          Ordinal.add_sub_cancel_of_le (hge_z.trans hflt.le)]; exact hflt
      exact add_lt_add_right hsub2 l1
  refine ⟨h, hh_mono, fun _ _ hzlt => absurd hzlt (not_lt_of_ge zero_le), ?_, ?_,
    keep_lOm_to_l1 (fun z hz => by have := hlow z hz; simpa [cons, show j + m = k by omega, hqk] using this)
      hlOm_mem h_sub hf'lOm_ge rf'.mono hf'_bound_D rf'.keep⟩
  · intro i hi hmem
    cases i with
    | zero => simp [cons, h, l1_pos.le]
    | succ s =>
      have hsm : s ≤ m := by omega
      dsimp only [cons, h] at hmem ⊢
      rcases (zero_le : (0 : O) ≤ b s).eq_or_lt with hbs | hbs_pos
      · have has : a s = 0 := le_antisymm ((hsh_ab.le s hsm).trans hbs.symm.le) zero_le
        dsimp only [a, b] at hbs has
        simp [← hbs, has]
      · have hgt : l1 < l1 + b s := by simpa using add_lt_add_right hbs_pos l1
        rw [if_neg (not_le_of_gt hgt), Ordinal.add_sub_cancel]
        have hq_eq : lOm + b s = q (j + s) := Ordinal.add_sub_cancel_of_le (hge_tail s hsm).2
        have hp_eq : lOm + a s = p (j + s) := Ordinal.add_sub_cancel_of_le (hge_tail s hsm).1
        have hmem_lift : q (j + s) ∈ F_lift := by
          rw [← hq_eq]; simpa [Ordinal.add_sub_cancel] using h_sub _ hmem hgt
        have hpin := rf'.pin (j + s) (by omega) hmem_lift
        rw [hq_eq, hpin, ← hp_eq, Ordinal.add_sub_cancel]
  · intro z hz
    dsimp only [cons, h]
    split_ifs with hzl
    · have ham_pos : 0 < a m := (zero_le : (0 : O) ≤ a 0).trans_lt (hsh_ab.left 0 m hm_pos le_rfl)
      exact hzl.trans_lt (by simpa using add_lt_add_right ham_pos l1)
    · have hz_gt := not_le.mp hzl
      have hfb := rf'.bound _ (h_sub z hz hz_gt)
      have hge : lOm ≤ f' (lOm + (z - l1)) :=
        hf'lOm_ge.trans (rf'.mono lOm hlOm_mem _ (h_sub z hz hz_gt)
          (by simpa using add_lt_add_right (ord_sub_pos hz_gt) lOm)).le
      have hpk_eq : lOm + a m = p k := by
        dsimp only [a]; rw [show j + m = k by omega]
        exact Ordinal.add_sub_cancel_of_le (by simpa [show j + m = k by omega] using (hge_tail m le_rfl).1)
      have hsub_lt : f' (lOm + (z - l1)) - lOm < a m := by
        rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le hge, hpk_eq]; exact hfb
      exact add_lt_add_right hsub_lt l1

/-- **Main Theorem (Breakdown at `l_ω = ε₀ · ω³`):**
`Reach l_ω (l_ω + D + 1)` holds unconditionally in ZFC! -/
theorem reach_lOm_add_D_succ : Reach lOm (lOm + D + 1) := by
  classical
  have hsh : Shape 0 (fun _ => lOm) (fun _ => lOm + D + 1) :=
    ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega,
     fun _ _ => le_self_add.trans (lt_add_one _).le⟩
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  have hN_exists : ∃ N : ℕ, ∀ z ∈ F.filter (· < lOm), z < D1 * (N : O) := by
    by_cases hne : (F.filter (· < lOm)).Nonempty
    · obtain ⟨N, hN⟩ := lt_lOm_iff.mp (Finset.mem_filter.mp ((F.filter (· < lOm)).max'_mem hne)).2
      exact ⟨N, fun z hz => ((F.filter (· < lOm)).le_max' z hz).trans_lt hN⟩
    · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hne⟩
  obtain ⟨N, hN⟩ := hN_exists
  set WN : O := D1 * (N : O) + W1
  have hWN : Wall WN := wall_D1_mul_add_W1 N
  set base : O := WN + 1
  have hshWN := wall_shift hWN
  have hbase_eq : base = D1 * ((N + 1 : ℕ) : O) := by
    dsimp only [base, WN]; rw [D1_mul_succ, add_assoc]; rfl
  have hDN_lt_base : D1 * (N : O) < base := by
    rw [hbase_eq]; exact (Ordinal.isNormal_mul_right D1_pos).strictMono (by exact_mod_cast Nat.lt_succ_self N)
  let f : O → O := fun z => if z < lOm then z else base + (l1 + (z - lOm))
  have hf_mono : ∀ z ∈ F, ∀ w ∈ F, z < w → f z < f w := fun z hz w hw hzw => by
    dsimp only [f]
    split_ifs with hzl hwl hwl
    · exact hzw
    · exact (hN z (Finset.mem_filter.mpr ⟨hz, hzl⟩)).trans (hDN_lt_base.trans_le le_self_add)
    · exact absurd (hzw.trans hwl) hzl
    · have hz_ge := not_lt.mp hzl
      have hw_ge := not_lt.mp hwl
      have hsub : z - lOm < w - lOm := by
        rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le hz_ge,
          Ordinal.add_sub_cancel_of_le hw_ge]; exact hzw
      exact add_lt_add_right (add_lt_add_right hsub l1) base
  have hbelow_lOm : ∀ {k : ℕ} {p q : ℕ → O}, E k p q → lOm < q k →
      lOm ≤ p k ∧ ∀ i ≤ k, p i < lOm → p i = q i := by
    intro k p q hEpq hqk_gt
    refine ⟨?_, fun i hi hpi => ?_⟩
    · by_contra! hlt
      obtain ⟨w, pw, wl, W⟩ := closedUnderD_lOm.walls_cofinal (p k) hlt
      exact (W.split hEpq (wl.trans hqk_gt)).1.not_ge pw
    · obtain ⟨w, pw, wl, W⟩ := closedUnderD_lOm.walls_cofinal (p i) hpi
      exact (W.split hEpq (wl.trans hqk_gt)).2 i hi pw
  refine ⟨f, hf_mono, fun z _ hzl => if_pos hzl,
    fun i hi hmem => by obtain rfl := Nat.le_zero.mp hi; exact absurd (hlow _ hmem) (lt_irrefl _),
    ?_, ?_⟩
  · intro z hz
    dsimp only [f]
    split_ifs with hzl
    · exact hzl
    · have hz_ge := not_lt.mp hzl
      have hz_le : z ≤ lOm + D := Order.le_of_lt_add_one (hlow z hz)
      have hsub_le : z - lOm ≤ D := by
        rw [← add_le_add_iff_left lOm, Ordinal.add_sub_cancel_of_le hz_ge]; exact hz_le
      calc base + (l1 + (z - lOm))
          ≤ base + W1 := add_le_add_right (add_le_add_right hsub_le l1) base
        _ < base + D1 := add_lt_add_right (lt_add_one W1) base
        _ = D1 * ((N + 2 : ℕ) : O) := by rw [hbase_eq, ← D1_mul_succ]
        _ < lOm := D1_mul_nat_lt_lOm (N + 2)
  · intro k p q hEpq inF
    have hsh_f : Shape k (f ∘ p) (f ∘ q) := shape_map hf_mono hEpq.shape inF
    have hqk_le_D : q k ≤ lOm + D := Order.le_of_lt_add_one (hlow (q k) (inF k le_rfl).2)
    rcases lt_trichotomy (q k) lOm with hqk_lt | hqk_eq | hqk_gt
    · have hlt_all : ∀ i ≤ k, p i < lOm ∧ q i < lOm := fun i hi => by
        have hqi : q i < lOm := by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hqk_lt
          · exact (hEpq.shape.right i k hlt le_rfl).trans hqk_lt
        exact ⟨(hEpq.shape.le i hi).trans_lt hqi, hqi⟩
      exact hEpq.congr (fun i hi => (if_pos (hlt_all i hi).1).symm)
        (fun i hi => (if_pos (hlt_all i hi).2).symm)
    · have heq := row_eq_at_limit_of_walls closedUnderD_lOm.walls_cofinal hEpq hqk_eq
      exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => congrArg f (heq i hi))
    · have ⟨hpk_ge, hfix_lt⟩ := hbelow_lOm hEpq hqk_gt
      have hqk_sub_pos : 0 < q k - lOm := ord_sub_pos hqk_gt
      have hqk_sub_le_D : q k - lOm ≤ D := by
        rw [← add_le_add_iff_left lOm, Ordinal.add_sub_cancel_of_le hqk_gt.le]; exact hqk_le_D
      have hex : ∃ j', j' ≤ k ∧ lOm ≤ p j' := ⟨k, le_rfl, hpk_ge⟩
      set j' := Nat.find hex
      have hj'_spec : j' ≤ k ∧ lOm ≤ p j' := Nat.find_spec hex
      have hj'_min : ∀ i < j', p i = q i ∧ q i < lOm := fun i hi => by
        have hpi_lt : p i < lOm := by
          by_contra! hge
          exact Nat.find_min hex hi ⟨hi.le.trans hj'_spec.1, hge⟩
        have heq := hfix_lt i (hi.le.trans hj'_spec.1) hpi_lt
        exact ⟨heq, heq ▸ hpi_lt⟩
      rcases (Nat.zero_le j').eq_or_lt with hj'0 | hj'_pos
      · -- `j' = 0`: `lOm ≤ p 0`
        have hp0_ge : lOm ≤ p 0 := hj'0 ▸ hj'_spec.2
        have hge_all : ∀ s ≤ k, lOm ≤ p s ∧ lOm ≤ q s := fun s hs => by
          have hps : lOm ≤ p s := by
            rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
            · exact h0' ▸ hp0_ge
            · exact hp0_ge.trans (hEpq.shape.left 0 s hpos hs).le
          exact ⟨hps, hps.trans (hEpq.shape.le s hs)⟩
        let a' : ℕ → O := fun s => p s - lOm
        let b' : ℕ → O := fun s => q s - lOm
        have hsh' : Shape k a' b' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).1,
               Ordinal.add_sub_cancel_of_le (hge_all t ht).1]; exact hEpq.shape.left s t hst ht,
           fun s t hst ht => by
             rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).2,
               Ordinal.add_sub_cancel_of_le (hge_all t ht).2]; exact hEpq.shape.right s t hst ht,
           fun s hs => by
             rw [← add_le_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hge_all s hs).1,
               Ordinal.add_sub_cancel_of_le (hge_all s hs).2]; exact hEpq.shape.le s hs⟩
        have hE_lOm : E k (fun s => lOm + a' s) (fun s => lOm + b' s) :=
          hEpq.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).1).symm)
            (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).2).symm)
        have hE_l1 : E k (fun s => l1 + a' s) (fun s => l1 + b' s) := by
          rcases hqk_sub_le_D.lt_or_eq with hlt_D | heq_D
          · have hle2 : b' k ≤ eps0 * ω + 2 := Order.le_of_lt_add_one (D_eq ▸ hlt_D)
            exact (E_L_iff_eps0 closedUnderD_l1 hsh' hqk_sub_pos hle2).mpr
              ((E_L_iff_eps0 closedUnderD_lOm hsh' hqk_sub_pos hle2).mp hE_lOm)
          · exact E_lOm_to_l1_at_D hsh' heq_D hE_lOm
        have hE_sh := (hshWN k (fun s => l1 + a' s) (fun s => l1 + b' s)).mpr hE_l1
        exact hE_sh.congr
          (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_all s hs).1, a'])
          (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_all s hs).2, b'])
      · rcases hj'_spec.1.eq_or_lt with hj'_eq | hj'_lt
        · -- `0 < j' = k`: `q (k - 1) < lOm ≤ p k`.
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have hR_base : Reach (base + l1) (base + (l1 + (q (k' + 1) - lOm))) := by
            have hR := Reach.lower (reach_L_add_D closedUnderD_l1) le_self_add (add_le_add_right hqk_sub_le_D l1)
            exact (hshWN 0 (fun _ => l1) (fun _ => l1 + (q (k' + 1) - lOm))).mpr hR
          have hqk'_lt : q k' < lOm := (hj'_min k' (by omega)).2
          exact E_of_reach_between (r := base + l1) hsh_f
            (fun i hi => by simp [Function.comp, (hj'_min i (by omega)).1])
            (by
              simp only [Function.comp, f, if_pos hqk'_lt]
              exact (hN (q k') (Finset.mem_filter.mpr ⟨(inF k' (Nat.le_succ k')).2, hqk'_lt⟩)).trans
                (hDN_lt_base.trans_le le_self_add))
            (by simp only [Function.comp, f, if_neg (not_lt_of_ge hpk_ge)]; exact add_le_add_right le_self_add base)
            (by simp only [Function.comp, f, if_neg (not_lt_of_ge hqk_gt.le)]; exact hR_base)
        · -- `0 < j' < k`
          have hge_tail : ∀ s ≤ k - j', lOm ≤ p (j' + s) ∧ lOm ≤ q (j' + s) := fun s hs => by
            have hps : lOm ≤ p (j' + s) := by
              rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
              · simpa [← h0'] using hj'_spec.2
              · exact hj'_spec.2.trans (hEpq.shape.left j' (j' + s) (by omega) (by omega)).le
            exact ⟨hps, hps.trans (hEpq.shape.le (j' + s) (by omega))⟩
          rcases hqk_sub_le_D.lt_or_eq with hlt_D | heq_D
          · have hle2 : q k - lOm ≤ eps0 * ω + 2 := Order.le_of_lt_add_one (D_eq ▸ hlt_D)
            have hqk_le_top : q k ≤ lOm + (eps0 * ω + 2) := by
              rw [← Ordinal.add_sub_cancel_of_le hqk_gt.le]; exact add_le_add_right hle2 lOm
            have hE_eps := E_L_drop_pin closedUnderD_lOm hEpq.shape hj'_pos hj'_lt hj'_min hj'_spec.2
              hqk_gt hqk_le_top hEpq
            let a' : ℕ → O := fun s => p (j' + s) - lOm
            let b' : ℕ → O := fun s => q (j' + s) - lOm
            have hsh' : Shape (k - j') a' b' :=
              ⟨fun s t hst ht => by
                 rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hge_tail s (hst.le.trans ht)).1,
                   Ordinal.add_sub_cancel_of_le (hge_tail t ht).1]; exact hEpq.shape.left (j' + s) (j' + t) (by omega) (by omega),
               fun s t hst ht => by
                 rw [← add_lt_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hge_tail s (hst.le.trans ht)).2,
                   Ordinal.add_sub_cancel_of_le (hge_tail t ht).2]; exact hEpq.shape.right (j' + s) (j' + t) (by omega) (by omega),
               fun s hs => by
                 rw [← add_le_add_iff_left lOm, Ordinal.add_sub_cancel_of_le (hge_tail s hs).1,
                   Ordinal.add_sub_cancel_of_le (hge_tail s hs).2]; exact hEpq.shape.le (j' + s) (by omega)⟩
            have hb'_eq : b' (k - j') = q k - lOm := by dsimp only [b']; rw [show j' + (k - j') = k by omega]
            have hE_l1 := (E_L_iff_eps0 closedUnderD_l1 hsh' (hb'_eq ▸ hqk_sub_pos) (hb'_eq ▸ hle2)).mpr hE_eps
            have hE_sh := (hshWN (k - j') (fun s => l1 + a' s) (fun s => l1 + b' s)).mpr hE_l1
            refine E_params_prefix j' k (f ∘ p) (f ∘ q) hsh_f hj'_lt.le
              (fun i hi => by simp [Function.comp, (hj'_min i hi).1]) ?_
            exact hE_sh.congr
              (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_tail s hs).1, a'])
              (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_tail s hs).2, b'])
          · have hqk_eq_D : q k = lOm + D := by
              rw [← Ordinal.add_sub_cancel_of_le hqk_gt.le, heq_D]
            have hE_cons := E_lOm_cons_to_l1_at_D hEpq.shape hj'_pos hj'_lt hj'_min hj'_spec.2
              hqk_eq_D hEpq
            have hE_sh := (hshWN (k - j' + 1)
              (cons 0 (fun s => l1 + (p (j' + s) - lOm)))
              (cons 0 (fun s => l1 + (q (j' + s) - lOm)))).mpr hE_cons
            refine E_replace_fixed_prefix_with_lower (j := j') (p := base) hsh_f hj'_pos hj'_lt.le
              (fun i hi => ?_) ?_
            · obtain ⟨heq, hlt⟩ := hj'_min i hi
              exact ⟨by simp [Function.comp, heq],
                by
                  simp only [Function.comp, f, if_pos hlt]
                  exact ((hN (q i) (Finset.mem_filter.mpr ⟨(inF i (hi.le.trans hj'_lt.le)).2, hlt⟩)).trans hDN_lt_base).le⟩
            · exact hE_sh.congr
                (fun s hs => by
                  cases s with
                  | zero => simp [cons, base]
                  | succ s' => simp [cons, Function.comp, f, base, not_lt_of_ge (hge_tail s' (by omega)).1])
                (fun s hs => by
                  cases s with
                  | zero => simp [cons, base]
                  | succ s' => simp [cons, Function.comp, f, base, not_lt_of_ge (hge_tail s' (by omega)).2])

/-- **`l_ω + D` is NOT guarded** (the `+ D` wall-step law breaks at `l_ω = ε₀ · ω³`). -/
theorem not_guard_lOm_add_D : ¬ Guard (lOm + D) (lOm + D) := by
  rintro ⟨V, hmem, hV, gd⟩
  obtain ⟨f, rf⟩ := reach_lOm_add_D_succ.respond V (fun z hz => Order.lt_add_one_iff.mpr (hV z hz))
  have h1 : lOm + D ≤ f (lOm + D) := gd f (posMap_of_response rf)
  have h2 : f (lOm + D) < lOm := rf.bound (lOm + D) hmem
  exact (h1.trans_lt h2).not_ge le_self_add

/-- **`l_ω + D` is NOT a hard wall for `Reach`.** -/
theorem not_hardWallE_lOm_add_D : ¬ HardWallE (lOm + D) :=
  fun h => h lOm le_self_add (lOm + D + 1) (lt_add_one _) reach_lOm_add_D_succ

/-- **`l_ω + D` is NOT a `Wall`.** -/
theorem not_wall_lOm_add_D : ¬ Wall (lOm + D) :=
  fun W => not_guard_lOm_add_D W.top

/-- No point in `[l_ω, l_ω + D]` (including `l_ω + D` itself) is guarded. -/
theorem not_guard_lOm_le_add_D {t : O} (h1 : lOm ≤ t) (h2 : t ≤ lOm + D) : ¬ Guard t t := by
  rintro ⟨V, tV, hV, gd⟩
  obtain ⟨f, rf⟩ := reach_lOm_add_D_succ.respond V (fun z hz =>
    Order.lt_add_one_iff.mpr ((hV z hz).trans h2))
  exact ((gd f (posMap_of_response rf)).trans_lt (rf.bound t tV)).not_ge h1

theorem not_hardWallE_lOm_le_add_D {t : O} (h1 : lOm ≤ t) (h2 : t ≤ lOm + D) : ¬ HardWallE t :=
  fun h => h lOm h1 (lOm + D + 1) (Order.lt_add_one_iff.mpr h2) reach_lOm_add_D_succ

theorem not_wall_lOm_le_add_D {t : O} (h1 : lOm ≤ t) (h2 : t ≤ lOm + D) : ¬ Wall t :=
  fun W => not_guard_lOm_le_add_D h1 h2 W.top

end SecondOrderLimit

/-! ### Axiom Verification -/

#print axioms E_replace_fixed_prefix_with_lower
#print axioms E_L_iff_eps0
#print axioms E_L_drop_pin
#print axioms reach_L_add_D
#print axioms no_move_across_L
#print axioms wall_W1
#print axioms wall_D1_mul_add
#print axioms wall_l1_mul_succ_add_D
#print axioms wall_l1_mul_succ_add_D_add
#print axioms closedUnderD_lOm
#print axioms reach_lOm_add_D_succ
#print axioms not_guard_lOm_add_D
#print axioms not_hardWallE_lOm_add_D
#print axioms not_wall_lOm_add_D
#print axioms not_guard_lOm_le_add_D

end LogicUnity.CrossRepo.GeminiClosureELimitWalls
