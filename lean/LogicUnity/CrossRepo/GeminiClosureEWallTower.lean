import LogicUnity.CrossRepo.RoadClosureEWalls
import LogicUnity.CrossRepo.JointPinsEps0ShiftPinning
import LogicUnity.CrossRepo.JointPinsLowerCutAlgebra

/-!
# CLOSURE on E: Exact First Wall Above `l_ω = ε₀ · ω³`, the Wall-Step Tower `W_k = ε₀ · ω^(k+1) + ε₀ · ω + 2 + k`, and `ε₀ · ω^ω`

Advances Row 5 (`CLOSURE on E`, `S_E = C_E`) of `BLOCKED-OPUS56.md` unconditionally in ZFC
immediately beyond `GeminiClosureELimitWalls.lean`:

1. **Exact First Wall Above `l_ω = ε₀ · ω³` (Refuting the `l_ω + W₁` Conjecture):**
   At `l_ω = L 2 = ε₀ · ω³`, `W 2 = l_ω + D + 1 = ε₀ · ω³ + ε₀ · ω + 4` is a `Wall`
   unconditionally in ZFC, and no ordinal in `[l_ω, W 2)` is guarded (`¬ Guard t t`).
   Thus `W 2 = ε₀ · ω³ + ε₀ · ω + 4` is the exact first wall above `l_ω = ε₀ · ω³`
   (much smaller than the conjectured `l_ω + W₁ = ε₀ · ω³ + ε₀ · ω² + ε₀ · ω + 3`).

2. **Complete Finite-Exponent Wall-Step Tower Through `ε₀ · ω^ω` (`k : ℕ`):**
   Defining `delta k := ε₀ · ω + 2 + k`, `WT 0 := ε₀ · ω + 2`, `DT k := WT k + 1`,
   `LT (k + 1) := DT k * ω`, `WT (k + 1) := LT (k + 1) + delta (k + 1)`:
   - `LT (k + 1) = ε₀ · ω^(k + 2)` (`LT_succ_eq`) and `WT (k + 1) = ε₀ · ω^(k + 2) + ε₀ · ω + 2 + (k + 1)`.
   - `ClosedUnderD (LT (k + 1))` (`closedUnderD_LT`).
   - `Reach (LT (k + 1)) (WT (k + 1))` (`reach_LT_WT`).
   - `Wall (WT k)` (`wall_WT`) and full periodicity `Wall (DT k * n + r) ↔ Wall r` (`wall_DT_mul_add`).
   - Exact first-wall property: `∀ t ∈ [LT (k + 1), WT (k + 1)), ¬ Guard t t ∧ ¬ HardWallE t ∧ ¬ Wall t`.
   - `ShiftChain` lower bound: `ShiftChain k a → WT k ≤ a (k + 3)`.

3. **Limit of the Tower at `L_ω = ε₀ · ω^ω`:**
   - `ClosedUnderD LOmTower` (`closedUnderD_LOmTower`).
   - `∀ k : ℕ, Reach LOmTower (LOmTower + delta k)` (`reach_LOmTower_add_delta`).
   - `Reach LOmTower (LOmTower + ε₀ · ω + ω)` (`reach_LOmTower_add_omega`).
   - No ordinal in `[L_ω, L_ω + ε₀ · ω + ω)` is guarded, a hard wall, or a wall.
-/

namespace LogicUnity.CrossRepo.GeminiClosureEWallTower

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


/-!
## Section 2: Tower definitions, parameterized `E`-rigidity above `L`, and general `Wall` theorem
-/

section GeneralWallTheory

/-- Simultaneous guard for `W` and its base limit `L` on a single finite set `V ⊆ [0, W]`. -/
def GuardBoth (L W : O) : Prop :=
  ∃ V : Finset O, L ∈ V ∧ W ∈ V ∧ (∀ z ∈ V, z ≤ W) ∧
    ∀ g : O → O, PosMap V g → W ≤ g W ∧ L ≤ g L

lemma GuardBoth.guard {L W : O} (h : GuardBoth L W) : Guard W W := by
  obtain ⟨V, _, hWV, hV_le, hgd⟩ := h
  exact ⟨V, hWV, hV_le, fun g hg => (hgd g hg).1⟩

/-- The offset `δ_k = ε₀ · ω + 2 + k` above each limit `LT (k - 1)`.
`δ_0 = ε₀ · ω + 2 = W₀`, `δ_1 = ε₀ · ω + 3 = D`, `δ_2 = D + 1 = ε₀ · ω + 4`. -/
noncomputable def delta (k : ℕ) : O := eps0 * ω + 2 + (k : O)

lemma delta_zero : delta 0 = eps0 * ω + 2 := by simp [delta]
lemma delta_one : delta 1 = D := by simp [delta, D_eq]
lemma delta_succ (k : ℕ) : delta (k + 1) = delta k + 1 := by
  simp [delta, add_assoc]
lemma delta_pos (k : ℕ) : 0 < delta k := by
  unfold delta
  exact (eps0_mul_omega_pos.trans (by rw [add_two_eq]; exact (lt_add_one _).trans (lt_add_one _))).trans_le
    le_self_add
lemma delta_strictMono : StrictMono delta := by
  intro a b hab
  unfold delta
  exact add_lt_add_right (Nat.cast_lt.mpr hab) _
lemma delta_mono : Monotone delta := delta_strictMono.monotone
lemma eps0_mul_omega_add_two_le_delta (k : ℕ) : eps0 * ω + 2 ≤ delta k := le_self_add
lemma D_le_delta {k : ℕ} (hk : 1 ≤ k) : D ≤ delta k := delta_one ▸ delta_mono hk

lemma lt_add_delta_decomp {L z : O} {k : ℕ} (hlo : L + (eps0 * ω + 2) ≤ z) (hhi : z ≤ L + delta k) :
    ∃ j : ℕ, j ≤ k ∧ z = L + delta j := by
  induction k generalizing z with
  | zero =>
    rw [delta_zero] at hhi
    exact ⟨0, le_rfl, (le_antisymm hhi hlo).trans (by rw [delta_zero])⟩
  | succ k ih =>
    rw [delta_succ, ← add_assoc] at hhi
    rcases hhi.eq_or_lt with rfl | hlt
    · exact ⟨k + 1, le_rfl, by rw [delta_succ, ← add_assoc]⟩
    · obtain ⟨j, hjk, rfl⟩ := ih hlo (Order.le_of_lt_add_one hlt)
      exact ⟨j, by omega, rfl⟩

/-- The finite-exponent wall tower:
- `WT 0 = ε₀ · ω + 2`
- `WT (k + 1) = (WT k + 1) · ω + δ_{k+1}`
We prove below that `LT k = (WT k + 1) · ω = ε₀ · ω^(k+2)` and `WT (k + 1) = ε₀ · ω^(k+2) + ε₀ · ω + 2 + (k + 1)`. -/
noncomputable def WT : ℕ → O
  | 0 => eps0 * ω + 2
  | k + 1 => (WT k + 1) * ω + delta (k + 1)

/-- The period `DT k = WT k + 1` of the `k`-th wall level. -/
noncomputable def DT (k : ℕ) : O := WT k + 1

/-- The `(k + 1)`-st limit `LT k = DT k · ω = ε₀ · ω^(k+2)`. -/
noncomputable def LT (k : ℕ) : O := DT k * ω

/-- The limit of the finite-exponent tower: `L_ω = ε₀ · ω^ω`. -/
noncomputable def LOmTower : O := eps0 * (ω ^ ω)

lemma WT_zero : WT 0 = eps0 * ω + 2 := rfl
lemma DT_zero : DT 0 = D := by simp [DT, WT_zero, D_eq]
lemma WT_succ (k : ℕ) : WT (k + 1) = LT k + delta (k + 1) := rfl

private lemma ord_mul_two (x : O) : x * 2 = x + x := by
  rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]

lemma eps0_mul_omega_sq_eq : eps0 * (ω ^ (2 : O)) = eps0 * ω * ω := by
  have h2 : (ω ^ (2 : O)) = ω * ω := by
    rw [show (2 : O) = 1 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
  rw [h2, mul_assoc]

lemma delta_add_one_lt_eps0_mul_omega_sq (k : ℕ) : delta k + 1 < eps0 * (ω ^ (2 : O)) := by
  rw [eps0_mul_omega_sq_eq]
  have h1 : delta k + 1 = eps0 * ω + ((k + 3 : ℕ) : O) := by
    unfold delta; rw [add_assoc, add_assoc]
    congr 1
    have h2 : (2 : O) + ((k : O) + 1) = ((k + 3 : ℕ) : O) := by
      rw [← add_assoc]; norm_cast; omega
    exact h2
  rw [h1]
  have hlt_eps : ((k + 3 : ℕ) : O) < eps0 * ω := by
    have h1' : ((k + 3 : ℕ) : O) < ω := Ordinal.natCast_lt_omega0 (k + 3)
    have h1_eps : (1 : O) ≤ eps0 := by simpa using Order.add_one_le_of_lt eps0_pos
    exact h1'.trans_le (by simpa using mul_le_mul_left h1_eps ω)
  have hsum : eps0 * ω + ((k + 3 : ℕ) : O) < eps0 * ω * 2 := by
    rw [ord_mul_two]; exact add_lt_add_right hlt_eps _
  have h2lt : (2 : O) < ω := by exact_mod_cast Ordinal.natCast_lt_omega0 2
  exact hsum.trans ((Ordinal.isNormal_mul_right eps0_mul_omega_pos).strictMono h2lt)

lemma LT_eq (k : ℕ) : LT k = eps0 * (ω ^ ((k + 2 : ℕ) : O)) := by
  induction k with
  | zero =>
    unfold LT
    rw [DT_zero, show (0 + 2 : ℕ) = 2 by rfl, Nat.cast_ofNat, eps0_mul_omega_sq_eq]
    apply le_antisymm
    · have hD_lt : D ≤ eps0 * ω * 2 := by
        rw [ord_mul_two, D_eq, add_assoc]
        have h3 : (2 : O) + 1 ≤ eps0 * ω := by
          have : ((3 : ℕ) : O) ≤ ω := (Ordinal.natCast_lt_omega0 3).le
          have h3' : (2 : O) + 1 = ((3 : ℕ) : O) := by norm_num
          have h1_eps : (1 : O) ≤ eps0 := by simpa using Order.add_one_le_of_lt eps0_pos
          rw [h3']
          exact this.trans (by simpa using mul_le_mul_left h1_eps ω)
        exact add_le_add_right h3 _
      calc D * ω ≤ (eps0 * ω * 2) * ω := mul_le_mul_left hD_lt ω
        _ = eps0 * ω * (2 * ω) := by rw [mul_assoc]
        _ = eps0 * ω * ω := by rw [two_mul_omega0]
    · exact mul_le_mul_left (by rw [D_eq]; exact le_self_add.trans (lt_add_one _).le) ω
  | succ k ih =>
    unfold LT DT
    rw [WT_succ, add_assoc]
    have hge : LT k ≤ LT k + (delta (k + 1) + 1) := le_self_add
    have hlt_LT : delta (k + 1) + 1 < LT k := by
      rw [ih]
      have hpow : (ω ^ (2 : O)) ≤ ω ^ ((k + 2 : ℕ) : O) :=
        Ordinal.opow_le_opow_right Ordinal.omega0_pos (by norm_cast; omega)
      exact (delta_add_one_lt_eps0_mul_omega_sq (k + 1)).trans_le (mul_le_mul_right hpow eps0)
    have hle2 : LT k + (delta (k + 1) + 1) ≤ LT k * 2 := by
      rw [ord_mul_two]; exact add_le_add_right hlt_LT.le _
    have heq : (LT k + (delta (k + 1) + 1)) * ω = LT k * ω := by
      apply le_antisymm
      · calc (LT k + (delta (k + 1) + 1)) * ω ≤ (LT k * 2) * ω := mul_le_mul_left hle2 ω
          _ = LT k * (2 * ω) := by rw [mul_assoc]
          _ = LT k * ω := by rw [two_mul_omega0]
      · exact mul_le_mul_left hge ω
    have hexp : ((k + 1 + 2 : ℕ) : O) = ((k + 2 : ℕ) : O) + 1 := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.cast_succ]
    rw [heq, ih, mul_assoc, hexp, Ordinal.opow_add, Ordinal.opow_one]

lemma LT_strictMono : StrictMono LT := by
  intro a b hab
  rw [LT_eq a, LT_eq b]
  exact (Ordinal.isNormal_mul_right eps0_pos).strictMono
    ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Nat.cast_lt.mpr (by omega)))

lemma LT_lt_LOmTower (k : ℕ) : LT k < LOmTower := by
  rw [LT_eq k, LOmTower]
  exact (Ordinal.isNormal_mul_right eps0_pos).strictMono
    ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 (k + 2)))

lemma LOmTower_eq_iSup_LT : LOmTower = ⨆ k : ℕ, LT k := by
  apply le_antisymm
  · rw [LOmTower]
    have h1 : (ω : O) ^ ω = ⨆ n : ℕ, (ω : O) ^ (n : O) := by
      calc (ω : O) ^ ω = (ω : O) ^ (⨆ n : ℕ, (n : O)) := by rw [Ordinal.iSup_natCast]
        _ = ⨆ n : ℕ, (ω : O) ^ (n : O) :=
            (Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_iSup Ordinal.bddAbove_of_small
    rw [h1, Ordinal.mul_iSup]
    refine Ordinal.iSup_le fun n => ?_
    have hle : eps0 * (ω ^ (n : O)) ≤ LT n := by
      rw [LT_eq n]
      exact mul_le_mul_right
        (Ordinal.opow_le_opow_right Ordinal.omega0_pos (by norm_cast; omega)) eps0
    exact hle.trans (Ordinal.le_iSup LT n)
  · exact Ordinal.iSup_le fun k => (LT_lt_LOmTower k).le

/-- **General no-crossing lemma at any `ClosedUnderD L` and any reachable roof `R`:**
If `Reach L R`, then no row `E k u v` with roof `> L` can move an interior entry `u i ≤ L` to `v i ≤ R`. -/
theorem no_move_across_L_of_reach {L R : O} (hL : ClosedUnderD L) (hLR : Reach L R)
    {k : ℕ} {u v : ℕ → O} (hE : E k u v) (hvk : L < v k)
    {i : ℕ} (hi : i < k) (hui : u i ≤ L) (hvi_le : v i ≤ R) : u i = v i := by
  rcases hui.lt_or_eq with hui_lt | hui_eq
  · obtain ⟨w, uw, wL, W⟩ := hL.walls_cofinal (u i) hui_lt
    exact (W.split hE (wL.trans hvk)).2 i hi.le uw
  · by_contra hne
    have hvi_gt : L < v i := hui_eq ▸ (hE.shape.le i hi.le).lt_of_ne hne
    have hR : Reach L (v i) := Reach.lower hLR hvi_gt.le hvi_le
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

/-- Any proper shift-row `E 1 [u0, u1] [u1, v1]` with `L ≤ u0` at a `ClosedUnderD L` satisfies
`L + (ε₀ · ω + 2) ≤ v1`. -/
theorem shiftRow_ge_above_L {L : O} (hL : ClosedUnderD L) {u v : ℕ → O} (hE : E 1 u v)
    (hLu0 : L ≤ u 0) (hshift : u 1 = v 0) : L + (eps0 * ω + 2) ≤ v 1 := by
  by_contra! hlt
  have hLu1 : L < u 1 := hLu0.trans_lt (hE.shape.left 0 1 (by omega) le_rfl)
  have hLv1 : L < v 1 := hLu1.trans (hshift ▸ hE.shape.right 0 1 (by omega) le_rfl)
  have hsub_pos : 0 < v 1 - L := ord_sub_pos hLv1
  have hsub_lt : v 1 - L < eps0 * ω + 2 := by
    rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hLv1.le]; exact hlt
  have hsh : Shape 1 (fun s => u s - L) (fun s => v s - L) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hLu0,
        Ordinal.add_sub_cancel_of_le hLu1.le]
      exact hE.shape.left 0 1 (by omega) le_rfl
    · intro i j hij hj
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le (hshift ▸ hLu1.le),
        Ordinal.add_sub_cancel_of_le hLv1.le]
      exact hE.shape.right 0 1 (by omega) le_rfl
    · intro i hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rw [← add_le_add_iff_left L, Ordinal.add_sub_cancel_of_le hLu0,
          Ordinal.add_sub_cancel_of_le (hshift ▸ hLu1.le)]
        exact hE.shape.le 0 (by omega)
      · rw [← add_le_add_iff_left L, Ordinal.add_sub_cancel_of_le hLu1.le,
          Ordinal.add_sub_cancel_of_le hLv1.le]
        exact hE.shape.le 1 le_rfl
  have hE_L : E 1 (fun s => L + (u s - L)) (fun s => L + (v s - L)) :=
    hE.congr
      (fun s hs => by
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
        · exact (Ordinal.add_sub_cancel_of_le hLu0).symm
        · exact (Ordinal.add_sub_cancel_of_le hLu1.le).symm)
      (fun s hs => by
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
        · exact (Ordinal.add_sub_cancel_of_le (hshift ▸ hLu1.le)).symm
        · exact (Ordinal.add_sub_cancel_of_le hLv1.le).symm)
  have hE_eps := (E_L_iff_eps0 hL hsh hsub_pos hsub_lt.le).mp hE_L
  have hprop : eps0 + (u 0 - L) < eps0 + (v 0 - L) := by
    rw [← hshift]
    exact add_lt_add_right (hsh.left 0 1 (by omega) le_rfl) eps0
  have hge := (eps0_mul_omega_lt_y_of_proper_move hE_eps (by omega : 0 < 1) hprop).2
  have hlt2 : eps0 + (v 1 - L) < eps0 * ω + 2 := by
    calc eps0 + (v 1 - L) < eps0 + (eps0 * ω + 2) := add_lt_add_right hsub_lt eps0
      _ = eps0 * ω + 2 := by rw [← add_assoc, eps0_add_eps0_mul_omega]
  exact hlt2.not_ge hge

private lemma pureR1_zero_right_eq {v : O} (h : R1Calculator.PureR1.R1 0 v) : v = 0 := by
  have h1 := (R1Calculator.PureR1.endpoint_semantic ⟨0, ONote.NF.zero⟩ v).mp
    (by simpa [NONote.repr] using h)
  have hep0 : (R1Calculator.endpointNF ⟨0, ONote.NF.zero⟩).repr = 0 := by
    simp [R1Calculator.endpointNF, R1Calculator.endpoint, NONote.repr]
  rw [hep0] at h1
  exact le_antisymm h1.2 zero_le

private noncomputable def mulL (L : O) (j : ℕ) : O := L + (eps0 * (j : O) - eps0)

private lemma eps0_le_eps0_mul_nat {j : ℕ} (hj : 1 ≤ j) : eps0 ≤ eps0 * (j : O) := by
  simpa using mul_le_mul_right (Nat.cast_le.mpr hj) eps0

private lemma eps0_add_mulL_sub {j : ℕ} (hj : 1 ≤ j) : eps0 + (eps0 * (j : O) - eps0) = eps0 * (j : O) :=
  Ordinal.add_sub_cancel_of_le (eps0_le_eps0_mul_nat hj)

private lemma mulL_one (L : O) : mulL L 1 = L := by simp [mulL]
private lemma mulL_ge_L (L : O) (j : ℕ) : L ≤ mulL L j := le_self_add

private lemma mulL_add_eps0 (L : O) {j : ℕ} (hj : 1 ≤ j) : mulL L j + eps0 = mulL L (j + 1) := by
  dsimp only [mulL]; rw [add_assoc]; congr 1
  apply (add_right_inj eps0).mp
  rw [← add_assoc, eps0_add_mulL_sub hj, eps0_add_mulL_sub (by omega : 1 ≤ j + 1)]
  push_cast; rw [mul_add, mul_one]

private lemma mulL_strictMono (L : O) {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) : mulL L j < mulL L k := by
  dsimp only [mulL]; apply add_lt_add_right
  rw [← add_lt_add_iff_left eps0, eps0_add_mulL_sub hj, eps0_add_mulL_sub (by omega : 1 ≤ k)]
  exact (Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr hjk)

private lemma mulL_le_mulL (L : O) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : mulL L j ≤ mulL L k := by
  rcases hjk.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (mulL_strictMono L hj hlt).le

private lemma mulL_add_lt_L_add_eps0_mul_omega (L : O) {j : ℕ} (hj : 1 ≤ j) {r : O} (hr : r < eps0) :
    mulL L j + r < L + eps0 * ω := by
  dsimp only [mulL]; rw [add_assoc]; apply add_lt_add_right
  rw [← add_lt_add_iff_left eps0, ← add_assoc, eps0_add_mulL_sub hj, eps0_add_eps0_mul_omega]
  exact eps0_mul_nat_add_lt_eps0_mul_omega j hr

private lemma eps0_add_sub_L_mulL_add (L : O) {j : ℕ} (hj : 1 ≤ j) (r : O) :
    eps0 + (mulL L j + r - L) = eps0 * (j : O) + r := by
  dsimp only [mulL]; rw [add_assoc, Ordinal.add_sub_cancel, ← add_assoc, eps0_add_mulL_sub hj]

private lemma lt_L_add_eps0_mul_omega_decomp {L z : O} (hl : L ≤ z) (hz : z < L + eps0 * ω) :
    ∃ q : ℕ, ∃ r : O, 1 ≤ q ∧ r < eps0 ∧ z = mulL L q + r := by
  have hsub_lt : z - L < eps0 * ω := by
    rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hl]; exact hz
  have heps_lt : eps0 + (z - L) < eps0 * ω := by
    calc eps0 + (z - L) < eps0 + eps0 * ω := add_lt_add_right hsub_lt eps0
      _ = eps0 * ω := eps0_add_eps0_mul_omega
  obtain ⟨q, r, hr, heq⟩ := lt_eps0_mul_omega_iff.mp heps_lt
  have hq1 : 1 ≤ q := by
    by_contra! hq0
    have hqz : q = 0 := by omega
    rw [hqz] at heq; simp only [Nat.cast_zero, mul_zero, zero_add] at heq
    exact (le_self_add.trans_eq heq).not_gt hr
  refine ⟨q, r, hq1, hr, ?_⟩
  have hsub_eq : z - L = (eps0 * (q : O) - eps0) + r := by
    apply (add_right_inj eps0).mp; rw [heq, ← add_assoc, eps0_add_mulL_sub hq1]
  rw [← Ordinal.add_sub_cancel_of_le hl, hsub_eq, ← add_assoc]; rfl

private lemma reach_mulL {L : O} (hL : ClosedUnderD L) {j : ℕ} (hj : 1 ≤ j) {v : O}
    (hv_ge : mulL L j ≤ v) (hv_le : v ≤ L + eps0 * ω) : Reach (mulL L j) v := by
  rcases hv_ge.eq_or_lt with rfl | hlt
  · exact reach_refl _
  · have hv_gt_l : L < v := (mulL_ge_L L j).trans_lt hlt
    have hv_sub_pos : 0 < v - L := ord_sub_pos hv_gt_l
    have hv_sub_le : v - L ≤ eps0 * ω := by
      rw [← add_le_add_iff_left L, Ordinal.add_sub_cancel_of_le hv_gt_l.le]; exact hv_le
    have hsh : Shape 0 (fun _ => eps0 * (j : O) - eps0) (fun _ => v - L) :=
      ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => by
        rw [← add_le_add_iff_left L, Ordinal.add_sub_cancel_of_le hv_gt_l.le]; exact hv_ge⟩
    have hE_eps : Reach (eps0 * (j : O)) (eps0 + (v - L)) := by
      rcases hv_le.eq_or_lt with rfl | hv_lt
      · rw [Ordinal.add_sub_cancel, eps0_add_eps0_mul_omega]; exact reach_eps0_mul_omega hj
      · obtain ⟨qv, rv, hqv1, hrv, hv_eq⟩ := lt_L_add_eps0_mul_omega_decomp hv_gt_l.le hv_lt
        rw [hv_eq, eps0_add_sub_L_mulL_add L hqv1]
        have hj_le_qv : j ≤ qv := by
          by_contra! hlt_qv
          have h1 : mulL L qv + rv < mulL L (qv + 1) := by
            rw [← mulL_add_eps0 L hqv1]; exact add_lt_add_right hrv _
          have h2 : mulL L (qv + 1) ≤ mulL L j := mulL_le_mulL L (by omega) hlt_qv
          exact (h1.trans_le h2).not_gt (hv_eq ▸ hlt)
        exact reach_eps0_mul_of_le hj hj_le_qv hrv
    have hE_l := (E_L_iff_eps0 hL hsh hv_sub_pos
      (hv_sub_le.trans (by rw [add_two_eq]; exact (lt_add_one _).le.trans (lt_add_one _).le))).mpr
      (hE_eps.congr (fun _ _ => (eps0_add_mulL_sub hj).symm) (fun _ _ => rfl))
    exact hE_l.congr (fun _ _ => rfl) (fun _ _ => Ordinal.add_sub_cancel_of_le hv_gt_l.le)

private lemma push_multiples_at_L {L : O} (hL : ClosedUnderD L) {F : Finset O} {f : O → O}
    (hf_mono : ∀ z ∈ F, ∀ w ∈ F, z < w → f z < f w)
    (hf_keep : ∀ a ∈ F, ∀ b ∈ F, Reach a b → Reach (f a) (f b))
    {q₁ : ℕ} (_hq1 : 1 ≤ q₁) {u_target v_target : O}
    (hv_mem : v_target ∈ F) (hv_le : v_target ≤ L + eps0 * ω)
    (huv : u_target < v_target) (hu_ge : mulL L q₁ ≤ u_target)
    (hfu : f v_target = u_target) (hfl : L ≤ f L)
    (hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → mulL L j ∈ F) :
    ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → mulL L j ≤ f (mulL L j) := by
  have hu_lt : u_target < L + eps0 * ω := huv.trans_le hv_le
  have hu_ge_l : L ≤ u_target := (mulL_ge_L L q₁).trans hu_ge
  obtain ⟨qu, ru, hqu1, hru, hu_eq⟩ := lt_L_add_eps0_mul_omega_decomp hu_ge_l hu_lt
  have hq1_le_qu : q₁ ≤ qu := by
    by_contra! hlt_qu
    have h1 : mulL L qu + ru < mulL L (qu + 1) := by
      rw [← mulL_add_eps0 L hqu1]; exact add_lt_add_right hru _
    have h2 : mulL L (qu + 1) ≤ mulL L q₁ := mulL_le_mulL L (by omega) hlt_qu
    exact (h1.trans_le h2).not_ge (hu_eq ▸ hu_ge)
  intro j hj1 hjq
  induction j with
  | zero => omega
  | succ j ihj =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa [mulL_one] using hfl
    · have hprev : mulL L j ≤ f (mulL L j) := ihj hjpos (by omega)
      have hlt_step : f (mulL L j) < f (mulL L (j + 1)) :=
        hf_mono _ (hF_mul j hjpos (by omega)) _ (hF_mul (j + 1) (by omega) hjq)
          (mulL_strictMono L hjpos (Nat.lt_succ_self j))
      by_contra! hlt_next
      have hge_j : mulL L j < f (mulL L (j + 1)) := hprev.trans_lt hlt_step
      set s : O := f (mulL L (j + 1)) - mulL L j
      have hs_eq : f (mulL L (j + 1)) = mulL L j + s := (Ordinal.add_sub_cancel_of_le hge_j.le).symm
      have hs_pos : 0 < s := ord_sub_pos hge_j
      have hs_lt : s < eps0 := by
        rw [← add_lt_add_iff_left (mulL L j), ← hs_eq, mulL_add_eps0 L hjpos]; exact hlt_next
      have hR_mv : Reach (mulL L (j + 1)) v_target :=
        reach_mulL hL (by omega) ((mulL_le_mulL L (by omega) hjq).trans (hu_ge.trans huv.le)) hv_le
      have hRf : Reach (mulL L j + s) (mulL L qu + ru) := by
        rw [← hs_eq, ← hu_eq, ← hfu]
        exact hf_keep _ (hF_mul (j + 1) (by omega) hjq) _ hv_mem hR_mv
      have hsh : Shape 0 (fun _ => (eps0 * (j : O) - eps0) + s) (fun _ => (eps0 * (qu : O) - eps0) + ru) :=
        ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => by
          rw [← add_le_add_iff_left L, ← add_assoc, ← add_assoc]; exact reach_le hRf⟩
      have hru_top_pos : 0 < (eps0 * (qu : O) - eps0) + ru := by
        have h1 : mulL L j + s < mulL L qu + ru := by
          have hj_lt_qu : j < qu := by omega
          exact (add_lt_add_right hs_lt (mulL L j)).trans_le
            ((mulL_add_eps0 L hjpos).symm ▸ (mulL_le_mulL L (by omega) hj_lt_qu).trans le_self_add)
        have h2 : L < mulL L qu + ru := (mulL_ge_L L j).trans_lt (hge_j.trans (hs_eq ▸ h1))
        rw [← add_lt_add_iff_left L, add_zero, ← add_assoc]; exact h2
      have hru_top_le : (eps0 * (qu : O) - eps0) + ru ≤ eps0 * ω + 2 := by
        have h1 : mulL L qu + ru < L + eps0 * ω := mulL_add_lt_L_add_eps0_mul_omega L hqu1 hru
        rw [mulL, add_assoc] at h1
        exact ((add_lt_add_iff_left L).mp h1).le.trans
          (by rw [add_two_eq]; exact (lt_add_one _).le.trans (lt_add_one _).le)
      have hRf_l : E 0 (fun _ => L + ((eps0 * (j : O) - eps0) + s))
          (fun _ => L + ((eps0 * (qu : O) - eps0) + ru)) :=
        hRf.congr (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
          (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
      have hRf_eps : Reach (eps0 * (j : O) + s) (eps0 * (qu : O) + ru) :=
        ((E_L_iff_eps0 hL hsh hru_top_pos hru_top_le).mp hRf_l).congr
          (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hjpos])
          (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hqu1])
      have hspec := (reach_lt_eps0_mul_omega_iff (eps0_mul_nat_add_lt_eps0_mul_omega qu hru)).mp hRf_eps
      rcases (reachSpec_iff hs_lt hru).mp hspec with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, hs0⟩
      · omega
      · omega
      · exact hs_pos.ne' hs0

private lemma respond_ge_L {L W : O} (hGB : GuardBoth L W) {m : ℕ} {u v : ℕ → O} (hE : E m u v)
    (hguard : L < u 0 ∨ W < v m) {F : Finset O} (hlow : ∀ z ∈ F, z < v m) (hlF : L ∈ F) :
    ∃ f : O → O, Response m u v E E F f ∧ L ≤ f L := by
  classical
  rcases hguard with hlu0 | htop
  · obtain ⟨f, rf⟩ := hE.respond F hlow
    exact ⟨f, rf, (rf.fix L hlF hlu0).ge⟩
  · obtain ⟨V, _, _, hV_le, hgd⟩ := hGB
    have hlow' : ∀ z ∈ F ∪ V, z < v m := fun z hz => by
      rcases Finset.mem_union.mp hz with hz | hz
      · exact hlow z hz
      · exact (hV_le z hz).trans_lt htop
    obtain ⟨f, rf⟩ := hE.respond (F ∪ V) hlow'
    have hfl : L ≤ f L := (hgd f ((posMap_of_response rf).sub Finset.subset_union_right)).2
    have rf_sub : Response m u v E E F f :=
      ⟨fun z hz w hw hzw => rf.mono z (Finset.mem_union_left _ hz) w (Finset.mem_union_left _ hw) hzw,
       fun z hz hlt => rf.fix z (Finset.mem_union_left _ hz) hlt,
       fun i hi hmem => rf.pin i hi (Finset.mem_union_left _ hmem),
       fun z hz => rf.bound z (Finset.mem_union_left _ hz),
       fun k p q hEpq inF => rf.keep k p q hEpq (fun i hi =>
         ⟨Finset.mem_union_left _ (inF i hi).1, Finset.mem_union_left _ (inF i hi).2⟩)⟩
    exact ⟨f, rf_sub, hfl⟩

private lemma E_eq_of_L_lt_y_le_L_add_eps0_mul_omega {L W : O} (hL : ClosedUnderD L)
    (hGB : GuardBoth L W) {m : ℕ} {u v : ℕ → O} (hE : E m u v)
    {i : ℕ} (hi : i < m) (hvi_gt : L < v i) (hvi_le : v i ≤ L + eps0 * ω)
    (hguard : L < u 0 ∨ W < v m) : u i = v i := by
  classical
  by_contra hne
  have hlt_uv : u i < v i := (hE.shape.le i hi.le).lt_of_ne hne
  have hu_ge_l : L ≤ u i := by
    by_contra! hlt
    obtain ⟨w, hwu, hwl, Ww⟩ := hL.walls_cofinal (u i) hlt
    exact hne ((Ww.split hE (hwl.trans (hvi_gt.trans (hE.shape.right i m hi le_rfl)))).2 i hi.le hwu)
  obtain ⟨q₁, r₁, hq1, hr₁, hu_eq⟩ := lt_L_add_eps0_mul_omega_decomp hu_ge_l (hlt_uv.trans_le hvi_le)
  have hsplit : (∀ x < eps0, mulL L q₁ + x < v i) ∨
      ∃ r₂, r₁ < r₂ ∧ r₂ < eps0 ∧ v i = mulL L q₁ + r₂ := by
    rcases hvi_le.eq_or_lt with hvi_eq | hvi_lt
    · left; intro x hx; rw [hvi_eq]; exact mulL_add_lt_L_add_eps0_mul_omega L hq1 hx
    · obtain ⟨q₂, r₂, hq2, hr₂, hv_eq⟩ := lt_L_add_eps0_mul_omega_decomp hvi_gt.le hvi_lt
      have hlt' : eps0 * (q₁ : O) + r₁ < eps0 * (q₂ : O) + r₂ := by
        rw [← eps0_add_sub_L_mulL_add L hq1, ← eps0_add_sub_L_mulL_add L hq2]
        apply add_lt_add_right
        rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le (hu_eq ▸ hu_ge_l),
          Ordinal.add_sub_cancel_of_le (hv_eq ▸ hvi_gt.le)]
        rwa [← hu_eq, ← hv_eq]
      rcases (eps0_mul_add_lt_iff hr₁ hr₂).mp hlt' with hq_lt | ⟨rfl, hr_lt⟩
      · left; intro x hx; rw [hv_eq]
        have hlt2 : eps0 * (q₁ : O) + x < eps0 * (q₂ : O) + r₂ :=
          (eps0_mul_add_lt_iff hx hr₂).mpr (Or.inl hq_lt)
        rw [← eps0_add_sub_L_mulL_add L hq1, ← eps0_add_sub_L_mulL_add L hq2] at hlt2
        have hsub := (add_lt_add_iff_left eps0).mp hlt2
        rw [← add_lt_add_iff_left L,
          Ordinal.add_sub_cancel_of_le ((mulL_ge_L L q₁).trans le_self_add),
          Ordinal.add_sub_cancel_of_le ((mulL_ge_L L q₂).trans le_self_add)] at hsub
        exact hsub
      · exact Or.inr ⟨r₂, hr_lt, hr₂, hv_eq⟩
  have hR1_to_E : ∀ {x y : O}, 0 < x → x < eps0 → y < eps0 →
      R1Calculator.PureR1.R1 x y → Reach (mulL L q₁ + x) (mulL L q₁ + y) := by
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
      have h1 : mulL L q₁ + y < L + eps0 * ω := mulL_add_lt_L_add_eps0_mul_omega L hq1 hy
      rw [mulL, add_assoc] at h1
      exact ((add_lt_add_iff_left L).mp h1).le.trans
        (by rw [add_two_eq]; exact (lt_add_one _).le.trans (lt_add_one _).le)
    have hE_l := (E_L_iff_eps0 hL hsh hy_pos hy_le).mpr
      (hRxy_E.congr (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hq1])
        (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hq1]))
    exact hE_l.congr (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
      (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
  have hE_to_R1 : ∀ {gx gy : O}, 0 < gx → gx < eps0 → gy < eps0 →
      Reach (mulL L q₁ + gx) (mulL L q₁ + gy) → R1Calculator.PureR1.R1 gx gy := by
    intro gx gy hgx_pos hgx hgy hRf
    have hsh : Shape 0 (fun _ => (eps0 * (q₁ : O) - eps0) + gx) (fun _ => (eps0 * (q₁ : O) - eps0) + gy) :=
      ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => by
        rw [← add_le_add_iff_left L, ← add_assoc, ← add_assoc]; exact reach_le hRf⟩
    have hgy_pos : 0 < (eps0 * (q₁ : O) - eps0) + gy := by
      have h1 : L < mulL L q₁ + gx := (mulL_ge_L L q₁).trans_lt (by simpa using add_lt_add_right hgx_pos (mulL L q₁))
      have h2 : L < mulL L q₁ + gy := h1.trans_le (reach_le hRf)
      rw [mulL, add_assoc] at h2; exact (add_lt_add_iff_left L).mp (by simpa using h2)
    have hgy_le : (eps0 * (q₁ : O) - eps0) + gy ≤ eps0 * ω + 2 := by
      have h1 : mulL L q₁ + gy < L + eps0 * ω := mulL_add_lt_L_add_eps0_mul_omega L hq1 hgy
      rw [mulL, add_assoc] at h1
      exact ((add_lt_add_iff_left L).mp h1).le.trans
        (by rw [add_two_eq]; exact (lt_add_one _).le.trans (lt_add_one _).le)
    have hRf_l : E 0 (fun _ => L + ((eps0 * (q₁ : O) - eps0) + gx))
        (fun _ => L + ((eps0 * (q₁ : O) - eps0) + gy)) :=
      hRf.congr (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
        (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
    have hRf_eps : Reach (eps0 * (q₁ : O) + gx) (eps0 * (q₁ : O) + gy) :=
      ((E_L_iff_eps0 hL hsh hgy_pos hgy_le).mp hRf_l).congr
        (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hq1])
        (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hq1])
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
    let Mset : Finset O := (Finset.Icc 1 q₁).image (mulL L)
    let F : Finset O := insert (v i) (Mset ∪ U.image (fun x => mulL L q₁ + x))
    have hlowF : ∀ p ∈ F, p < v m := by
      intro p hp
      have hvi_lt : v i < v m := hE.shape.right i m hi le_rfl
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hvi_lt
      · rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
          have hle : mulL L j ≤ u i :=
            (mulL_le_mulL L (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).trans (hu_eq ▸ le_self_add)
          exact (hle.trans_lt hlt_uv).trans hvi_lt
        · rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
          exact (hall_lt x ((hUc x hx).trans hc_lt)).trans hvi_lt
    have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → mulL L j ∈ F := fun j hj1 hjq =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩))
    have hlF : L ∈ F := mulL_one L ▸ hF_mul 1 le_rfl hq1
    obtain ⟨f, rf, hfl⟩ := respond_ge_L hGB hE hguard hlowF hlF
    have hviF : v i ∈ F := Finset.mem_insert_self _ _
    have hF_U : ∀ x ∈ U, mulL L q₁ + x ∈ F := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    have hf_vi : f (v i) = u i := rf.pin i hi.le hviF
    have hf_q1 : mulL L q₁ ≤ f (mulL L q₁) :=
      push_multiples_at_L hL rf.mono
        (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
        hq1 hviF hvi_le hlt_uv (hu_eq ▸ le_self_add) hf_vi hfl hF_mul q₁ hq1 le_rfl
    have hf_U_range : ∀ x ∈ U, mulL L q₁ ≤ f (mulL L q₁ + x) ∧ f (mulL L q₁ + x) < mulL L q₁ + r₁ := by
      intro x hx
      have hge : mulL L q₁ ≤ f (mulL L q₁ + x) := by
        rcases (zero_le : (0 : O) ≤ x).eq_or_lt with h0 | hpos
        · simpa [← h0] using hf_q1
        · exact hf_q1.trans (rf.mono _ (hF_mul q₁ hq1 le_rfl) _ (hF_U x hx)
            (by simpa using add_lt_add_right hpos (mulL L q₁))).le
      have hlt : f (mulL L q₁ + x) < mulL L q₁ + r₁ := by
        rw [← hu_eq, ← hf_vi]; exact rf.mono _ (hF_U x hx) _ hviF (hall_lt x ((hUc x hx).trans hc_lt))
      exact ⟨hge, hlt⟩
    let g : O → O := fun x => f (mulL L q₁ + x) - mulL L q₁
    have hg_add : ∀ x ∈ U, mulL L q₁ + g x = f (mulL L q₁ + x) := fun x hx =>
      Ordinal.add_sub_cancel_of_le (hf_U_range x hx).1
    have hg_lt_r1 : ∀ x ∈ U, g x < r₁ := fun x hx => by
      have h := (hf_U_range x hx).2; rw [← hg_add x hx] at h; exact (add_lt_add_iff_left _).mp h
    have hg_mono : ∀ x ∈ U, ∀ y ∈ U, x < y → g x < g y := fun x hx y hy hxy => by
      rw [← add_lt_add_iff_left (mulL L q₁), hg_add x hx, hg_add y hy]
      exact rf.mono _ (hF_U x hx) _ (hF_U y hy) (add_lt_add_right hxy _)
    have hg_keep : ∀ x ∈ U, ∀ y ∈ U,
        R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (g x) (g y) := by
      intro x hx y hy hRxy
      rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
      · have hy0 : y = 0 := pureR1_zero_right_eq (hx0 ▸ hRxy)
        rw [← hx0, hy0]; exact R1Calculator.PureR1.R1_refl _
      · have hRf : Reach (mulL L q₁ + g x) (mulL L q₁ + g y) := by
          rw [hg_add x hx, hg_add y hy]
          exact rf.keep 0 (fun _ => mulL L q₁ + x) (fun _ => mulL L q₁ + y)
            (hR1_to_E hxpos ((hUc x hx).trans hc_lt) ((hUc y hy).trans hc_lt) hRxy)
            (fun _ _ => ⟨hF_U x hx, hF_U y hy⟩)
        have hgx_pos : 0 < g x := by
          have h1 : mulL L q₁ < mulL L q₁ + g x := by
            rw [hg_add x hx]
            exact hf_q1.trans_lt (rf.mono _ (hF_mul q₁ hq1 le_rfl) _ (hF_U x hx)
              (by simpa using add_lt_add_right hxpos (mulL L q₁)))
          exact (add_lt_add_iff_left (mulL L q₁)).mp (by simpa using h1)
        exact hE_to_R1 hgx_pos ((hg_lt_r1 x hx).trans hr₁) ((hg_lt_r1 y hy).trans hr₁) hRf
    exact not_lt_of_ge (hU g hg_mono hg_keep) ((hg_lt_r1 (r₁ + 1) hr1sU).trans (lt_add_one r₁))
  · obtain ⟨G, hGle, hr2G, hG⟩ := JointPinsEps0StageOneClosure.not_eq_of_R1_preserving hr_lt hr₂
    let Mset : Finset O := (Finset.Icc 1 q₁).image (mulL L)
    let F : Finset O := Mset ∪ G.image (fun x => mulL L q₁ + x)
    have hlowF : ∀ p ∈ F, p < v m := by
      intro p hp
      have hvi_lt : v i < v m := hE.shape.right i m hi le_rfl
      rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
        have hle : mulL L j ≤ v i :=
          (mulL_le_mulL L (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).trans (hv_eq ▸ le_self_add)
        exact hle.trans_lt hvi_lt
      · rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        exact (hv_eq ▸ add_le_add_right (hGle x hx) (mulL L q₁)).trans_lt hvi_lt
    have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → mulL L j ∈ F := fun j hj1 hjq =>
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩)
    have hlF : L ∈ F := mulL_one L ▸ hF_mul 1 le_rfl hq1
    obtain ⟨f, rf, hfl⟩ := respond_ge_L hGB hE hguard hlowF hlF
    have hF_G : ∀ x ∈ G, mulL L q₁ + x ∈ F := fun x hx =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have hviF : v i ∈ F := hv_eq ▸ hF_G r₂ hr2G
    have hf_vi : f (v i) = u i := rf.pin i hi.le hviF
    have hf_q1 : mulL L q₁ ≤ f (mulL L q₁) :=
      push_multiples_at_L hL rf.mono
        (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
        hq1 hviF hvi_le hlt_uv (hu_eq ▸ le_self_add) hf_vi hfl hF_mul q₁ hq1 le_rfl
    have hf_G_range : ∀ x ∈ G, mulL L q₁ ≤ f (mulL L q₁ + x) ∧ f (mulL L q₁ + x) ≤ mulL L q₁ + r₁ := by
      intro x hx
      have hge : mulL L q₁ ≤ f (mulL L q₁ + x) := by
        rcases (zero_le : (0 : O) ≤ x).eq_or_lt with h0 | hpos
        · simpa [← h0] using hf_q1
        · exact hf_q1.trans (rf.mono _ (hF_mul q₁ hq1 le_rfl) _ (hF_G x hx)
            (by simpa using add_lt_add_right hpos (mulL L q₁))).le
      have hle : f (mulL L q₁ + x) ≤ mulL L q₁ + r₁ := by
        rw [← hu_eq, ← hf_vi]
        rcases (hGle x hx).eq_or_lt with rfl | hlt
        · rw [hv_eq]
        · exact (rf.mono _ (hF_G x hx) _ hviF (hv_eq ▸ add_lt_add_right hlt (mulL L q₁))).le
      exact ⟨hge, hle⟩
    let g : O → O := fun x => f (mulL L q₁ + x) - mulL L q₁
    have hg_add : ∀ x ∈ G, mulL L q₁ + g x = f (mulL L q₁ + x) := fun x hx =>
      Ordinal.add_sub_cancel_of_le (hf_G_range x hx).1
    have hg_le_r1 : ∀ x ∈ G, g x ≤ r₁ := fun x hx => by
      have h := (hf_G_range x hx).2; rw [← hg_add x hx] at h; exact (add_le_add_iff_left _).mp h
    have hg_mono : ∀ x ∈ G, ∀ y ∈ G, x < y → g x < g y := fun x hx y hy hxy => by
      rw [← add_lt_add_iff_left (mulL L q₁), hg_add x hx, hg_add y hy]
      exact rf.mono _ (hF_G x hx) _ (hF_G y hy) (add_lt_add_right hxy _)
    have hg_keep : ∀ x ∈ G, ∀ y ∈ G,
        R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (g x) (g y) := by
      intro x hx y hy hRxy
      rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
      · have hy0 : y = 0 := pureR1_zero_right_eq (hx0 ▸ hRxy)
        rw [← hx0, hy0]; exact R1Calculator.PureR1.R1_refl _
      · have hRf : Reach (mulL L q₁ + g x) (mulL L q₁ + g y) := by
          rw [hg_add x hx, hg_add y hy]
          exact rf.keep 0 (fun _ => mulL L q₁ + x) (fun _ => mulL L q₁ + y)
            (hR1_to_E hxpos ((hGle x hx).trans_lt hr₂) ((hGle y hy).trans_lt hr₂) hRxy)
            (fun _ _ => ⟨hF_G x hx, hF_G y hy⟩)
        have hgx_pos : 0 < g x := by
          have h1 : mulL L q₁ < mulL L q₁ + g x := by
            rw [hg_add x hx]
            exact hf_q1.trans_lt (rf.mono _ (hF_mul q₁ hq1 le_rfl) _ (hF_G x hx)
              (by simpa using add_lt_add_right hxpos (mulL L q₁)))
          exact (add_lt_add_iff_left (mulL L q₁)).mp (by simpa using h1)
        exact hE_to_R1 hgx_pos ((hg_le_r1 x hx).trans_lt hr₁) ((hg_le_r1 y hy).trans_lt hr₁) hRf
    have hgr2 : g r₂ = r₁ := by
      apply (add_right_inj (mulL L q₁)).mp
      rw [hg_add r₂ hr2G, ← hv_eq, hf_vi, hu_eq]
    exact hG g hg_mono hg_keep hgr2

/-- **General Wall Theorem above any `ClosedUnderD L`:**
If `1 ≤ k` and `GuardBoth L (L + delta k)`, then `Wall (L + delta k)`. -/
theorem wall_of_guardBoth {L : O} (hL : ClosedUnderD L) {k : ℕ} (_hk : 1 ≤ k)
    (hGB : GuardBoth L (L + delta k)) : Wall (L + delta k) where
  top := hGB.guard
  still := by
    classical
    intro n x y hE htop i hi hyi
    rcases lt_trichotomy (y i) L with hlt_l | heq_l | hgt_l
    · obtain ⟨w, hwy, hwl, Ww⟩ := hL.walls_cofinal (y i) hlt_l
      exact Ww.still n x y hE (hwl.trans ((lt_add_of_pos_right L (delta_pos k)).trans htop)) i hi hwy
    · by_contra hne
      have hxi_lt : x i < L := heq_l ▸ (hE.shape.le i hi.le).lt_of_ne hne
      obtain ⟨w, hwx, hwl, Ww⟩ := hL.walls_cofinal (x i) hxi_lt
      exact hne ((Ww.split hE (hwl.trans ((lt_add_of_pos_right L (delta_pos k)).trans htop))).2 i hi.le hwx)
    · rcases le_or_gt (y i) (L + eps0 * ω) with hle_om | hgt_om
      · exact E_eq_of_L_lt_y_le_L_add_eps0_mul_omega hL hGB hE hi hgt_l hle_om (Or.inr htop)
      · let p0 : O := L
        let p1 : O := L + eps0 * ω
        let p2 : O := L + (eps0 * ω + 1)
        let p3 : O := L + (eps0 * ω + 2)
        have h01 : p0 < p1 := by simpa [p0, p1] using add_lt_add_right eps0_mul_omega_pos L
        have h12 : p1 < p2 := add_lt_add_right (lt_add_one _) L
        have h23 : p2 < p3 := add_lt_add_right (by rw [add_two_eq]; exact lt_add_one _) L
        have hp3_le_W : p3 ≤ L + delta k := add_le_add_right (eps0_mul_omega_add_two_le_delta k) L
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
          have hlowF : ∀ z ∈ F, z < y n := fun z hz => by
            simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact ((h01.trans (h12.trans h23)).trans_le hp3_le_W).trans htop
            · exact ((h12.trans h23).trans_le hp3_le_W).trans htop
            · exact (h23.trans_le hp3_le_W).trans htop
            · exact hp3_le_W.trans_lt htop
          obtain ⟨f, rf, hfl⟩ := respond_ge_L hGB hE (Or.inr htop) hlowF (by simp [F, p0])
          have hp0F : p0 ∈ F := by simp [F]
          have hp1F : p1 ∈ F := by simp [F]
          have hp2F : p2 ∈ F := by simp [F]
          have hp3F : p3 ∈ F := by simp [F]
          have hf_p2 : f p2 = x i := by rw [hp2_eq]; exact rf.pin i hi.le (hp2_eq ▸ hp2F)
          have hS_f : E 1 (fun s => if s = 0 then f p1 else f p2)
              (fun s => if s = 0 then f p2 else f p3) :=
            (rf.keep 1 (fun s => if s = 0 then p1 else p2) (fun s => if s = 0 then p2 else p3)
              (shiftRow_L hL) (fun s hs => by
                rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
                · exact ⟨hp1F, hp2F⟩
                · exact ⟨hp2F, hp3F⟩)).congr
              (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
              (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
          have hl_lt_fp1 : L < f p1 := hfl.trans_lt (rf.mono _ hp0F _ hp1F h01)
          have hl_lt_fp2 : L < f p2 := hl_lt_fp1.trans (rf.mono _ hp1F _ hp2F h12)
          have heq_f := E_eq_of_L_lt_y_le_L_add_eps0_mul_omega hL hGB hS_f (by omega : 0 < 1)
            (by simpa using hl_lt_fp2) (by simpa [hf_p2] using hxi_le)
            (Or.inl (by simpa using hl_lt_fp1))
          simp only [↓reduceIte] at heq_f; exact (rf.mono _ hp1F _ hp2F h12).ne heq_f
        · have hp3_le : p3 ≤ y i := by
            have : p2 + 1 ≤ y i := Order.add_one_le_of_lt hp2_lt
            simpa [p2, p3, add_assoc, add_two_eq] using this
          obtain ⟨j, hjk, hyi_eq⟩ := lt_add_delta_decomp hp3_le hyi
          let Dset : Finset O := (Finset.range (j + 1)).image (fun t => L + delta t)
          let F : Finset O := insert p0 (insert p1 (insert p2 Dset))
          have hlowF : ∀ z ∈ F, z < y n := fun z hz => by
            simp only [F, Finset.mem_insert] at hz
            rcases hz with rfl | rfl | rfl | hz
            · exact ((h01.trans (h12.trans h23)).trans_le hp3_le_W).trans htop
            · exact ((h12.trans h23).trans_le hp3_le_W).trans htop
            · exact (h23.trans_le hp3_le_W).trans htop
            · rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
              have htk : t ≤ k := by have := Finset.mem_range.mp ht; omega
              exact (add_le_add_right (delta_mono htk) L).trans_lt htop
          have hp0F : p0 ∈ F := by simp [F]
          have hp1F : p1 ∈ F := by simp [F]
          have hp2F : p2 ∈ F := by simp [F]
          have hF_del : ∀ t ≤ j, L + delta t ∈ F := fun t ht =>
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩)))
          have hp3F : p3 ∈ F := by simpa [p3, delta_zero] using hF_del 0 (Nat.zero_le j)
          obtain ⟨f, rf, hfl⟩ := respond_ge_L hGB hE (Or.inr htop) hlowF hp0F
          have hS_f : E 1 (fun s => if s = 0 then f p1 else f p2)
              (fun s => if s = 0 then f p2 else f p3) :=
            (rf.keep 1 (fun s => if s = 0 then p1 else p2) (fun s => if s = 0 then p2 else p3)
              (shiftRow_L hL) (fun s hs => by
                rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
                · exact ⟨hp1F, hp2F⟩
                · exact ⟨hp2F, hp3F⟩)).congr
              (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
              (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
          have hL_le_fp1 : L ≤ f p1 := hfl.trans (rf.mono _ hp0F _ hp1F h01).le
          have hge_p3 : L + delta 0 ≤ f (L + delta 0) := by
            have := shiftRow_ge_above_L hL hS_f (by simpa using hL_le_fp1) (by simp)
            simpa [p3, delta_zero] using this
          have hstep : ∀ t ≤ j, L + delta t ≤ f (L + delta t) := by
            intro t ht
            induction t with
            | zero => exact hge_p3
            | succ t iht =>
              have hprev := iht (by omega)
              have hlt_f := rf.mono _ (hF_del t (by omega)) _ (hF_del (t + 1) ht)
                (add_lt_add_right (delta_strictMono (Nat.lt_succ_self t)) L)
              have : (L + delta t) + 1 ≤ f (L + delta (t + 1)) :=
                Order.add_one_le_of_lt (hprev.trans_lt hlt_f)
              simpa [delta_succ, add_assoc] using this
          have hge_yi : y i ≤ x i := by
            have h1 := hstep j le_rfl
            rw [← hyi_eq] at h1
            have hpin : f (y i) = x i := rf.pin i hi.le (hyi_eq ▸ hF_del j le_rfl)
            rwa [hpin] at h1
          exact le_antisymm (hE.shape.le i hi.le) hge_yi

end GeneralWallTheory

/-!
## Section 3: The `ShiftChain` hierarchy and `GuardBoth` for `WT (k + 1)`
-/

section ShiftChainTheory

/-- A `ShiftChain m a` is a strictly increasing sequence `a 0 < a 1 < ... < a (m + 3)` such that
`E 1 (a 1, a 2) (a 2, a 3)` is a proper shift-row and `Reach (a 0) (a (m + 3))`. -/
def ShiftChain (m : ℕ) (a : ℕ → O) : Prop :=
  (∀ i j, i < j → j ≤ m + 3 → a i < a j) ∧
  E 1 (fun s => if s = 0 then a 1 else a 2) (fun s => if s = 0 then a 2 else a 3) ∧
  Reach (a 0) (a (m + 3))

lemma shiftChain_zero_ge {a : ℕ → O} (h : ShiftChain 0 a) : WT 0 ≤ a 3 := by
  obtain ⟨hmono, hS, _⟩ := h
  have hlt12 : a 1 < a 2 := hmono 1 2 (by omega) (by omega)
  have hge := (eps0_mul_omega_lt_y_of_proper_move hS (by omega : 0 < 1) (by simpa using hlt12)).2
  simpa [WT_zero] using hge

lemma shiftChain_above_L {L : O} (hL : ClosedUnderD L) {m : ℕ} {a : ℕ → O}
    (h : ShiftChain m a) (hLa0 : L ≤ a 0) : L + delta m ≤ a (m + 3) := by
  obtain ⟨hmono, hS, _⟩ := h
  have hLa1 : L ≤ a 1 := hLa0.trans (hmono 0 1 (by omega) (by omega)).le
  have hge0 : L + delta 0 ≤ a 3 := by
    rw [delta_zero]
    exact shiftRow_ge_above_L hL hS (by simpa using hLa1) (by simp)
  have hstep : ∀ t ≤ m, L + delta t ≤ a (t + 3) := by
    intro t ht
    induction t with
    | zero => simpa using hge0
    | succ t iht =>
      have hprev := iht (by omega)
      have hlt := hmono (t + 3) (t + 4) (by omega) (by omega)
      have : (L + delta t) + 1 ≤ a (t + 4) := Order.add_one_le_of_lt (hprev.trans_lt hlt)
      simpa [delta_succ, add_assoc] using this
  exact hstep m le_rfl

lemma shiftChain_prefix {m : ℕ} {a : ℕ → O} (h : ShiftChain (m + 1) a) : ShiftChain m a := by
  obtain ⟨hmono, hS, hR⟩ := h
  refine ⟨fun i j hij hj => hmono i j hij (by omega), hS, ?_⟩
  exact Reach.lower hR (hmono 0 (m + 3) (by omega) (by omega)).le
    (hmono (m + 3) (m + 4) (by omega) le_rfl).le

lemma shiftChain_shift_down {p : O} (hW : Wall p) {m : ℕ} {a : ℕ → O}
    (h : ShiftChain m a) (hpa0 : p + 1 ≤ a 0) :
    ShiftChain m (fun i => a i - (p + 1)) := by
  obtain ⟨hmono, hS, hR⟩ := h
  have hge : ∀ i ≤ m + 3, p + 1 ≤ a i := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact hpa0
    · exact hpa0.trans (hmono 0 i hpos hi).le
  have hsh := wall_shift hW
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij hj
    rw [← add_lt_add_iff_left (p + 1), Ordinal.add_sub_cancel_of_le (hge i (by omega)),
      Ordinal.add_sub_cancel_of_le (hge j hj)]
    exact hmono i j hij hj
  · have hS' : E 1 (fun s => (p + 1) + (if s = 0 then a 1 - (p + 1) else a 2 - (p + 1)))
        (fun s => (p + 1) + (if s = 0 then a 2 - (p + 1) else a 3 - (p + 1))) :=
      hS.congr
        (fun s hs => by
          rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
          · simp [Ordinal.add_sub_cancel_of_le (hge 1 (by omega))]
          · simp [Ordinal.add_sub_cancel_of_le (hge 2 (by omega))])
        (fun s hs => by
          rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
          · simp [Ordinal.add_sub_cancel_of_le (hge 2 (by omega))]
          · simp [Ordinal.add_sub_cancel_of_le (hge 3 (by omega))])
    exact (hsh 1 _ _).mp hS'
  · have hR' : E 0 (fun _ => (p + 1) + (a 0 - (p + 1)))
        (fun _ => (p + 1) + (a (m + 3) - (p + 1))) :=
      hR.congr (fun _ _ => (Ordinal.add_sub_cancel_of_le (hge 0 (by omega))).symm)
        (fun _ _ => (Ordinal.add_sub_cancel_of_le (hge (m + 3) le_rfl)).symm)
    exact (hsh 0 _ _).mp hR'

/-- Periodicity of `Wall` along `DT k * n + r` given `Wall (WT k)`. -/
lemma wall_DT_mul_add {k : ℕ} (hWk : Wall (WT k)) (n : ℕ) (r : O) :
    Wall (DT k * (n : O) + r) ↔ Wall r := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    have hmul : DT k * ((n + 1 : ℕ) : O) = (DT k * (n : O) + WT k) + 1 := by
      push_cast; rw [mul_add, mul_one, DT, add_assoc]
    rw [hmul]
    have hWn : Wall (DT k * (n : O) + WT k) := (ih (WT k)).mpr hWk
    exact wall_add hWn

lemma wall_DT_mul_add_WT {k : ℕ} (hWk : Wall (WT k)) (n : ℕ) :
    Wall (DT k * (n : O) + WT k) :=
  (wall_DT_mul_add hWk n (WT k)).mpr hWk

lemma DT_pos (k : ℕ) : 0 < DT k := by
  unfold DT
  exact Order.lt_add_one_iff.mpr zero_le

lemma DT_mul_nat_lt_LT (k n : ℕ) : DT k * (n : O) < LT k :=
  (Ordinal.isNormal_mul_right (DT_pos k)).strictMono (Ordinal.natCast_lt_omega0 n)

lemma lt_LT_iff {k : ℕ} {z : O} : z < LT k ↔ ∃ n : ℕ, z < DT k * (n : O) := by
  rw [LT, ← Ordinal.iSup_natCast, Ordinal.mul_iSup, Ordinal.lt_iSup_iff]

/-- Every `LT k` is `ClosedUnderD` once `Wall (WT k)` holds. -/
lemma closedUnderD_LT {k : ℕ} (hWk : Wall (WT k)) : ClosedUnderD (LT k) := by
  refine ⟨?_, ?_⟩
  · rw [LT_eq k]
    exact mul_pos eps0_pos (Ordinal.opow_pos _ Ordinal.omega0_pos)
  · intro α hα
    obtain ⟨n, hn⟩ := lt_LT_iff.mp hα
    refine ⟨DT k * (n : O) + WT k, hn.le.trans le_self_add, wall_DT_mul_add_WT hWk n, ?_⟩
    have hD_le : D ≤ DT k := by
      cases k with
      | zero => rw [DT_zero]
      | succ k' =>
        unfold DT
        rw [WT_succ]
        exact (D_le_delta (by omega : 1 ≤ k' + 1)).trans (le_add_self.trans (lt_add_one _).le)
    have h2 : (DT k * (n : O) + WT k) + 1 + D ≤ DT k * ((n + 2 : ℕ) : O) := by
      have hsucc1 : (DT k * (n : O) + WT k) + 1 = DT k * ((n + 1 : ℕ) : O) := by
        push_cast; rw [mul_add, mul_one, DT, add_assoc]
      rw [hsucc1]
      have hsucc2 : DT k * ((n + 2 : ℕ) : O) = DT k * ((n + 1 : ℕ) : O) + DT k := by
        rw [show n + 2 = (n + 1) + 1 by rfl, Nat.cast_succ, mul_add, mul_one]
      rw [hsucc2]
      exact add_le_add_right hD_le _
    exact h2.trans_lt (DT_mul_nat_lt_LT k (n + 2))

/-- **Inductive `ShiftChain` lower bound step:**
If `Wall (WT k)` and every `ShiftChain k a` satisfies `WT k ≤ a (k + 3)`, then every
`ShiftChain (k + 1) a` satisfies `LT k ≤ a 0` and `WT (k + 1) ≤ a (k + 4)`. -/
lemma shiftChain_step_lower {k : ℕ} (hWk : Wall (WT k))
    (hIH : ∀ a, ShiftChain k a → WT k ≤ a (k + 3))
    {a : ℕ → O} (h : ShiftChain (k + 1) a) :
    LT k ≤ a 0 ∧ WT (k + 1) ≤ a (k + 4) := by
  have hge_mul : ∀ n : ℕ, DT k * (n : O) ≤ a 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      have hWn : Wall (DT k * (n : O) + WT k) := wall_DT_mul_add_WT hWk n
      have hsucc : DT k * ((n + 1 : ℕ) : O) = (DT k * (n : O) + WT k) + 1 := by
        push_cast; rw [mul_add, mul_one, DT, add_assoc]
      rw [hsucc]
      by_contra! hlt
      have ha0_le : a 0 ≤ DT k * (n : O) + WT k := Order.le_of_lt_add_one hlt
      have hlt_top : a (k + 4) ≤ DT k * (n : O) + WT k := by
        by_contra! hgt
        exact hardWall_of_wall hWn (a 0) ha0_le (a (k + 4)) hgt h.2.2
      have hpre := shiftChain_prefix h
      have hshift_down : ShiftChain k (fun i => a i - DT k * (n : O)) := by
        cases n with
        | zero => simpa using hpre
        | succ n' =>
          have hWn' : Wall (DT k * (n' : O) + WT k) := wall_DT_mul_add_WT hWk n'
          have heq : (DT k * (n' : O) + WT k) + 1 = DT k * ((n' + 1 : ℕ) : O) := by
            push_cast; rw [mul_add, mul_one, DT, add_assoc]
          rw [← heq] at ihn ⊢
          exact shiftChain_shift_down hWn' hpre ihn
      have hge_k := hIH _ hshift_down
      have ha_k3_ge : DT k * (n : O) + WT k ≤ a (k + 3) := by
        have hge3 : DT k * (n : O) ≤ a (k + 3) :=
          ihn.trans (h.1 0 (k + 3) (by omega) (by omega)).le
        rw [← Ordinal.add_sub_cancel_of_le hge3]
        exact add_le_add_right hge_k _
      have hlt34 : a (k + 3) < a (k + 4) := h.1 (k + 3) (k + 4) (by omega) le_rfl
      exact (ha_k3_ge.trans_lt hlt34).not_ge hlt_top
  have hLT_le : LT k ≤ a 0 := by
    rw [LT, ← Ordinal.iSup_natCast, Ordinal.mul_iSup]
    exact Ordinal.iSup_le hge_mul
  exact ⟨hLT_le, shiftChain_above_L (closedUnderD_LT hWk) h hLT_le⟩

/-- **Simultaneous Guard from `ShiftChain` + `Reach`:**
If `Wall (WT k)`, `ShiftChain k` lower bound holds, and `Reach (LT k) (WT (k + 1))`, then
`GuardBoth (LT k) (WT (k + 1))`. -/
theorem guardBoth_of_shiftChain {k : ℕ} (hWk : Wall (WT k))
    (hIH : ∀ a, ShiftChain k a → WT k ≤ a (k + 3))
    (hReach : Reach (LT k) (WT (k + 1))) :
    GuardBoth (LT k) (WT (k + 1)) := by
  classical
  have hL : ClosedUnderD (LT k) := closedUnderD_LT hWk
  let a : ℕ → O := fun i =>
    if i = 0 then LT k
    else if i = 1 then LT k + eps0 * ω
    else if i = 2 then LT k + (eps0 * ω + 1)
    else LT k + delta (i - 3)
  have ha0 : a 0 = LT k := rfl
  have ha1 : a 1 = LT k + eps0 * ω := rfl
  have ha2 : a 2 = LT k + (eps0 * ω + 1) := rfl
  have ha3 : a 3 = LT k + delta 0 := by simp [a]
  have ha_tail : ∀ t : ℕ, a (t + 3) = LT k + delta t := fun t => by simp [a]
  have ha_top : a (k + 4) = WT (k + 1) := by
    have := ha_tail (k + 1)
    simpa [WT_succ, show k + 1 + 3 = k + 4 by omega] using this
  have hmono : ∀ i j, i < j → j ≤ k + 4 → a i < a j := by
    have hstep : ∀ i < k + 4, a i < a (i + 1) := by
      intro i _
      rcases i with _ | _ | _ | t
      · simpa [a] using add_lt_add_right eps0_mul_omega_pos (LT k)
      · simp only [a]
        exact add_lt_add_right (lt_add_one (eps0 * ω)) (LT k)
      · simp only [a, Nat.reduceEqDiff, ↓reduceIte, Nat.sub_self, delta_zero]
        exact add_lt_add_right (by rw [add_two_eq]; exact lt_add_one _) (LT k)
      · simp only [a, Nat.add_eq_zero_iff, and_false, ↓reduceIte, Nat.reduceEqDiff]
        rw [show t + 3 - 3 = t by omega, show t + 3 + 1 - 3 = t + 1 by omega]
        exact add_lt_add_right (delta_strictMono (Nat.lt_succ_self t)) (LT k)
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases (Nat.lt_succ_iff.mp hij).eq_or_lt with rfl | hlt
      · exact hstep i (by omega)
      · exact (ih hlt (by omega)).trans (hstep j (by omega))
  let V : Finset O := (Finset.range (k + 5)).image a
  have ha_mem : ∀ i ≤ k + 4, a i ∈ V := fun i hi =>
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  refine ⟨V, ha0 ▸ ha_mem 0 (by omega), ha_top ▸ ha_mem (k + 4) le_rfl, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    have hi' : i ≤ k + 4 := by have := Finset.mem_range.mp hi; omega
    rcases hi'.eq_or_lt with rfl | hlt
    · rw [ha_top]
    · exact (hmono i (k + 4) hlt le_rfl).le.trans ha_top.le
  · intro g hg
    have hSC : ShiftChain (k + 1) (g ∘ a) := by
      refine ⟨fun i j hij hj => hg.mono _ (ha_mem i (by omega)) _ (ha_mem j hj) (hmono i j hij hj),
        ?_, ?_⟩
      · have hS : E 1 (fun s => if s = 0 then a 1 else a 2) (fun s => if s = 0 then a 2 else a 3) := by
          have := shiftRow_L hL
          exact this.congr
            (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [a])
            (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [a, delta_zero])
        exact (hg.keep 1 _ _ hS (fun s hs => by
          rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
          · exact ⟨ha_mem 1 (by omega), ha_mem 2 (by omega)⟩
          · exact ⟨ha_mem 2 (by omega), ha_mem 3 (by omega)⟩)).congr
            (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
            (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
      · have hR : Reach (a 0) (a (k + 4)) := ha0.symm ▸ ha_top.symm ▸ hReach
        exact (hg.keep 0 (fun _ => a 0) (fun _ => a (k + 4)) hR
          (fun _ _ => ⟨ha_mem 0 (by omega), ha_mem (k + 4) le_rfl⟩)).congr
            (fun _ _ => rfl) (fun _ _ => rfl)
    obtain ⟨hL_le, hW_le⟩ := shiftChain_step_lower hWk hIH hSC
    exact ⟨by simpa [Function.comp, ha_top] using hW_le, by simpa [Function.comp, ha0] using hL_le⟩

end ShiftChainTheory

/-!
## Section 4: General `E`-transfer `AgreeBelow A B R` and `reach_of_blocks`
-/

section TransferTheory

/-- `AgreeBelow A B R` states that the `E`-structure above `A` and above `B` agree strictly below
offset `R`, both for unpinned rows (`iff_E`) and for rows with fixed pins strictly below `A`/`B`
(`drop_eq_*` when the first entry `≥ A`/`B` equals `A`/`B`, and `drop_gt_*` when it is strictly
greater). -/
structure AgreeBelow (A B R : O) : Prop where
  iff_E : ∀ {m : ℕ} {a b : ℕ → O}, Shape m a b → 0 < b m → b m < R →
    (E m (fun s => A + a s) (fun s => A + b s) ↔ E m (fun s => B + a s) (fun s => B + b s))
  drop_eq_A : ∀ {n : ℕ} {u v : ℕ → O}, Shape n u v →
    ∀ {j : ℕ}, 0 < j → j < n →
    (∀ i < j, u i = v i ∧ v i < A) → u j = A → A < v n → v n < A + R →
    E n u v →
    E (n - j) (fun s => B + (u (j + s) - A)) (fun s => B + (v (j + s) - A))
  drop_gt_A : ∀ {n : ℕ} {u v : ℕ → O}, Shape n u v →
    ∀ {j : ℕ}, 0 < j → j < n →
    (∀ i < j, u i = v i ∧ v i < A) → A < u j → v n < A + R →
    E n u v → ∀ p₀ : O, p₀ < B →
    E (n - j + 1)
      (cons p₀ (fun s => B + (u (j + s) - A)))
      (cons p₀ (fun s => B + (v (j + s) - A)))
  drop_eq_B : ∀ {n : ℕ} {u v : ℕ → O}, Shape n u v →
    ∀ {j : ℕ}, 0 < j → j < n →
    (∀ i < j, u i = v i ∧ v i < B) → u j = B → B < v n → v n < B + R →
    E n u v →
    E (n - j) (fun s => A + (u (j + s) - B)) (fun s => A + (v (j + s) - B))
  drop_gt_B : ∀ {n : ℕ} {u v : ℕ → O}, Shape n u v →
    ∀ {j : ℕ}, 0 < j → j < n →
    (∀ i < j, u i = v i ∧ v i < B) → B < u j → v n < B + R →
    E n u v → ∀ p₀ : O, p₀ < A →
    E (n - j + 1)
      (cons p₀ (fun s => A + (u (j + s) - B)))
      (cons p₀ (fun s => A + (v (j + s) - B)))

lemma AgreeBelow.symm {A B R : O} (h : AgreeBelow A B R) : AgreeBelow B A R where
  iff_E hsh hpos hlt := (h.iff_E hsh hpos hlt).symm
  drop_eq_A := h.drop_eq_B
  drop_gt_A := h.drop_gt_B
  drop_eq_B := h.drop_eq_A
  drop_gt_B := h.drop_gt_A

/-- Base case: any two `ClosedUnderD` limits `A, B` satisfy `AgreeBelow A B D`. -/
theorem agreeBelow_base {A B : O} (hA : ClosedUnderD A) (hB : ClosedUnderD B) :
    AgreeBelow A B D where
  iff_E := by
    intro m a b hsh hpos hlt
    have hle : b m ≤ eps0 * ω + 2 := Order.le_of_lt_add_one (D_eq ▸ hlt)
    exact (E_L_iff_eps0 hA hsh hpos hle).trans (E_L_iff_eps0 hB hsh hpos hle).symm
  drop_eq_A := by
    intro n u v hsh j hj_pos hj_lt hmin huj hvn_gt hvn_lt hE
    have hsub_pos : 0 < v n - A := ord_sub_pos hvn_gt
    have hsub_le : v n - A ≤ eps0 * ω + 2 := by
      have : v n - A < D := by
        rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact hvn_lt
      exact Order.le_of_lt_add_one (D_eq ▸ this)
    have hvn_le_top : v n ≤ A + (eps0 * ω + 2) := by
      rw [← Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact add_le_add_right hsub_le A
    have hE_eps := E_L_drop_pin hA hsh hj_pos hj_lt hmin huj.ge hvn_gt hvn_le_top hE
    have hge : ∀ s ≤ n - j, A ≤ u (j + s) ∧ A ≤ v (j + s) := fun s hs => by
      have hu : A ≤ u (j + s) := by
        rcases (Nat.zero_le s).eq_or_lt with h0 | hpos
        · simp [← h0, huj]
        · exact huj.ge.trans (hsh.left j (j + s) (by omega) (by omega)).le
      exact ⟨hu, hu.trans (hsh.le (j + s) (by omega))⟩
    have hsh' : Shape (n - j) (fun s => u (j + s) - A) (fun s => v (j + s) - A) :=
      ⟨fun s t hst ht => by
         rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le (hge s (hst.le.trans ht)).1,
           Ordinal.add_sub_cancel_of_le (hge t ht).1]; exact hsh.left (j + s) (j + t) (by omega) (by omega),
       fun s t hst ht => by
         rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le (hge s (hst.le.trans ht)).2,
           Ordinal.add_sub_cancel_of_le (hge t ht).2]; exact hsh.right (j + s) (j + t) (by omega) (by omega),
       fun s hs => by
         rw [← add_le_add_iff_left A, Ordinal.add_sub_cancel_of_le (hge s hs).1,
           Ordinal.add_sub_cancel_of_le (hge s hs).2]; exact hsh.le (j + s) (by omega)⟩
    have hb_eq : v (j + (n - j)) - A = v n - A := by rw [show j + (n - j) = n by omega]
    exact (E_L_iff_eps0 hB hsh' (hb_eq.symm ▸ hsub_pos) (hb_eq.symm ▸ hsub_le)).mpr hE_eps
  drop_gt_A := by
    intro n u v hsh j hj_pos hj_lt hmin huj hvn_lt hE p₀ hp₀
    have hvn_gt : A < v n := huj.trans ((hsh.left j n hj_lt le_rfl).trans_le (hsh.le n le_rfl))
    have hsub_pos : 0 < v n - A := ord_sub_pos hvn_gt
    have hsub_le : v n - A ≤ eps0 * ω + 2 := by
      have : v n - A < D := by
        rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact hvn_lt
      exact Order.le_of_lt_add_one (D_eq ▸ this)
    have hvn_le_top : v n ≤ A + (eps0 * ω + 2) := by
      rw [← Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact add_le_add_right hsub_le A
    have hE_eps := E_L_drop_pin hA hsh hj_pos hj_lt hmin huj.le hvn_gt hvn_le_top hE
    have hge : ∀ s ≤ n - j, A < u (j + s) ∧ A < v (j + s) := fun s hs => by
      have hu : A < u (j + s) := by
        rcases (Nat.zero_le s).eq_or_lt with h0 | hpos
        · simpa [← h0] using huj
        · exact huj.trans (hsh.left j (j + s) (by omega) (by omega))
      exact ⟨hu, hu.trans_le (hsh.le (j + s) (by omega))⟩
    have hsh' : Shape (n - j) (fun s => u (j + s) - A) (fun s => v (j + s) - A) :=
      ⟨fun s t hst ht => by
         rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le (hge s (hst.le.trans ht)).1.le,
           Ordinal.add_sub_cancel_of_le (hge t ht).1.le]; exact hsh.left (j + s) (j + t) (by omega) (by omega),
       fun s t hst ht => by
         rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le (hge s (hst.le.trans ht)).2.le,
           Ordinal.add_sub_cancel_of_le (hge t ht).2.le]; exact hsh.right (j + s) (j + t) (by omega) (by omega),
       fun s hs => by
         rw [← add_le_add_iff_left A, Ordinal.add_sub_cancel_of_le (hge s hs).1.le,
           Ordinal.add_sub_cancel_of_le (hge s hs).2.le]; exact hsh.le (j + s) (by omega)⟩
    have hb_eq : v (j + (n - j)) - A = v n - A := by rw [show j + (n - j) = n by omega]
    have hE_B := (E_L_iff_eps0 hB hsh' (hb_eq.symm ▸ hsub_pos) (hb_eq.symm ▸ hsub_le)).mpr hE_eps
    have hsh_cons : Shape (n - j + 1)
        (cons p₀ (fun s => B + (u (j + s) - A)))
        (cons p₀ (fun s => B + (v (j + s) - A))) :=
      ⟨fun s t hst ht => by
         cases s with
         | zero =>
           cases t with
           | zero => omega
           | succ t' => simpa [cons] using hp₀.trans_le le_self_add
         | succ s' =>
           cases t with
           | zero => omega
           | succ t' => simpa [cons] using add_lt_add_right (hsh'.left s' t' (by omega) (by omega)) B,
       fun s t hst ht => by
         cases s with
         | zero =>
           cases t with
           | zero => omega
           | succ t' => simpa [cons] using hp₀.trans_le le_self_add
         | succ s' =>
           cases t with
           | zero => omega
           | succ t' => simpa [cons] using add_lt_add_right (hsh'.right s' t' (by omega) (by omega)) B,
       fun s hs => by
         cases s with
         | zero => simp [cons]
         | succ s' => simpa [cons] using add_le_add_right (hsh'.le s' (by omega)) B⟩
    exact E_params_prefix 1 (n - j + 1) _ _ hsh_cons (by omega)
      (fun i hi => by
        obtain rfl : i = 0 := by omega
        rfl)
      (by
        rw [Nat.add_sub_cancel]
        exact hE_B.congr
          (fun s hs => by simp [cons, show 1 + s = s + 1 by omega])
          (fun s hs => by simp [cons, show 1 + s = s + 1 by omega]))
  drop_eq_B := by
    intro n u v hsh j hj_pos hj_lt hmin huj hvn_gt hvn_lt hE
    have hsub_pos : 0 < v n - B := ord_sub_pos hvn_gt
    have hsub_le : v n - B ≤ eps0 * ω + 2 := by
      have : v n - B < D := by
        rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact hvn_lt
      exact Order.le_of_lt_add_one (D_eq ▸ this)
    have hvn_le_top : v n ≤ B + (eps0 * ω + 2) := by
      rw [← Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact add_le_add_right hsub_le B
    have hE_eps := E_L_drop_pin hB hsh hj_pos hj_lt hmin huj.ge hvn_gt hvn_le_top hE
    have hge : ∀ s ≤ n - j, B ≤ u (j + s) ∧ B ≤ v (j + s) := fun s hs => by
      have hu : B ≤ u (j + s) := by
        rcases (Nat.zero_le s).eq_or_lt with h0 | hpos
        · simp [← h0, huj]
        · exact huj.ge.trans (hsh.left j (j + s) (by omega) (by omega)).le
      exact ⟨hu, hu.trans (hsh.le (j + s) (by omega))⟩
    have hsh' : Shape (n - j) (fun s => u (j + s) - B) (fun s => v (j + s) - B) :=
      ⟨fun s t hst ht => by
         rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le (hge s (hst.le.trans ht)).1,
           Ordinal.add_sub_cancel_of_le (hge t ht).1]; exact hsh.left (j + s) (j + t) (by omega) (by omega),
       fun s t hst ht => by
         rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le (hge s (hst.le.trans ht)).2,
           Ordinal.add_sub_cancel_of_le (hge t ht).2]; exact hsh.right (j + s) (j + t) (by omega) (by omega),
       fun s hs => by
         rw [← add_le_add_iff_left B, Ordinal.add_sub_cancel_of_le (hge s hs).1,
           Ordinal.add_sub_cancel_of_le (hge s hs).2]; exact hsh.le (j + s) (by omega)⟩
    have hb_eq : v (j + (n - j)) - B = v n - B := by rw [show j + (n - j) = n by omega]
    exact (E_L_iff_eps0 hA hsh' (hb_eq.symm ▸ hsub_pos) (hb_eq.symm ▸ hsub_le)).mpr hE_eps
  drop_gt_B := by
    intro n u v hsh j hj_pos hj_lt hmin huj hvn_lt hE p₀ hp₀
    have hvn_gt : B < v n := huj.trans ((hsh.left j n hj_lt le_rfl).trans_le (hsh.le n le_rfl))
    have hsub_pos : 0 < v n - B := ord_sub_pos hvn_gt
    have hsub_le : v n - B ≤ eps0 * ω + 2 := by
      have : v n - B < D := by
        rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact hvn_lt
      exact Order.le_of_lt_add_one (D_eq ▸ this)
    have hvn_le_top : v n ≤ B + (eps0 * ω + 2) := by
      rw [← Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact add_le_add_right hsub_le B
    have hE_eps := E_L_drop_pin hB hsh hj_pos hj_lt hmin huj.le hvn_gt hvn_le_top hE
    have hge : ∀ s ≤ n - j, B < u (j + s) ∧ B < v (j + s) := fun s hs => by
      have hu : B < u (j + s) := by
        rcases (Nat.zero_le s).eq_or_lt with h0 | hpos
        · simpa [← h0] using huj
        · exact huj.trans (hsh.left j (j + s) (by omega) (by omega))
      exact ⟨hu, hu.trans_le (hsh.le (j + s) (by omega))⟩
    have hsh' : Shape (n - j) (fun s => u (j + s) - B) (fun s => v (j + s) - B) :=
      ⟨fun s t hst ht => by
         rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le (hge s (hst.le.trans ht)).1.le,
           Ordinal.add_sub_cancel_of_le (hge t ht).1.le]; exact hsh.left (j + s) (j + t) (by omega) (by omega),
       fun s t hst ht => by
         rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le (hge s (hst.le.trans ht)).2.le,
           Ordinal.add_sub_cancel_of_le (hge t ht).2.le]; exact hsh.right (j + s) (j + t) (by omega) (by omega),
       fun s hs => by
         rw [← add_le_add_iff_left B, Ordinal.add_sub_cancel_of_le (hge s hs).1.le,
           Ordinal.add_sub_cancel_of_le (hge s hs).2.le]; exact hsh.le (j + s) (by omega)⟩
    have hb_eq : v (j + (n - j)) - B = v n - B := by rw [show j + (n - j) = n by omega]
    have hE_A := (E_L_iff_eps0 hA hsh' (hb_eq.symm ▸ hsub_pos) (hb_eq.symm ▸ hsub_le)).mpr hE_eps
    have hsh_cons : Shape (n - j + 1)
        (cons p₀ (fun s => A + (u (j + s) - B)))
        (cons p₀ (fun s => A + (v (j + s) - B))) :=
      ⟨fun s t hst ht => by
         cases s with
         | zero =>
           cases t with
           | zero => omega
           | succ t' => simpa [cons] using hp₀.trans_le le_self_add
         | succ s' =>
           cases t with
           | zero => omega
           | succ t' => simpa [cons] using add_lt_add_right (hsh'.left s' t' (by omega) (by omega)) A,
       fun s t hst ht => by
         cases s with
         | zero =>
           cases t with
           | zero => omega
           | succ t' => simpa [cons] using hp₀.trans_le le_self_add
         | succ s' =>
           cases t with
           | zero => omega
           | succ t' => simpa [cons] using add_lt_add_right (hsh'.right s' t' (by omega) (by omega)) A,
       fun s hs => by
         cases s with
         | zero => simp [cons]
         | succ s' => simpa [cons] using add_le_add_right (hsh'.le s' (by omega)) A⟩
    exact E_params_prefix 1 (n - j + 1) _ _ hsh_cons (by omega)
      (fun i hi => by
        obtain rfl : i = 0 := by omega
        rfl)
      (by
        rw [Nat.add_sub_cancel]
        exact hE_A.congr
          (fun s hs => by simp [cons, show 1 + s = s + 1 by omega])
          (fun s hs => by simp [cons, show 1 + s = s + 1 by omega]))

/-- Shared `keep` engine: given `AgreeBelow A B R` and a response `f'` on `F_lift` (at `A`) with
`f' 0 = 0`, `A ≤ f' A`, and `f' z < A + R`, the induced map
`h z = if z ≤ B then z else B + (f' (A + (z - B)) - A)` preserves every `E`-row inside `G ⊆ [0, B + R)`. -/
private lemma keep_A_to_B {A B R : O} (hA : ClosedUnderD A) (hB : ClosedUnderD B)
    (hRB : Reach B (B + R)) (hAg : AgreeBelow A B R)
    {G F_lift : Finset O} {f' : O → O}
    (hlow : ∀ z ∈ G, z < B + R)
    (h0_mem : 0 ∈ F_lift) (hA_mem : A ∈ F_lift)
    (h_sub : ∀ z ∈ G, B < z → A + (z - B) ∈ F_lift)
    (hf'0 : f' 0 = 0) (hf'A : A ≤ f' A)
    (hf'_mono : ∀ z ∈ F_lift, ∀ w ∈ F_lift, z < w → f' z < f' w)
    (hf'_bound : ∀ z ∈ F_lift, f' z < A + R)
    (hf'_keep : ∀ k p q, E k p q → (∀ i ≤ k, p i ∈ F_lift ∧ q i ∈ F_lift) → E k (f' ∘ p) (f' ∘ q)) :
    let h : O → O := fun z => if z ≤ B then z else B + (f' (A + (z - B)) - A)
    ∀ r u v, E r u v → (∀ i ≤ r, u i ∈ G ∧ v i ∈ G) → E r (h ∘ u) (h ∘ v) := by
  classical
  intro h r u v hE inG
  have hh_mono : ∀ z ∈ G, ∀ w ∈ G, z < w → h z < h w := fun z hz w hw hzw => by
    dsimp only [h]
    by_cases hzl : z ≤ B
    · rw [if_pos hzl]
      by_cases hwl : w ≤ B
      · rw [if_pos hwl]; exact hzw
      · rw [if_neg hwl]
        have hw_gt := not_le.mp hwl
        have hflt : A < f' (A + (w - B)) :=
          hf'A.trans_lt (hf'_mono A hA_mem _ (h_sub w hw hw_gt)
            (by simpa using add_lt_add_right (ord_sub_pos hw_gt) A))
        exact hzl.trans_lt (by simpa using add_lt_add_right (ord_sub_pos hflt) B)
    · have hz_gt := not_le.mp hzl
      have hw_gt := hz_gt.trans hzw
      rw [if_neg hzl, if_neg (not_le_of_gt hw_gt)]
      have hsub_lt : z - B < w - B := by
        rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le hz_gt.le,
          Ordinal.add_sub_cancel_of_le hw_gt.le]; exact hzw
      have hflt := hf'_mono _ (h_sub z hz hz_gt) _ (h_sub w hw hw_gt) (add_lt_add_right hsub_lt A)
      have hge_z : A ≤ f' (A + (z - B)) :=
        hf'A.trans (hf'_mono A hA_mem _ (h_sub z hz hz_gt)
          (by simpa using add_lt_add_right (ord_sub_pos hz_gt) A)).le
      have hsub2 : f' (A + (z - B)) - A < f' (A + (w - B)) - A := by
        rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le hge_z,
          Ordinal.add_sub_cancel_of_le (hge_z.trans hflt.le)]; exact hflt
      exact add_lt_add_right hsub2 B
  have hsh_h : Shape r (h ∘ u) (h ∘ v) := shape_map hh_mono hE.shape inG
  rcases lt_trichotomy (v r) B with hvr_lt | hvr_eq | hvr_gt
  · have hle_all : ∀ i ≤ r, u i ≤ B ∧ v i ≤ B := fun i hi => by
      have hvi : v i ≤ B := by
        rcases hi.eq_or_lt with rfl | hlt
        · exact hvr_lt.le
        · exact (hE.shape.right i r hlt le_rfl).le.trans hvr_lt.le
      exact ⟨(hE.shape.le i hi).trans hvi, hvi⟩
    exact hE.congr (fun i hi => (if_pos (hle_all i hi).1).symm)
      (fun i hi => (if_pos (hle_all i hi).2).symm)
  · have heq := row_eq_at_limit_of_walls hB.walls_cofinal hE hvr_eq
    exact (E.refl hsh_h.left).congr (fun _ _ => rfl) (fun i hi => congrArg h (heq i hi))
  · have hvr_lt_R : v r < B + R := hlow (v r) (inG r le_rfl).2
    have hvr_sub_pos : 0 < v r - B := ord_sub_pos hvr_gt
    have hvr_sub_lt : v r - B < R := by
      rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le hvr_gt.le]; exact hvr_lt_R
    have hhv_gt : B < h (v r) := by
      dsimp only [h]; rw [if_neg (not_le_of_gt hvr_gt)]
      have hflt : A < f' (A + (v r - B)) :=
        hf'A.trans_lt (hf'_mono A hA_mem _ (h_sub (v r) (inG r le_rfl).2 hvr_gt)
          (by simpa using add_lt_add_right hvr_sub_pos A))
      simpa using add_lt_add_right (ord_sub_pos hflt) B
    have hhv_lt_R : h (v r) < B + R := by
      dsimp only [h]; rw [if_neg (not_le_of_gt hvr_gt)]
      have hfb := hf'_bound _ (h_sub (v r) (inG r le_rfl).2 hvr_gt)
      have hge : A ≤ f' (A + (v r - B)) :=
        hf'A.trans (hf'_mono A hA_mem _ (h_sub (v r) (inG r le_rfl).2 hvr_gt)
          (by simpa using add_lt_add_right hvr_sub_pos A)).le
      have hsub_lt : f' (A + (v r - B)) - A < R := by
        rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le hge]; exact hfb
      exact add_lt_add_right hsub_lt B
    have hreach_hv : Reach B (h (v r)) := Reach.lower hRB hhv_gt.le hhv_lt_R.le
    have hur_ge : B ≤ u r := by
      by_contra! hlt
      obtain ⟨w, uw, wl, W⟩ := hB.walls_cofinal (u r) hlt
      exact (W.split hE (wl.trans hvr_gt)).1.not_ge uw
    have hex : ∃ j0, j0 ≤ r ∧ B ≤ u j0 := ⟨r, le_rfl, hur_ge⟩
    set j0 := Nat.find hex
    have hj0_spec : j0 ≤ r ∧ B ≤ u j0 := Nat.find_spec hex
    have hj0_min : ∀ i < j0, u i = v i ∧ v i < B := fun i hi => by
      have hui_lt : u i < B := by
        by_contra! hge; exact Nat.find_min hex hi ⟨hi.le.trans hj0_spec.1, hge⟩
      obtain ⟨w, uw, wl, W⟩ := hB.walls_cofinal (u i) hui_lt
      have heq := (W.split hE (wl.trans hvr_gt)).2 i (hi.le.trans hj0_spec.1) uw
      exact ⟨heq, heq ▸ hui_lt⟩
    rcases hj0_spec.2.lt_or_eq with huj0_gt | huj0_eq
    · -- `B < u j0`
      rcases (Nat.zero_le j0).eq_or_lt with hj0_zero | hj0_pos
      · -- `j0 = 0`, `B < u 0`
        have hgt_all : ∀ s ≤ r, B < u s ∧ B < v s := fun s hs => by
          have hus : B < u s := by
            rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
            · simpa [← h0', ← hj0_zero] using huj0_gt
            · exact (hj0_zero ▸ huj0_gt).trans (hE.shape.left 0 s hpos hs)
          exact ⟨hus, hus.trans_le (hE.shape.le s hs)⟩
        let a' : ℕ → O := fun s => u s - B
        let b' : ℕ → O := fun s => v s - B
        have hsh' : Shape r a' b' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le (hgt_all s (hst.le.trans ht)).1.le,
               Ordinal.add_sub_cancel_of_le (hgt_all t ht).1.le]; exact hE.shape.left s t hst ht,
           fun s t hst ht => by
             rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le (hgt_all s (hst.le.trans ht)).2.le,
               Ordinal.add_sub_cancel_of_le (hgt_all t ht).2.le]; exact hE.shape.right s t hst ht,
           fun s hs => by
             rw [← add_le_add_iff_left B, Ordinal.add_sub_cancel_of_le (hgt_all s hs).1.le,
               Ordinal.add_sub_cancel_of_le (hgt_all s hs).2.le]; exact hE.shape.le s hs⟩
        have hE_B : E r (fun s => B + a' s) (fun s => B + b' s) :=
          hE.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hgt_all s hs).1.le).symm)
            (fun s hs => (Ordinal.add_sub_cancel_of_le (hgt_all s hs).2.le).symm)
        have hE_A := (hAg.iff_E hsh' hvr_sub_pos hvr_sub_lt).mpr hE_B
        have hE_fA := hf'_keep r (fun s => A + a' s) (fun s => A + b' s) hE_A (fun s hs =>
          ⟨h_sub (u s) (inG s hs).1 (hgt_all s hs).1, h_sub (v s) (inG s hs).2 (hgt_all s hs).2⟩)
        have hf_gt : ∀ s ≤ r, A < f' (A + a' s) ∧ A < f' (A + b' s) := fun s hs => by
          have ha : A < f' (A + a' s) :=
            hf'A.trans_lt (hf'_mono A hA_mem _ (h_sub (u s) (inG s hs).1 (hgt_all s hs).1)
              (by simpa using add_lt_add_right (ord_sub_pos (hgt_all s hs).1) A))
          exact ⟨ha, ha.trans_le (hE_fA.shape.le s hs)⟩
        let a'' : ℕ → O := fun s => f' (A + a' s) - A
        let b'' : ℕ → O := fun s => f' (A + b' s) - A
        have hsh'' : Shape r a'' b'' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le (hf_gt s (hst.le.trans ht)).1.le,
               Ordinal.add_sub_cancel_of_le (hf_gt t ht).1.le]; exact hE_fA.shape.left s t hst ht,
           fun s t hst ht => by
             rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le (hf_gt s (hst.le.trans ht)).2.le,
               Ordinal.add_sub_cancel_of_le (hf_gt t ht).2.le]; exact hE_fA.shape.right s t hst ht,
           fun s hs => by
             rw [← add_le_add_iff_left A, Ordinal.add_sub_cancel_of_le (hf_gt s hs).1.le,
               Ordinal.add_sub_cancel_of_le (hf_gt s hs).2.le]; exact hE_fA.shape.le s hs⟩
        have hb''_pos : 0 < b'' r := ord_sub_pos (hf_gt r le_rfl).2
        have hb''_lt : b'' r < R := by
          rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le (hf_gt r le_rfl).2.le]
          exact hf'_bound _ (h_sub (v r) (inG r le_rfl).2 hvr_gt)
        have hE_A2 : E r (fun s => A + a'' s) (fun s => A + b'' s) :=
          hE_fA.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hf_gt s hs).1.le).symm)
            (fun s hs => (Ordinal.add_sub_cancel_of_le (hf_gt s hs).2.le).symm)
        have hE_B2 := (hAg.iff_E hsh'' hb''_pos hb''_lt).mp hE_A2
        exact hE_B2.congr
          (fun s hs => by simp [Function.comp, h, not_le_of_gt (hgt_all s hs).1, a'', a'])
          (fun s hs => by simp [Function.comp, h, not_le_of_gt (hgt_all s hs).2, b'', b'])
      · rcases hj0_spec.1.eq_or_lt with hj0_eq | hj0_lt
        · -- `0 < j0 = r`, `B < u r`
          obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          have hvr'_lt : v r' < B := (hj0_min r' (by omega)).2
          have hur_gt : B < u (r' + 1) := by simpa [hj0_eq] using huj0_gt
          exact E_of_reach_between hsh_h
            (fun i hi => by simp [Function.comp, (hj0_min i (by omega)).1])
            (by simp [Function.comp, h, hvr'_lt.le, hvr'_lt])
            (by simp [Function.comp, h, not_le_of_gt hur_gt]) hreach_hv
        · -- `0 < j0 < r`, `B < u j0`
          have hgt_all : ∀ s ≤ r - j0, B < u (j0 + s) ∧ B < v (j0 + s) := fun s hs => by
            have hus : B < u (j0 + s) := by
              rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
              · simpa [← h0'] using huj0_gt
              · exact huj0_gt.trans (hE.shape.left j0 (j0 + s) (by omega) (by omega))
            exact ⟨hus, hus.trans_le (hE.shape.le (j0 + s) (by omega))⟩
          have hE_cons_A := hAg.drop_gt_B hE.shape hj0_pos hj0_lt hj0_min huj0_gt hvr_lt_R hE 0 hA.pos
          have hE_fA := hf'_keep (r - j0 + 1)
            (cons 0 (fun s => A + (u (j0 + s) - B)))
            (cons 0 (fun s => A + (v (j0 + s) - B))) hE_cons_A (fun s hs => by
              cases s with
              | zero => exact ⟨h0_mem, h0_mem⟩
              | succ s' =>
                exact ⟨h_sub _ (inG (j0 + s') (by omega)).1 (hgt_all s' (by omega)).1,
                  h_sub _ (inG (j0 + s') (by omega)).2 (hgt_all s' (by omega)).2⟩)
          have hf_gt : ∀ s ≤ r - j0, A < f' (A + (u (j0 + s) - B)) ∧ A < f' (A + (v (j0 + s) - B)) :=
            fun s hs => by
              have ha : A < f' (A + (u (j0 + s) - B)) :=
                hf'A.trans_lt (hf'_mono A hA_mem _ (h_sub _ (inG (j0 + s) (by omega)).1 (hgt_all s hs).1)
                  (by simpa using add_lt_add_right (ord_sub_pos (hgt_all s hs).1) A))
              have hle : f' (A + (u (j0 + s) - B)) ≤ f' (A + (v (j0 + s) - B)) := by
                have := hE_fA.shape.le (s + 1) (by omega)
                simpa [Function.comp, cons] using this
              exact ⟨ha, ha.trans_le hle⟩
          have hfv_lt : (f' ∘ cons 0 (fun s => A + (v (j0 + s) - B))) (r - j0 + 1) < A + R := by
            simp only [Function.comp, cons, show j0 + (r - j0) = r by omega]
            exact hf'_bound _ (h_sub (v r) (inG r le_rfl).2 hvr_gt)
          have hE_cons_B := hAg.drop_gt_A hE_fA.shape (j := 1) (by omega) (by omega)
            (fun i hi => by
              obtain rfl : i = 0 := by omega
              exact ⟨rfl, by simpa [Function.comp, cons, hf'0] using hA.pos⟩)
            (by simpa [Function.comp, cons] using (hf_gt 0 (Nat.zero_le _)).1)
            hfv_lt hE_fA (u (j0 - 1)) ((hj0_min (j0 - 1) (by omega)).1 ▸ (hj0_min (j0 - 1) (by omega)).2)
          have hlen : r - j0 + 1 - 1 + 1 = r - j0 + 1 := by omega
          rw [hlen] at hE_cons_B
          refine E_replace_fixed_prefix_with_lower (j := j0) (p := u (j0 - 1)) hsh_h hj0_pos hj0_lt.le
            (fun i hi => ?_) ?_
          · obtain ⟨heq, hlt⟩ := hj0_min i hi
            refine ⟨by simp [Function.comp, heq], ?_⟩
            have hui_le : u i ≤ B := heq.symm ▸ hlt.le
            simp only [Function.comp, h, ← heq, if_pos hui_le]
            have hle : i ≤ j0 - 1 := by omega
            rcases hle.eq_or_lt with rfl | hlt'
            · exact le_rfl
            · exact (hE.shape.left i (j0 - 1) hlt' (by omega)).le
          · exact hE_cons_B.congr
              (fun s hs => by
                cases s with
                | zero => simp [cons]
                | succ s' =>
                  have heq_idx : 1 + s' = s' + 1 := by omega
                  simp [cons, Function.comp, heq_idx, h, not_le_of_gt (hgt_all s' (by omega)).1])
              (fun s hs => by
                cases s with
                | zero => simp [cons]
                | succ s' =>
                  have heq_idx : 1 + s' = s' + 1 := by omega
                  simp [cons, Function.comp, heq_idx, h, not_le_of_gt (hgt_all s' (by omega)).2])
    · -- `u j0 = B`
      rcases hj0_spec.1.eq_or_lt with hj0_eq | hj0_lt
      · -- `j0 = r`, `u r = B`
        have hur_eq : u r = B := (hj0_eq ▸ huj0_eq).symm
        cases r with
        | zero =>
          exact hreach_hv.congr
            (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp [Function.comp, h, hur_eq])
            (fun i hi => by obtain rfl := Nat.le_zero.mp hi; rfl)
        | succ r' =>
          have hvr'_lt : v r' < B := (hj0_min r' (by omega)).2
          exact E_of_reach_between hsh_h
            (fun i hi => by simp [Function.comp, (hj0_min i (by omega)).1])
            (by simp [Function.comp, h, hvr'_lt.le, hvr'_lt])
            (by simp [Function.comp, h, hur_eq]) hreach_hv
      · -- `j0 < r`, `u j0 = B`: by `no_move_across_L_of_reach`, `v j0 = B`!
        have hvj0_eq : v j0 = B := by
          have heq := no_move_across_L_of_reach hB hRB hE hvr_gt hj0_lt huj0_eq.ge
            (hlow (v j0) (inG j0 hj0_lt.le).2).le
          exact heq.symm.trans huj0_eq.symm
        have hge_tail : ∀ s ≤ r - j0, B ≤ u (j0 + s) ∧ B ≤ v (j0 + s) := fun s hs => by
          have hus : B ≤ u (j0 + s) := by
            rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
            · simpa [← h0'] using huj0_eq.le
            · exact huj0_eq.le.trans (hE.shape.left j0 (j0 + s) (by omega) (by omega)).le
          exact ⟨hus, hus.trans (hE.shape.le (j0 + s) (by omega))⟩
        have hgt_tail_pos : ∀ s ≤ r - j0, 0 < s → B < u (j0 + s) ∧ B < v (j0 + s) := fun s hs hspos => by
          have hus : B < u (j0 + s) := huj0_eq.le.trans_lt (hE.shape.left j0 (j0 + s) (by omega) (by omega))
          exact ⟨hus, hus.trans_le (hE.shape.le (j0 + s) (by omega))⟩
        let a' : ℕ → O := fun s => u (j0 + s) - B
        let b' : ℕ → O := fun s => v (j0 + s) - B
        have ha'0 : a' 0 = 0 := by simp [a', ← huj0_eq]
        have hb'0 : b' 0 = 0 := by simp [b', hvj0_eq]
        have hsh' : Shape (r - j0) a' b' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le (hge_tail s (hst.le.trans ht)).1,
               Ordinal.add_sub_cancel_of_le (hge_tail t ht).1]; exact hE.shape.left (j0 + s) (j0 + t) (by omega) (by omega),
           fun s t hst ht => by
             rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le (hge_tail s (hst.le.trans ht)).2,
               Ordinal.add_sub_cancel_of_le (hge_tail t ht).2]; exact hE.shape.right (j0 + s) (j0 + t) (by omega) (by omega),
           fun s hs => by
             rw [← add_le_add_iff_left B, Ordinal.add_sub_cancel_of_le (hge_tail s hs).1,
               Ordinal.add_sub_cancel_of_le (hge_tail s hs).2]; exact hE.shape.le (j0 + s) (by omega)⟩
        have hb'_top_eq : b' (r - j0) = v r - B := by dsimp only [b']; rw [show j0 + (r - j0) = r by omega]
        have hE_A : E (r - j0) (fun s => A + a' s) (fun s => A + b' s) := by
          rcases (Nat.zero_le j0).eq_or_lt with hj0_zero | hj0_pos
          · have h0 : j0 = 0 := hj0_zero.symm
            have hE_B : E (r - j0) (fun s => B + a' s) (fun s => B + b' s) := by
              rw [show r - j0 = r by omega]
              exact hE.congr
                (fun s hs => by
                  dsimp only [a']; rw [h0, Nat.zero_add]
                  exact (Ordinal.add_sub_cancel_of_le (by simpa [h0] using (hge_tail s (by omega)).1)).symm)
                (fun s hs => by
                  dsimp only [b']; rw [h0, Nat.zero_add]
                  exact (Ordinal.add_sub_cancel_of_le (by simpa [h0] using (hge_tail s (by omega)).2)).symm)
            exact (hAg.iff_E hsh' (hb'_top_eq ▸ hvr_sub_pos) (hb'_top_eq ▸ hvr_sub_lt)).mpr hE_B
          · exact hAg.drop_eq_B hE.shape hj0_pos hj0_lt hj0_min huj0_eq.symm hvr_gt hvr_lt_R hE
        have hE_fA := hf'_keep (r - j0) (fun s => A + a' s) (fun s => A + b' s) hE_A (fun s hs => by
          rcases (Nat.zero_le s).eq_or_lt with h0' | hspos
          · subst h0'; simp [ha'0, hb'0, hA_mem]
          · exact ⟨h_sub (u (j0 + s)) (inG (j0 + s) (by omega)).1 (hgt_tail_pos s hs hspos).1,
              h_sub (v (j0 + s)) (inG (j0 + s) (by omega)).2 (hgt_tail_pos s hs hspos).2⟩)
        have hf_ge : ∀ s ≤ r - j0, A ≤ f' (A + a' s) ∧ A ≤ f' (A + b' s) := fun s hs => by
          have ha : A ≤ f' (A + a' s) := by
            rcases (Nat.zero_le s).eq_or_lt with h0' | hspos
            · subst h0'; simpa [ha'0] using hf'A
            · exact hf'A.trans (hf'_mono A hA_mem _
                (h_sub (u (j0 + s)) (inG (j0 + s) (by omega)).1 (hgt_tail_pos s hs hspos).1)
                (by simpa using add_lt_add_right (ord_sub_pos (hgt_tail_pos s hs hspos).1) A)).le
          exact ⟨ha, ha.trans (hE_fA.shape.le s hs)⟩
        let a'' : ℕ → O := fun s => f' (A + a' s) - A
        let b'' : ℕ → O := fun s => f' (A + b' s) - A
        have hsh'' : Shape (r - j0) a'' b'' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le (hf_ge s (hst.le.trans ht)).1,
               Ordinal.add_sub_cancel_of_le (hf_ge t ht).1]; exact hE_fA.shape.left s t hst ht,
           fun s t hst ht => by
             rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le (hf_ge s (hst.le.trans ht)).2,
               Ordinal.add_sub_cancel_of_le (hf_ge t ht).2]; exact hE_fA.shape.right s t hst ht,
           fun s hs => by
             rw [← add_le_add_iff_left A, Ordinal.add_sub_cancel_of_le (hf_ge s hs).1,
               Ordinal.add_sub_cancel_of_le (hf_ge s hs).2]; exact hE_fA.shape.le s hs⟩
        have hb''_eq_hv : b'' (r - j0) = h (v r) - B := by
          dsimp only [b'', b', h]; rw [show j0 + (r - j0) = r by omega, if_neg (not_le_of_gt hvr_gt), Ordinal.add_sub_cancel]
        have hb''_pos : 0 < b'' (r - j0) := hb''_eq_hv ▸ ord_sub_pos hhv_gt
        have hb''_lt : b'' (r - j0) < R := by
          rw [hb''_eq_hv, ← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le hhv_gt.le]; exact hhv_lt_R
        have hE_A2 : E (r - j0) (fun s => A + a'' s) (fun s => A + b'' s) :=
          hE_fA.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hf_ge s hs).1).symm)
            (fun s hs => (Ordinal.add_sub_cancel_of_le (hf_ge s hs).2).symm)
        have hE_B2 := (hAg.iff_E hsh'' hb''_pos hb''_lt).mp hE_A2
        refine E_replace_fixed_prefix_with_lower (j := j0 + 1) (p := B + (f' A - A)) hsh_h (by omega)
          hj0_lt (fun i hi => ?_) ?_
        · rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hlt | rfl
          · obtain ⟨heq, hlt_B⟩ := hj0_min i hlt
            exact ⟨by simp [Function.comp, heq], by simp [Function.comp, h, hlt_B.le]; exact hlt_B.le.trans le_self_add⟩
          · exact ⟨by simp [Function.comp, ← huj0_eq, hvj0_eq], by simp [Function.comp, h, hvj0_eq]⟩
        · have hlen : r - (j0 + 1) + 1 = r - j0 := by omega
          rw [hlen]
          exact hE_B2.congr
            (fun s hs => by
              cases s with
              | zero => simp [cons, a'', ha'0]
              | succ s' =>
                have hgt := (hgt_tail_pos (s' + 1) hs (Nat.succ_pos s')).1
                have heq_idx : j0 + 1 + s' = j0 + (s' + 1) := by omega
                simp [cons, Function.comp, heq_idx, h, not_le_of_gt hgt, a'', a'])
            (fun s hs => by
              cases s with
              | zero => simp [cons, b'', hb'0]
              | succ s' =>
                have hgt := (hgt_tail_pos (s' + 1) hs (Nat.succ_pos s')).2
                have heq_idx : j0 + 1 + s' = j0 + (s' + 1) := by omega
                simp [cons, Function.comp, heq_idx, h, not_le_of_gt hgt, b'', b'])

private lemma E_transfer_at_roof {A B R : O} (hA : ClosedUnderD A) (hB : ClosedUnderD B)
    (hRA : Reach A (A + R)) (hRB : Reach B (B + R)) (hR_pos : 0 < R) (hAg : AgreeBelow A B R)
    {m : ℕ} {a b : ℕ → O} (hsh : Shape m a b) (hbm : b m = R)
    (hE : E m (fun s => A + a s) (fun s => A + b s)) :
    E m (fun s => B + a s) (fun s => B + b s) := by
  by_cases h0 : m = 0 ∧ a 0 = 0
  · obtain ⟨rfl, ha0⟩ := h0
    exact hRB.congr
      (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp [ha0])
      (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp [hbm])
  · have hcase : 0 < a 0 ∨ (0 < m ∧ a 0 = 0 ∧ b 0 = 0) := by
      rcases (zero_le : (0 : O) ≤ a 0).eq_or_lt with ha0 | ha0_pos
      · right
        have hm_pos : 0 < m := by by_contra h; exact h0 ⟨by omega, ha0.symm⟩
        have hb0_eq : b 0 = 0 := by
          have heq := no_move_across_L_of_reach hA hRA hE
            (by simpa [hbm] using add_lt_add_right hR_pos A) hm_pos
            (by simp [← ha0]) (add_le_add_right (hbm ▸ (hsh.right 0 m hm_pos le_rfl).le) A)
          have : a 0 = b 0 := (add_right_inj A).mp heq
          exact this.symm.trans ha0.symm
        exact ⟨hm_pos, ha0.symm, hb0_eq⟩
      · exact Or.inl ha0_pos
    have hsh_B : Shape m (fun s => B + a s) (fun s => B + b s) :=
      ⟨fun i j hij hj => add_lt_add_right (hsh.left i j hij hj) B,
       fun i j hij hj => add_lt_add_right (hsh.right i j hij hj) B,
       fun i hi => add_le_add_right (hsh.le i hi) B⟩
    refine unfold_E.mpr ⟨hsh_B, fun G hlow => ?_⟩
    classical
    let F_lift : Finset O :=
      insert 0 (insert A ((G.filter (B < ·)).image (fun z => A + (z - B))))
    have h0_mem : 0 ∈ F_lift := Finset.mem_insert_self _ _
    have hA_mem : A ∈ F_lift := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have h_sub : ∀ z ∈ G, B < z → A + (z - B) ∈ F_lift := fun z hz hzl =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzl⟩, rfl⟩))
    have hlow_lift : ∀ z ∈ F_lift, z < A + b m := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hA.pos.trans_le le_self_add
      · rcases Finset.mem_insert.mp hz with hAeq | hz
        · rw [hAeq]; simpa [hbm] using add_lt_add_right hR_pos A
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hwG, hwl⟩ := Finset.mem_filter.mp hw
          have hlt : w - B < b m := by
            rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le hwl.le]; exact hlow w hwG
          exact add_lt_add_right hlt A
    obtain ⟨f', rf'⟩ := hE.respond F_lift hlow_lift
    have hf'0 : f' 0 = 0 := rf'.fix 0 h0_mem (hA.pos.trans_le le_self_add)
    have hf'A : f' A = A := by
      rcases hcase with ha0_pos | ⟨_, ha0, hb0⟩
      · exact rf'.fix A hA_mem (by simpa using add_lt_add_right ha0_pos A)
      · have hpin := rf'.pin 0 (Nat.zero_le m) (by simpa [hb0] using hA_mem)
        simpa [ha0, hb0] using hpin
    let h : O → O := fun z => if z ≤ B then z else B + (f' (A + (z - B)) - A)
    have hf'_bound : ∀ z ∈ F_lift, f' z < A + R := fun z hz =>
      (rf'.bound z hz).trans_le (add_le_add_right (hbm ▸ hsh.le m le_rfl) A)
    have hh_mono : ∀ z ∈ G, ∀ w ∈ G, z < w → h z < h w := fun z hz w hw hzw => by
      dsimp only [h]
      by_cases hzl : z ≤ B
      · rw [if_pos hzl]
        by_cases hwl : w ≤ B
        · rw [if_pos hwl]; exact hzw
        · rw [if_neg hwl]
          have hw_gt := not_le.mp hwl
          have hflt : A < f' (A + (w - B)) :=
            hf'A.ge.trans_lt (rf'.mono A hA_mem _ (h_sub w hw hw_gt)
              (by simpa using add_lt_add_right (ord_sub_pos hw_gt) A))
          exact hzl.trans_lt (by simpa using add_lt_add_right (ord_sub_pos hflt) B)
      · have hz_gt := not_le.mp hzl
        have hw_gt := hz_gt.trans hzw
        rw [if_neg hzl, if_neg (not_le_of_gt hw_gt)]
        have hsub_lt : z - B < w - B := by
          rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le hz_gt.le,
            Ordinal.add_sub_cancel_of_le hw_gt.le]; exact hzw
        have hflt := rf'.mono _ (h_sub z hz hz_gt) _ (h_sub w hw hw_gt) (add_lt_add_right hsub_lt A)
        have hge_z : A ≤ f' (A + (z - B)) :=
          hf'A.ge.trans (rf'.mono A hA_mem _ (h_sub z hz hz_gt)
            (by simpa using add_lt_add_right (ord_sub_pos hz_gt) A)).le
        have hsub2 : f' (A + (z - B)) - A < f' (A + (w - B)) - A := by
          rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le hge_z,
            Ordinal.add_sub_cancel_of_le (hge_z.trans hflt.le)]; exact hflt
        exact add_lt_add_right hsub2 B
    refine ⟨h, hh_mono, ?_, ?_, ?_,
      keep_A_to_B hA hB hRB hAg (fun z hz => hbm ▸ hlow z hz) h0_mem hA_mem h_sub hf'0 hf'A.ge
        rf'.mono hf'_bound rf'.keep⟩
    · intro z hz hz_lt
      dsimp only [h]
      by_cases hzl : z ≤ B
      · exact if_pos hzl
      · rw [if_neg hzl]
        have hz_gt := not_le.mp hzl
        have hlt_a0 : A + (z - B) < A + a 0 := by
          apply add_lt_add_right
          rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le hz_gt.le]; exact hz_lt
        rw [rf'.fix _ (h_sub z hz hz_gt) hlt_a0, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel_of_le hz_gt.le]
    · intro i hi hmem
      dsimp only [h]
      rcases (zero_le : (0 : O) ≤ b i).eq_or_lt with hbi | hbi_pos
      · have hai : a i = 0 := le_antisymm ((hsh.le i hi).trans hbi.symm.le) zero_le
        simp [← hbi, hai]
      · have hgt : B < B + b i := by simpa using add_lt_add_right hbi_pos B
        rw [if_neg (not_le_of_gt hgt), Ordinal.add_sub_cancel]
        have hmem_lift : A + b i ∈ F_lift := by
          simpa [Ordinal.add_sub_cancel] using h_sub (B + b i) hmem hgt
        rw [rf'.pin i hi hmem_lift, Ordinal.add_sub_cancel]
    · intro z hz
      dsimp only [h]
      split_ifs with hzl
      · rcases hcase with ha0_pos | ⟨hm_pos, _, _⟩
        · have ham_pos : 0 < a m := by
            rcases (Nat.zero_le m).eq_or_lt with h0' | hm_pos
            · exact h0' ▸ ha0_pos
            · exact ha0_pos.trans (hsh.left 0 m hm_pos le_rfl)
          exact hzl.trans_lt (by simpa using add_lt_add_right ham_pos B)
        · have ham_pos : 0 < a m := (zero_le : (0 : O) ≤ a 0).trans_lt (hsh.left 0 m hm_pos le_rfl)
          exact hzl.trans_lt (by simpa using add_lt_add_right ham_pos B)
      · have hz_gt := not_le.mp hzl
        have hfb := rf'.bound _ (h_sub z hz hz_gt)
        have hge : A ≤ f' (A + (z - B)) :=
          hf'A.ge.trans (rf'.mono A hA_mem _ (h_sub z hz hz_gt)
            (by simpa using add_lt_add_right (ord_sub_pos hz_gt) A)).le
        have hsub_lt : f' (A + (z - B)) - A < a m := by
          rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le hge]; exact hfb
        exact add_lt_add_right hsub_lt B

private lemma E_drop_eq_at_roof {A B R : O} (hA : ClosedUnderD A) (hB : ClosedUnderD B)
    (hRA : Reach A (A + R)) (hRB : Reach B (B + R)) (hR_pos : 0 < R) (hAg : AgreeBelow A B R)
    {n : ℕ} {u v : ℕ → O} (hsh : Shape n u v) {j : ℕ} (hj_pos : 0 < j) (hj_lt : j < n)
    (hmin : ∀ i < j, u i = v i ∧ v i < A) (huj : u j = A) (hvn : v n = A + R) (hE : E n u v) :
    E (n - j) (fun s => B + (u (j + s) - A)) (fun s => B + (v (j + s) - A)) := by
  have hvn_gt : A < v n := by simpa [hvn] using add_lt_add_right hR_pos A
  have hvj : v j = A := by
    have heq := no_move_across_L_of_reach hA hRA hE hvn_gt hj_lt huj.le
      (hvn ▸ (hsh.right j n hj_lt le_rfl).le)
    exact heq.symm.trans huj
  let m : ℕ := n - j
  have hm_pos : 0 < m := by omega
  have hge_tail : ∀ s ≤ m, A ≤ u (j + s) ∧ A ≤ v (j + s) := fun s hs => by
    have hu : A ≤ u (j + s) := by
      rcases (Nat.zero_le s).eq_or_lt with h0 | hpos
      · simp [← h0, huj]
      · exact huj.ge.trans (hsh.left j (j + s) (by omega) (by omega)).le
    exact ⟨hu, hu.trans (hsh.le (j + s) (by omega))⟩
  let a : ℕ → O := fun s => u (j + s) - A
  let b : ℕ → O := fun s => v (j + s) - A
  have hsh_ab : Shape m a b :=
    ⟨fun s t hst ht => by
       rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le (hge_tail s (hst.le.trans ht)).1,
         Ordinal.add_sub_cancel_of_le (hge_tail t ht).1]; exact hsh.left (j + s) (j + t) (by omega) (by omega),
     fun s t hst ht => by
       rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le (hge_tail s (hst.le.trans ht)).2,
         Ordinal.add_sub_cancel_of_le (hge_tail t ht).2]; exact hsh.right (j + s) (j + t) (by omega) (by omega),
     fun s hs => by
       rw [← add_le_add_iff_left A, Ordinal.add_sub_cancel_of_le (hge_tail s hs).1,
         Ordinal.add_sub_cancel_of_le (hge_tail s hs).2]; exact hsh.le (j + s) (by omega)⟩
  have hbm : b m = R := by dsimp only [b, m]; rw [show j + (n - j) = n by omega, hvn, Ordinal.add_sub_cancel]
  have hsh_B : Shape m (fun s => B + a s) (fun s => B + b s) :=
    ⟨fun i j hij hj => add_lt_add_right (hsh_ab.left i j hij hj) B,
     fun i j hij hj => add_lt_add_right (hsh_ab.right i j hij hj) B,
     fun i hi => add_le_add_right (hsh_ab.le i hi) B⟩
  refine unfold_E.mpr ⟨hsh_B, fun G hlow => ?_⟩
  classical
  let F_lift : Finset O :=
    insert 0 (insert A ((G.filter (B < ·)).image (fun z => A + (z - B))))
  have h0_mem : 0 ∈ F_lift := Finset.mem_insert_self _ _
  have hA_mem : A ∈ F_lift := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h_sub : ∀ z ∈ G, B < z → A + (z - B) ∈ F_lift := fun z hz hzl =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzl⟩, rfl⟩))
  have hlow_lift : ∀ z ∈ F_lift, z < v n := fun z hz => by
    rw [hvn]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hA.pos.trans_le le_self_add
    · rcases Finset.mem_insert.mp hz with hAeq | hz
      · rw [hAeq]; simpa using add_lt_add_right hR_pos A
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hwG, hwl⟩ := Finset.mem_filter.mp hw
        have hlt : w - B < R := by
          rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le hwl.le]
          have h1 := hlow w hwG
          rwa [show j + (n - j) = n by omega, hvn, Ordinal.add_sub_cancel] at h1
        exact add_lt_add_right hlt A
  obtain ⟨f', rf'⟩ := hE.respond F_lift hlow_lift
  have hf'0 : f' 0 = 0 := by
    rcases (zero_le : (0 : O) ≤ u 0).eq_or_lt with hu0 | hu0_pos
    · have hv0 : v 0 = 0 := (hmin 0 hj_pos).1.symm.trans hu0.symm
      simpa [hv0, ← hu0] using rf'.pin 0 (Nat.zero_le n) (hv0.symm ▸ h0_mem)
    · exact rf'.fix 0 h0_mem hu0_pos
  have hf'A : f' A = A := by
    have hpin := rf'.pin j hj_lt.le (hvj.symm ▸ hA_mem)
    rwa [hvj, huj] at hpin
  let h : O → O := fun z => if z ≤ B then z else B + (f' (A + (z - B)) - A)
  have hf'_bound : ∀ z ∈ F_lift, f' z < A + R := fun z hz =>
    (rf'.bound z hz).trans_le (hvn ▸ hsh.le n le_rfl)
  have hh_mono : ∀ z ∈ G, ∀ w ∈ G, z < w → h z < h w := fun z hz w hw hzw => by
    dsimp only [h]
    by_cases hzl : z ≤ B
    · rw [if_pos hzl]
      by_cases hwl : w ≤ B
      · rw [if_pos hwl]; exact hzw
      · rw [if_neg hwl]
        have hw_gt := not_le.mp hwl
        have hflt : A < f' (A + (w - B)) :=
          hf'A.ge.trans_lt (rf'.mono A hA_mem _ (h_sub w hw hw_gt)
            (by simpa using add_lt_add_right (ord_sub_pos hw_gt) A))
        exact hzl.trans_lt (by simpa using add_lt_add_right (ord_sub_pos hflt) B)
    · have hz_gt := not_le.mp hzl
      have hw_gt := hz_gt.trans hzw
      rw [if_neg hzl, if_neg (not_le_of_gt hw_gt)]
      have hsub_lt : z - B < w - B := by
        rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le hz_gt.le,
          Ordinal.add_sub_cancel_of_le hw_gt.le]; exact hzw
      have hflt := rf'.mono _ (h_sub z hz hz_gt) _ (h_sub w hw hw_gt) (add_lt_add_right hsub_lt A)
      have hge_z : A ≤ f' (A + (z - B)) :=
        hf'A.ge.trans (rf'.mono A hA_mem _ (h_sub z hz hz_gt)
          (by simpa using add_lt_add_right (ord_sub_pos hz_gt) A)).le
      have hsub2 : f' (A + (z - B)) - A < f' (A + (w - B)) - A := by
        rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le hge_z,
          Ordinal.add_sub_cancel_of_le (hge_z.trans hflt.le)]; exact hflt
      exact add_lt_add_right hsub2 B
  refine ⟨h, hh_mono, ?_, ?_, ?_,
    keep_A_to_B hA hB hRB hAg
      (fun z hz => by
        have h1 := hlow z hz
        rwa [show j + (n - j) = n by omega, hvn, Ordinal.add_sub_cancel] at h1)
      h0_mem hA_mem h_sub hf'0 hf'A.ge rf'.mono hf'_bound rf'.keep⟩
  · intro z _ hz_lt
    simp only [huj, Ordinal.sub_self, add_zero] at hz_lt
    exact if_pos hz_lt.le
  · intro s hs hmem
    dsimp only [h]
    rcases (zero_le : (0 : O) ≤ b s).eq_or_lt with hbs | hbs_pos
    · have has : a s = 0 := le_antisymm ((hsh_ab.le s hs).trans hbs.symm.le) zero_le
      dsimp only [a, b] at hbs has
      simp [← hbs, has]
    · have hgt : B < B + b s := by simpa using add_lt_add_right hbs_pos B
      rw [if_neg (not_le_of_gt hgt), Ordinal.add_sub_cancel]
      have hv_eq : A + b s = v (j + s) := Ordinal.add_sub_cancel_of_le (hge_tail s hs).2
      have hu_eq : A + a s = u (j + s) := Ordinal.add_sub_cancel_of_le (hge_tail s hs).1
      have hmem_lift : v (j + s) ∈ F_lift := by
        rw [← hv_eq]; simpa [Ordinal.add_sub_cancel] using h_sub _ hmem hgt
      rw [hv_eq, rf'.pin (j + s) (by omega) hmem_lift, ← hu_eq, Ordinal.add_sub_cancel]
  · intro z hz
    dsimp only [h]
    split_ifs with hzl
    · have ham_pos : 0 < a m := (zero_le : (0 : O) ≤ a 0).trans_lt (hsh_ab.left 0 m hm_pos le_rfl)
      exact hzl.trans_lt (by simpa using add_lt_add_right ham_pos B)
    · have hz_gt := not_le.mp hzl
      have hfb := rf'.bound _ (h_sub z hz hz_gt)
      have hge : A ≤ f' (A + (z - B)) :=
        hf'A.ge.trans (rf'.mono A hA_mem _ (h_sub z hz hz_gt)
          (by simpa using add_lt_add_right (ord_sub_pos hz_gt) A)).le
      have hun_eq : A + a m = u n := by
        dsimp only [a, m]; rw [show j + (n - j) = n by omega]
        exact Ordinal.add_sub_cancel_of_le (by simpa [m, show j + (n - j) = n by omega] using (hge_tail m le_rfl).1)
      have hsub_lt : f' (A + (z - B)) - A < a m := by
        rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le hge, hun_eq]; exact hfb
      exact add_lt_add_right hsub_lt B

private lemma E_drop_gt_at_roof {A B R : O} (hA : ClosedUnderD A) (hB : ClosedUnderD B)
    (hRA : Reach A (A + R)) (hRB : Reach B (B + R)) (hR_pos : 0 < R) (hAg : AgreeBelow A B R)
    {n : ℕ} {u v : ℕ → O} (hsh : Shape n u v) {j : ℕ} (hj_pos : 0 < j) (hj_lt : j < n)
    (hmin : ∀ i < j, u i = v i ∧ v i < A) (huj : A < u j) (hvn : v n = A + R) (hE : E n u v)
    (p₀ : O) (hp₀ : p₀ < B) :
    E (n - j + 1)
      (cons p₀ (fun s => B + (u (j + s) - A)))
      (cons p₀ (fun s => B + (v (j + s) - A))) := by
  let m : ℕ := n - j
  have hm_pos : 0 < m := by omega
  have hge_tail : ∀ s ≤ m, A < u (j + s) ∧ A < v (j + s) := fun s hs => by
    have hu : A < u (j + s) := by
      rcases (Nat.zero_le s).eq_or_lt with h0 | hpos
      · simpa [← h0] using huj
      · exact huj.trans (hsh.left j (j + s) (by omega) (by omega))
    exact ⟨hu, hu.trans_le (hsh.le (j + s) (by omega))⟩
  let a : ℕ → O := fun s => u (j + s) - A
  let b : ℕ → O := fun s => v (j + s) - A
  have hsh_ab : Shape m a b :=
    ⟨fun s t hst ht => by
       rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le (hge_tail s (hst.le.trans ht)).1.le,
         Ordinal.add_sub_cancel_of_le (hge_tail t ht).1.le]; exact hsh.left (j + s) (j + t) (by omega) (by omega),
     fun s t hst ht => by
       rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le (hge_tail s (hst.le.trans ht)).2.le,
         Ordinal.add_sub_cancel_of_le (hge_tail t ht).2.le]; exact hsh.right (j + s) (j + t) (by omega) (by omega),
     fun s hs => by
       rw [← add_le_add_iff_left A, Ordinal.add_sub_cancel_of_le (hge_tail s hs).1.le,
         Ordinal.add_sub_cancel_of_le (hge_tail s hs).2.le]; exact hsh.le (j + s) (by omega)⟩
  have hbm : b m = R := by dsimp only [b, m]; rw [show j + (n - j) = n by omega, hvn, Ordinal.add_sub_cancel]
  have hsh_cons : Shape (m + 1) (cons p₀ (fun s => B + a s)) (cons p₀ (fun s => B + b s)) :=
    ⟨fun s t hst ht => by
       cases s with
       | zero =>
         cases t with
         | zero => omega
         | succ t' => simpa [cons] using hp₀.trans_le le_self_add
       | succ s' =>
         cases t with
         | zero => omega
         | succ t' => simpa [cons] using add_lt_add_right (hsh_ab.left s' t' (by omega) (by omega)) B,
     fun s t hst ht => by
       cases s with
       | zero =>
         cases t with
         | zero => omega
         | succ t' => simpa [cons] using hp₀.trans_le le_self_add
       | succ s' =>
         cases t with
         | zero => omega
         | succ t' => simpa [cons] using add_lt_add_right (hsh_ab.right s' t' (by omega) (by omega)) B,
     fun s hs => by
       cases s with
       | zero => simp [cons]
       | succ s' => simpa [cons] using add_le_add_right (hsh_ab.le s' (by omega)) B⟩
  refine unfold_E.mpr ⟨hsh_cons, fun G hlow => ?_⟩
  classical
  let F_lift : Finset O :=
    insert 0 (insert A (insert (v j) ((G.filter (B < ·)).image (fun z => A + (z - B)))))
  have h0_mem : 0 ∈ F_lift := Finset.mem_insert_self _ _
  have hA_mem : A ∈ F_lift := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hvj_mem : v j ∈ F_lift := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h_sub : ∀ z ∈ G, B < z → A + (z - B) ∈ F_lift := fun z hz hzl =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzl⟩, rfl⟩)))
  have hlow_lift : ∀ z ∈ F_lift, z < v n := fun z hz => by
    rw [hvn]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hA.pos.trans_le le_self_add
    · rcases Finset.mem_insert.mp hz with hAeq | hz
      · rw [hAeq]; simpa using add_lt_add_right hR_pos A
      · rcases Finset.mem_insert.mp hz with hvjeq | hz
        · rw [hvjeq]; exact hvn ▸ hsh.right j n hj_lt le_rfl
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hwG, hwl⟩ := Finset.mem_filter.mp hw
          have hlt : w - B < R := by
            rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le hwl.le]
            have h1 := hlow w hwG
            simp only [cons] at h1
            rwa [show j + (n - j) = n by omega, hvn, Ordinal.add_sub_cancel] at h1
          exact add_lt_add_right hlt A
  obtain ⟨f', rf'⟩ := hE.respond F_lift hlow_lift
  have hf'0 : f' 0 = 0 := by
    rcases (zero_le : (0 : O) ≤ u 0).eq_or_lt with hu0 | hu0_pos
    · have hv0 : v 0 = 0 := (hmin 0 hj_pos).1.symm.trans hu0.symm
      simpa [hv0, ← hu0] using rf'.pin 0 (Nat.zero_le n) (hv0.symm ▸ h0_mem)
    · exact rf'.fix 0 h0_mem hu0_pos
  have hf'vj : f' (v j) = u j := rf'.pin j hj_lt.le hvj_mem
  have hf'A_ge : A ≤ f' A := by
    have hvj_gt : A < v j := huj.trans_le (hsh.le j hj_lt.le)
    have hR_Avj : Reach A (v j) := Reach.lower hRA hvj_gt.le (hvn ▸ (hsh.right j n hj_lt le_rfl).le)
    have hR_f : Reach (f' A) (u j) :=
      (rf'.keep 0 (fun _ => A) (fun _ => v j) hR_Avj (fun _ _ => ⟨hA_mem, hvj_mem⟩)).congr
        (fun _ _ => rfl) (fun _ _ => hf'vj)
    by_contra! hlt
    obtain ⟨w, fw, wl, W⟩ := hA.walls_cofinal (f' A) hlt
    exact hardWall_of_wall W (f' A) fw (u j) (wl.trans huj) hR_f
  let h : O → O := fun z => if z ≤ B then z else B + (f' (A + (z - B)) - A)
  have hf'_bound : ∀ z ∈ F_lift, f' z < A + R := fun z hz =>
    (rf'.bound z hz).trans_le (hvn ▸ hsh.le n le_rfl)
  have hh_mono : ∀ z ∈ G, ∀ w ∈ G, z < w → h z < h w := fun z hz w hw hzw => by
    dsimp only [h]
    by_cases hzl : z ≤ B
    · rw [if_pos hzl]
      by_cases hwl : w ≤ B
      · rw [if_pos hwl]; exact hzw
      · rw [if_neg hwl]
        have hw_gt := not_le.mp hwl
        have hflt : A < f' (A + (w - B)) :=
          hf'A_ge.trans_lt (rf'.mono A hA_mem _ (h_sub w hw hw_gt)
            (by simpa using add_lt_add_right (ord_sub_pos hw_gt) A))
        exact hzl.trans_lt (by simpa using add_lt_add_right (ord_sub_pos hflt) B)
    · have hz_gt := not_le.mp hzl
      have hw_gt := hz_gt.trans hzw
      rw [if_neg hzl, if_neg (not_le_of_gt hw_gt)]
      have hsub_lt : z - B < w - B := by
        rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le hz_gt.le,
          Ordinal.add_sub_cancel_of_le hw_gt.le]; exact hzw
      have hflt := rf'.mono _ (h_sub z hz hz_gt) _ (h_sub w hw hw_gt) (add_lt_add_right hsub_lt A)
      have hge_z : A ≤ f' (A + (z - B)) :=
        hf'A_ge.trans (rf'.mono A hA_mem _ (h_sub z hz hz_gt)
          (by simpa using add_lt_add_right (ord_sub_pos hz_gt) A)).le
      have hsub2 : f' (A + (z - B)) - A < f' (A + (w - B)) - A := by
        rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le hge_z,
          Ordinal.add_sub_cancel_of_le (hge_z.trans hflt.le)]; exact hflt
      exact add_lt_add_right hsub2 B
  refine ⟨h, hh_mono,
    fun z _ hzlt => if_pos (by exact (hzlt.trans hp₀).le), ?_, ?_,
    keep_A_to_B hA hB hRB hAg
      (fun z hz => by
        have h1 := hlow z hz
        simp only [cons] at h1
        rwa [show j + (n - j) = n by omega, hvn, Ordinal.add_sub_cancel] at h1)
      h0_mem hA_mem h_sub hf'0 hf'A_ge rf'.mono hf'_bound rf'.keep⟩
  · intro i hi hmem
    cases i with
    | zero => simp [cons, h, hp₀.le]
    | succ s =>
      have hsm : s ≤ m := by omega
      dsimp only [cons, h] at hmem ⊢
      have hbs_pos : 0 < b s := ord_sub_pos (hge_tail s hsm).2
      have hgt : B < B + b s := by simpa using add_lt_add_right hbs_pos B
      rw [if_neg (not_le_of_gt hgt), Ordinal.add_sub_cancel]
      have hv_eq : A + b s = v (j + s) := Ordinal.add_sub_cancel_of_le (hge_tail s hsm).2.le
      have hu_eq : A + a s = u (j + s) := Ordinal.add_sub_cancel_of_le (hge_tail s hsm).1.le
      have hmem_lift : v (j + s) ∈ F_lift := by
        rw [← hv_eq]; simpa [Ordinal.add_sub_cancel] using h_sub _ hmem hgt
      rw [hv_eq, rf'.pin (j + s) (by omega) hmem_lift, ← hu_eq, Ordinal.add_sub_cancel]
  · intro z hz
    dsimp only [cons, h]
    split_ifs with hzl
    · have ham_pos : 0 < a m := ord_sub_pos (hge_tail m le_rfl).1
      exact hzl.trans_lt (by simpa using add_lt_add_right ham_pos B)
    · have hz_gt := not_le.mp hzl
      have hfb := rf'.bound _ (h_sub z hz hz_gt)
      have hge : A ≤ f' (A + (z - B)) :=
        hf'A_ge.trans (rf'.mono A hA_mem _ (h_sub z hz hz_gt)
          (by simpa using add_lt_add_right (ord_sub_pos hz_gt) A)).le
      have hun_eq : A + a m = u n := by
        dsimp only [a, m]; rw [show j + (n - j) = n by omega]
        exact Ordinal.add_sub_cancel_of_le (by simpa [m, show j + (n - j) = n by omega] using (hge_tail m le_rfl).1.le)
      have hsub_lt : f' (A + (z - B)) - A < a m := by
        rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le hge, hun_eq]; exact hfb
      exact add_lt_add_right hsub_lt B

/-- **Successor step for `AgreeBelow`:**
Given `AgreeBelow A B R`, `Reach A (A + R)`, and `Reach B (B + R)` with `0 < R`, the agreement
extends to `AgreeBelow A B (R + 1)`. -/
theorem agreeBelow_succ {A B R : O} (hA : ClosedUnderD A) (hB : ClosedUnderD B)
    (hRA : Reach A (A + R)) (hRB : Reach B (B + R)) (hR_pos : 0 < R) (hAg : AgreeBelow A B R) :
    AgreeBelow A B (R + 1) where
  iff_E := by
    intro m a b hsh hpos hlt
    rcases (Order.le_of_lt_add_one hlt).lt_or_eq with hlt' | heq
    · exact hAg.iff_E hsh hpos hlt'
    · exact ⟨E_transfer_at_roof hA hB hRA hRB hR_pos hAg hsh heq,
        E_transfer_at_roof hB hA hRB hRA hR_pos hAg.symm hsh heq⟩
  drop_eq_A := by
    intro n u v hsh j hj_pos hj_lt hmin huj hvn_gt hvn_lt hE
    have hle : v n ≤ A + R := by
      have : v n < (A + R) + 1 := by rwa [add_assoc]
      exact Order.le_of_lt_add_one this
    rcases hle.lt_or_eq with hlt' | heq
    · exact hAg.drop_eq_A hsh hj_pos hj_lt hmin huj hvn_gt hlt' hE
    · exact E_drop_eq_at_roof hA hB hRA hRB hR_pos hAg hsh hj_pos hj_lt hmin huj heq hE
  drop_gt_A := by
    intro n u v hsh j hj_pos hj_lt hmin huj hvn_lt hE p₀ hp₀
    have hle : v n ≤ A + R := by
      have : v n < (A + R) + 1 := by rwa [add_assoc]
      exact Order.le_of_lt_add_one this
    rcases hle.lt_or_eq with hlt' | heq
    · exact hAg.drop_gt_A hsh hj_pos hj_lt hmin huj hlt' hE p₀ hp₀
    · exact E_drop_gt_at_roof hA hB hRA hRB hR_pos hAg hsh hj_pos hj_lt hmin huj heq hE p₀ hp₀
  drop_eq_B := by
    intro n u v hsh j hj_pos hj_lt hmin huj hvn_gt hvn_lt hE
    have hle : v n ≤ B + R := by
      have : v n < (B + R) + 1 := by rwa [add_assoc]
      exact Order.le_of_lt_add_one this
    rcases hle.lt_or_eq with hlt' | heq
    · exact hAg.drop_eq_B hsh hj_pos hj_lt hmin huj hvn_gt hlt' hE
    · exact E_drop_eq_at_roof hB hA hRB hRA hR_pos hAg.symm hsh hj_pos hj_lt hmin huj heq hE
  drop_gt_B := by
    intro n u v hsh j hj_pos hj_lt hmin huj hvn_lt hE p₀ hp₀
    have hle : v n ≤ B + R := by
      have : v n < (B + R) + 1 := by rwa [add_assoc]
      exact Order.le_of_lt_add_one this
    rcases hle.lt_or_eq with hlt' | heq
    · exact hAg.drop_gt_B hsh hj_pos hj_lt hmin huj hlt' hE p₀ hp₀
    · exact E_drop_gt_at_roof hB hA hRB hRA hR_pos hAg.symm hsh hj_pos hj_lt hmin huj heq hE p₀ hp₀

/-- **Block-embedding reachability theorem:**
If `A, B` are `ClosedUnderD`, `AgreeBelow A B (R + 1)` holds, `Reach A (A + R)`, and `B` has
cofinal walls `w` with `(w + 1) + (A + R) < B`, then `Reach B (B + R + 1)`. -/
theorem reach_of_blocks {A B R : O} (hA : ClosedUnderD A) (hB : ClosedUnderD B)
    (hRA : Reach A (A + R)) (hAg : AgreeBelow A B (R + 1))
    (hBlocks : ∀ z < B, ∃ w : O, z < w + 1 ∧ Wall w ∧ (w + 1) + (A + R) < B) :
    Reach B (B + R + 1) := by
  classical
  have hsh : Shape 0 (fun _ => B) (fun _ => B + R + 1) :=
    ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega,
     fun _ _ => le_self_add.trans (lt_add_one _).le⟩
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  have hw_exists : ∃ w : O, (∀ z ∈ F.filter (· < B), z < w + 1) ∧ Wall w ∧ (w + 1) + (A + R) < B := by
    by_cases hne : (F.filter (· < B)).Nonempty
    · obtain ⟨w, hzw, hW, hltB⟩ := hBlocks _ (Finset.mem_filter.mp ((F.filter (· < B)).max'_mem hne)).2
      exact ⟨w, fun z hz => ((F.filter (· < B)).le_max' z hz).trans_lt hzw, hW, hltB⟩
    · obtain ⟨w, _, hW, hltB⟩ := hBlocks 0 hB.pos
      exact ⟨w, fun z hz => absurd ⟨z, hz⟩ hne, hW, hltB⟩
  obtain ⟨w, hw_bound, hW, hltB⟩ := hw_exists
  set base : O := w + 1
  have hshW := wall_shift hW
  let f : O → O := fun z => if z < B then z else base + (A + (z - B))
  have hf_mono : ∀ z ∈ F, ∀ w' ∈ F, z < w' → f z < f w' := fun z hz w' hw' hzw => by
    dsimp only [f]
    split_ifs with hzl hwl hwl
    · exact hzw
    · exact (hw_bound z (Finset.mem_filter.mpr ⟨hz, hzl⟩)).trans_le le_self_add
    · exact absurd (hzw.trans hwl) hzl
    · have hz_ge := not_lt.mp hzl
      have hw_ge := not_lt.mp hwl
      have hsub : z - B < w' - B := by
        rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le hz_ge,
          Ordinal.add_sub_cancel_of_le hw_ge]; exact hzw
      exact add_lt_add_right (add_lt_add_right hsub A) base
  have hbelow_B : ∀ {k : ℕ} {p q : ℕ → O}, E k p q → B < q k →
      B ≤ p k ∧ ∀ i ≤ k, p i < B → p i = q i := by
    intro k p q hEpq hqk_gt
    refine ⟨?_, fun i hi hpi => ?_⟩
    · by_contra! hlt
      obtain ⟨w', pw, wl, W'⟩ := hB.walls_cofinal (p k) hlt
      exact (W'.split hEpq (wl.trans hqk_gt)).1.not_ge pw
    · obtain ⟨w', pw, wl, W'⟩ := hB.walls_cofinal (p i) hpi
      exact (W'.split hEpq (wl.trans hqk_gt)).2 i hi pw
  refine ⟨f, hf_mono, fun z _ hzl => if_pos hzl,
    fun i hi hmem => by obtain rfl := Nat.le_zero.mp hi; exact absurd (hlow _ hmem) (lt_irrefl _),
    ?_, ?_⟩
  · intro z hz
    dsimp only [f]
    split_ifs with hzl
    · exact hzl
    · have hz_ge := not_lt.mp hzl
      have hz_le : z ≤ B + R := Order.le_of_lt_add_one (hlow z hz)
      have hsub_le : z - B ≤ R := by
        rw [← add_le_add_iff_left B, Ordinal.add_sub_cancel_of_le hz_ge]; exact hz_le
      exact (add_le_add_right (add_le_add_right hsub_le A) base).trans_lt hltB
  · intro k p q hEpq inF
    have hsh_f : Shape k (f ∘ p) (f ∘ q) := shape_map hf_mono hEpq.shape inF
    have hqk_le_R : q k ≤ B + R := Order.le_of_lt_add_one (hlow (q k) (inF k le_rfl).2)
    rcases lt_trichotomy (q k) B with hqk_lt | hqk_eq | hqk_gt
    · have hlt_all : ∀ i ≤ k, p i < B ∧ q i < B := fun i hi => by
        have hqi : q i < B := by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hqk_lt
          · exact (hEpq.shape.right i k hlt le_rfl).trans hqk_lt
        exact ⟨(hEpq.shape.le i hi).trans_lt hqi, hqi⟩
      exact hEpq.congr (fun i hi => (if_pos (hlt_all i hi).1).symm)
        (fun i hi => (if_pos (hlt_all i hi).2).symm)
    · have heq := row_eq_at_limit_of_walls hB.walls_cofinal hEpq hqk_eq
      exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => congrArg f (heq i hi))
    · have ⟨hpk_ge, hfix_lt⟩ := hbelow_B hEpq hqk_gt
      have hqk_sub_pos : 0 < q k - B := ord_sub_pos hqk_gt
      have hqk_sub_le : q k - B ≤ R := by
        rw [← add_le_add_iff_left B, Ordinal.add_sub_cancel_of_le hqk_gt.le]; exact hqk_le_R
      have hqk_lt_R1 : q k < B + (R + 1) := by
        rw [← add_assoc]; exact Order.lt_add_one_iff.mpr hqk_le_R
      have hex : ∃ j', j' ≤ k ∧ B ≤ p j' := ⟨k, le_rfl, hpk_ge⟩
      set j' := Nat.find hex
      have hj'_spec : j' ≤ k ∧ B ≤ p j' := Nat.find_spec hex
      have hj'_min : ∀ i < j', p i = q i ∧ q i < B := fun i hi => by
        have hpi_lt : p i < B := by
          by_contra! hge; exact Nat.find_min hex hi ⟨hi.le.trans hj'_spec.1, hge⟩
        have heq := hfix_lt i (hi.le.trans hj'_spec.1) hpi_lt
        exact ⟨heq, heq ▸ hpi_lt⟩
      rcases (Nat.zero_le j').eq_or_lt with hj'0 | hj'_pos
      · -- `j' = 0`: `B ≤ p 0`
        have hp0_ge : B ≤ p 0 := hj'0 ▸ hj'_spec.2
        have hge_all : ∀ s ≤ k, B ≤ p s ∧ B ≤ q s := fun s hs => by
          have hps : B ≤ p s := by
            rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
            · exact h0' ▸ hp0_ge
            · exact hp0_ge.trans (hEpq.shape.left 0 s hpos hs).le
          exact ⟨hps, hps.trans (hEpq.shape.le s hs)⟩
        let a' : ℕ → O := fun s => p s - B
        let b' : ℕ → O := fun s => q s - B
        have hsh' : Shape k a' b' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).1,
               Ordinal.add_sub_cancel_of_le (hge_all t ht).1]; exact hEpq.shape.left s t hst ht,
           fun s t hst ht => by
             rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).2,
               Ordinal.add_sub_cancel_of_le (hge_all t ht).2]; exact hEpq.shape.right s t hst ht,
           fun s hs => by
             rw [← add_le_add_iff_left B, Ordinal.add_sub_cancel_of_le (hge_all s hs).1,
               Ordinal.add_sub_cancel_of_le (hge_all s hs).2]; exact hEpq.shape.le s hs⟩
        have hE_B : E k (fun s => B + a' s) (fun s => B + b' s) :=
          hEpq.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).1).symm)
            (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).2).symm)
        have hE_A := (hAg.iff_E hsh' hqk_sub_pos (Order.lt_add_one_iff.mpr hqk_sub_le)).mpr hE_B
        have hE_sh := (hshW k (fun s => A + a' s) (fun s => A + b' s)).mpr hE_A
        exact hE_sh.congr
          (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_all s hs).1, a'])
          (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_all s hs).2, b'])
      · rcases hj'_spec.1.eq_or_lt with hj'_eq | hj'_lt
        · -- `0 < j' = k`
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have hR_base : Reach (base + A) (base + (A + (q (k' + 1) - B))) := by
            have hR := Reach.lower hRA le_self_add (add_le_add_right hqk_sub_le A)
            exact (hshW 0 (fun _ => A) (fun _ => A + (q (k' + 1) - B))).mpr hR
          have hqk'_lt : q k' < B := (hj'_min k' (by omega)).2
          exact E_of_reach_between (r := base + A) hsh_f
            (fun i hi => by simp [Function.comp, (hj'_min i (by omega)).1])
            (by
              simp only [Function.comp, f, if_pos hqk'_lt]
              exact (hw_bound (q k') (Finset.mem_filter.mpr ⟨(inF k' (Nat.le_succ k')).2, hqk'_lt⟩)).trans_le
                le_self_add)
            (by simp only [Function.comp, f, if_neg (not_lt_of_ge hpk_ge)]; exact add_le_add_right le_self_add base)
            (by simp only [Function.comp, f, if_neg (not_lt_of_ge hqk_gt.le)]; exact hR_base)
        · -- `0 < j' < k`
          have hge_tail : ∀ s ≤ k - j', B ≤ p (j' + s) ∧ B ≤ q (j' + s) := fun s hs => by
            have hps : B ≤ p (j' + s) := by
              rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
              · simpa [← h0'] using hj'_spec.2
              · exact hj'_spec.2.trans (hEpq.shape.left j' (j' + s) (by omega) (by omega)).le
            exact ⟨hps, hps.trans (hEpq.shape.le (j' + s) (by omega))⟩
          rcases hj'_spec.2.lt_or_eq with hpj'_gt | hpj'_eq
          · -- `B < p j'`
            have hE_cons := hAg.drop_gt_B hEpq.shape hj'_pos hj'_lt hj'_min hpj'_gt hqk_lt_R1 hEpq 0 hA.pos
            have hE_sh := (hshW (k - j' + 1)
              (cons 0 (fun s => A + (p (j' + s) - B)))
              (cons 0 (fun s => A + (q (j' + s) - B)))).mpr hE_cons
            refine E_replace_fixed_prefix_with_lower (j := j') (p := base) hsh_f hj'_pos hj'_lt.le
              (fun i hi => ?_) ?_
            · obtain ⟨heq, hlt⟩ := hj'_min i hi
              exact ⟨by simp [Function.comp, heq],
                by
                  simp only [Function.comp, f, if_pos hlt]
                  exact (hw_bound (q i) (Finset.mem_filter.mpr ⟨(inF i (hi.le.trans hj'_lt.le)).2, hlt⟩)).le⟩
            · exact hE_sh.congr
                (fun s hs => by
                  cases s with
                  | zero => simp [cons, base]
                  | succ s' => simp [cons, Function.comp, f, base, not_lt_of_ge (hge_tail s' (by omega)).1])
                (fun s hs => by
                  cases s with
                  | zero => simp [cons, base]
                  | succ s' => simp [cons, Function.comp, f, base, not_lt_of_ge (hge_tail s' (by omega)).2])
          · -- `p j' = B`
            have hE_A := hAg.drop_eq_B hEpq.shape hj'_pos hj'_lt hj'_min hpj'_eq.symm hqk_gt hqk_lt_R1 hEpq
            have hE_sh := (hshW (k - j')
              (fun s => A + (p (j' + s) - B))
              (fun s => A + (q (j' + s) - B))).mpr hE_A
            refine E_params_prefix j' k (f ∘ p) (f ∘ q) hsh_f hj'_lt.le
              (fun i hi => by simp [Function.comp, (hj'_min i hi).1]) ?_
            exact hE_sh.congr
              (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_tail s hs).1])
              (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_tail s hs).2])

end TransferTheory

/-!
## Section 5: Complete finite-exponent wall-step tower (`WT k`, `LT k = ε₀ · ω^(k+2)`)
-/

section FiniteExponentTower

private lemma reach_and_agree_lift {A B : O} (hA : ClosedUnderD A) (hB : ClosedUnderD B)
    {m : ℕ} (hRA_top : Reach A (A + delta (m + 1)))
    (hBlocks : ∀ z < B, ∃ w : O, z < w + 1 ∧ Wall w ∧ (w + 1) + (A + delta (m + 1)) < B) :
    ∀ r ≤ m, AgreeBelow A B (delta (r + 1)) ∧ Reach B (B + delta (r + 1)) := by
  intro r hr
  induction r with
  | zero =>
    rw [delta_one]
    exact ⟨agreeBelow_base hA hB, reach_L_add_D hB⟩
  | succ r ihr =>
    obtain ⟨hAg_r, hRB_r⟩ := ihr (by omega)
    have hRA_r : Reach A (A + delta (r + 1)) :=
      Reach.lower hRA_top le_self_add (add_le_add_right (delta_mono (by omega)) A)
    have hAg_next : AgreeBelow A B (delta (r + 2)) := by
      rw [delta_succ]
      exact agreeBelow_succ hA hB hRA_r hRB_r (delta_pos (r + 1)) hAg_r
    have hBlocks_r : ∀ z < B, ∃ w : O, z < w + 1 ∧ Wall w ∧ (w + 1) + (A + delta (r + 1)) < B := by
      intro z hz
      obtain ⟨w, hzw, hW, hlt⟩ := hBlocks z hz
      exact ⟨w, hzw, hW, (add_le_add_right (add_le_add_right (delta_mono (by omega)) A) (w + 1)).trans_lt hlt⟩
    have hRB_next : Reach B (B + delta (r + 2)) := by
      rw [delta_succ, ← add_assoc]
      exact reach_of_blocks hA hB hRA_r (delta_succ (r + 1) ▸ hAg_next) hBlocks_r
    exact ⟨hAg_next, hRB_next⟩

private lemma WT_lt_LT (k : ℕ) : WT k < LT k := by
  have h1 : WT k < DT k := lt_add_one (WT k)
  have h2 : DT k * ((1 : ℕ) : O) < LT k := DT_mul_nat_lt_LT k 1
  simp only [Nat.cast_one, mul_one] at h2
  exact h1.trans h2

private lemma DT_mul_succ (k n : ℕ) : DT k * ((n + 1 : ℕ) : O) = DT k * (n : O) + DT k := by
  push_cast; rw [mul_add, mul_one]

/-- Inductive invariant for the finite-exponent wall tower. -/
private structure TowerInv (k : ℕ) : Prop where
  wall : Wall (WT k)
  shift : ∀ a, ShiftChain k a → WT k ≤ a (k + 3)
  closed_lt : ∀ j < k, ClosedUnderD (LT j)
  reach_prev : ∀ j, j + 1 = k → Reach (LT j) (WT (j + 1))

private lemma tower_inv (k : ℕ) : TowerInv k := by
  induction k with
  | zero =>
    exact ⟨wall_eps0_mul_omega_add_two, fun _ h => shiftChain_zero_ge h,
      fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ hj => by omega⟩
  | succ k ih =>
    have hLk : ClosedUnderD (LT k) := closedUnderD_LT ih.wall
    have hReach_k : Reach (LT k) (WT (k + 1)) := by
      cases k with
      | zero =>
        rw [WT_succ, delta_one]
        exact reach_L_add_D hLk
      | succ m =>
        have hLm : ClosedUnderD (LT m) := ih.closed_lt m (Nat.lt_succ_self m)
        have hRA_top : Reach (LT m) (LT m + delta (m + 1)) := ih.reach_prev m rfl
        have hBlocks : ∀ z < LT (m + 1), ∃ w : O, z < w + 1 ∧ Wall w ∧
            (w + 1) + (LT m + delta (m + 1)) < LT (m + 1) := by
          intro z hz
          obtain ⟨n, hn⟩ := lt_LT_iff.mp hz
          refine ⟨DT (m + 1) * (n : O) + WT (m + 1), ?_, wall_DT_mul_add_WT ih.wall n, ?_⟩
          · have hsucc : DT (m + 1) * (n : O) + WT (m + 1) + 1 = DT (m + 1) * ((n + 1 : ℕ) : O) := by
              rw [DT_mul_succ, DT, add_assoc]
            rw [hsucc]
            exact hn.trans ((Ordinal.isNormal_mul_right (DT_pos (m + 1))).strictMono
              (by exact_mod_cast Nat.lt_succ_self n))
          · have hsucc1 : DT (m + 1) * (n : O) + WT (m + 1) + 1 = DT (m + 1) * ((n + 1 : ℕ) : O) := by
              rw [DT_mul_succ, DT, add_assoc]
            rw [hsucc1]
            have hle_DT : LT m + delta (m + 1) < DT (m + 1) := lt_add_one (WT (m + 1))
            have hlt2 : DT (m + 1) * ((n + 1 : ℕ) : O) + (LT m + delta (m + 1)) <
                DT (m + 1) * ((n + 2 : ℕ) : O) := by
              rw [show DT (m + 1) * ((n + 2 : ℕ) : O) = DT (m + 1) * ((n + 1 : ℕ) : O) + DT (m + 1)
                from DT_mul_succ (m + 1) (n + 1)]
              exact add_lt_add_right hle_DT _
            exact hlt2.trans (DT_mul_nat_lt_LT (m + 1) (n + 2))
        obtain ⟨hAg_m, hRB_m⟩ := reach_and_agree_lift hLm hLk hRA_top hBlocks m le_rfl
        have hAg_next : AgreeBelow (LT m) (LT (m + 1)) (delta (m + 1) + 1) :=
          agreeBelow_succ hLm hLk hRA_top hRB_m (delta_pos (m + 1)) hAg_m
        rw [WT_succ, delta_succ, ← add_assoc]
        exact reach_of_blocks hLm hLk hRA_top hAg_next hBlocks
    have hGB : GuardBoth (LT k) (WT (k + 1)) := guardBoth_of_shiftChain ih.wall ih.shift hReach_k
    have hWall : Wall (WT (k + 1)) := wall_of_guardBoth hLk (by omega : 1 ≤ k + 1) hGB
    have hShift : ∀ a, ShiftChain (k + 1) a → WT (k + 1) ≤ a (k + 4) := fun a h =>
      (shiftChain_step_lower ih.wall ih.shift h).2
    refine ⟨hWall, hShift, ?_, fun j hj => by cases hj; exact hReach_k⟩
    intro j hj
    rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hlt | rfl
    · exact ih.closed_lt j hlt
    · exact hLk

/-- **Main Theorem 1 (Infinite finite-exponent wall tower):**
For every `k : ℕ`, `WT k` is a `Wall` unconditionally in ZFC. In particular, for every `k : ℕ`,
`WT (k + 1) = ε₀ · ω^(k+2) + ε₀ · ω + 2 + (k + 1)` is a `Wall`. -/
theorem wall_WT (k : ℕ) : Wall (WT k) := (tower_inv k).wall

/-- **Main Theorem 2 (Exact wall periodicity at every finite exponent):**
For every `k n : ℕ` and ordinal `r`, `Wall (DT k * n + r) ↔ Wall r`. -/
theorem wall_DT_mul_add_iff (k n : ℕ) (r : O) : Wall (DT k * (n : O) + r) ↔ Wall r :=
  wall_DT_mul_add (wall_WT k) n r

/-- **Main Theorem 3 (Reachability across `[LT k, WT (k + 1)]`):**
For every `k : ℕ`, `Reach (LT k) (WT (k + 1))` holds unconditionally in ZFC. -/
theorem reach_LT_WT (k : ℕ) : Reach (LT k) (WT (k + 1)) :=
  (tower_inv (k + 1)).reach_prev k rfl

/-- **Main Theorem 4 (Exact first wall above `LT k = ε₀ · ω^(k+2)`):**
No ordinal `t` with `LT k ≤ t < WT (k + 1)` is guarded (hence not a `HardWallE` and not a `Wall`).
Thus `WT (k + 1) = ε₀ · ω^(k+2) + ε₀ · ω + 2 + (k + 1)` is the **exact first wall** above `LT k`. -/
theorem not_guard_LT_lt_WT (k : ℕ) {t : O} (hlo : LT k ≤ t) (hhi : t < WT (k + 1)) :
    ¬ Guard t t := by
  rintro ⟨V, tV, hV, gd⟩
  obtain ⟨f, rf⟩ := (reach_LT_WT k).respond V (fun z hz => (hV z hz).trans_lt hhi)
  exact ((gd f (posMap_of_response rf)).trans_lt (rf.bound t tV)).not_ge hlo

theorem not_wall_LT_lt_WT (k : ℕ) {t : O} (hlo : LT k ≤ t) (hhi : t < WT (k + 1)) :
    ¬ Wall t :=
  fun hW => not_guard_LT_lt_WT k hlo hhi hW.top

/-- Explicit formula for `WT (k + 1)` in terms of `ε₀` and `ω`. -/
theorem WT_succ_eq (k : ℕ) :
    WT (k + 1) = eps0 * (ω ^ ((k + 2 : ℕ) : O)) + (eps0 * ω + 2 + ((k + 1 : ℕ) : O)) := by
  rw [WT_succ, LT_eq k, delta]

/-- **Refutation of the `l_ω + W₁` conjecture (`k = 1`):**
At `l_ω = LT 1 = ε₀ · ω³`, the exact first wall above `l_ω` is `WT 2 = l_ω + D + 1 = ε₀ · ω³ + ε₀ · ω + 4`
(strictly below `l_ω + W₁`). -/
theorem wall_W2 : Wall (eps0 * (ω ^ (3 : O)) + D + 1) := by
  have h := wall_WT 2
  have heq : WT 2 = eps0 * (ω ^ (3 : O)) + D + 1 := by
    rw [WT_succ, LT_eq 1, delta_succ, delta_one, ← add_assoc]
    norm_cast
  exact heq ▸ h

theorem not_guard_lOm_lt_W2 {t : O} (hlo : eps0 * (ω ^ (3 : O)) ≤ t)
    (hhi : t < eps0 * (ω ^ (3 : O)) + D + 1) : ¬ Guard t t := by
  have hLT1 : LT 1 = eps0 * (ω ^ (3 : O)) := by rw [LT_eq 1]; norm_cast
  have hWT2 : WT 2 = eps0 * (ω ^ (3 : O)) + D + 1 := by
    rw [WT_succ, hLT1, delta_succ, delta_one, ← add_assoc]
  exact not_guard_LT_lt_WT 1 (hLT1.symm ▸ hlo) (hWT2.symm ▸ hhi)

end FiniteExponentTower

/-!
## Section 6: Limit behavior at `L_ω = ε₀ · ω^ω`
-/

section LOmTowerSection

private lemma WT_succ_add_one_add_lt_LT_succ (k : ℕ) :
    WT (k + 1) + 1 + D < LT (k + 1) := by
  have hD_le : D < DT (k + 1) := by
    unfold DT; rw [WT_succ]
    have h1 : D ≤ delta (k + 1) := D_le_delta (by omega)
    exact (h1.trans le_add_self).trans_lt (lt_add_one _)
  have h1 : WT (k + 1) + 1 + D < DT (k + 1) * (2 : O) := by
    rw [ord_mul_two]; exact add_lt_add_right hD_le (DT (k + 1))
  exact h1.trans (DT_mul_nat_lt_LT (k + 1) 2)

/-- `L_ω = ε₀ · ω^ω` is `ClosedUnderD` unconditionally in ZFC. -/
theorem closedUnderD_LOmTower : ClosedUnderD LOmTower := by
  refine ⟨mul_pos eps0_pos (Ordinal.opow_pos _ Ordinal.omega0_pos), ?_⟩
  intro α hα
  rw [LOmTower_eq_iSup_LT, Ordinal.lt_iSup_iff] at hα
  obtain ⟨k, hk⟩ := hα
  exact ⟨WT (k + 1), hk.le.trans le_self_add, wall_WT (k + 1),
    (WT_succ_add_one_add_lt_LT_succ k).trans (LT_lt_LOmTower (k + 1))⟩

/-- For every `k : ℕ`, `Reach L_ω (L_ω + δ_{k+1})` holds unconditionally in ZFC. -/
theorem reach_LOmTower_add_delta (k : ℕ) : Reach LOmTower (LOmTower + delta (k + 1)) := by
  have hLk : ClosedUnderD (LT k) := closedUnderD_LT (wall_WT k)
  have hRA_top : Reach (LT k) (LT k + delta (k + 1)) := reach_LT_WT k
  have hBlocks : ∀ z < LOmTower, ∃ w : O, z < w + 1 ∧ Wall w ∧
      (w + 1) + (LT k + delta (k + 1)) < LOmTower := by
    intro z hz
    rw [LOmTower_eq_iSup_LT, Ordinal.lt_iSup_iff] at hz
    obtain ⟨m, hm⟩ := hz
    set M : ℕ := max m k
    have hzm : z < LT M := hm.trans_le (LT_strictMono.monotone (le_max_left m k))
    have hkM : k ≤ M := le_max_right m k
    refine ⟨WT (M + 1), hzm.trans (le_self_add.trans_lt (lt_add_one _)), wall_WT (M + 1), ?_⟩
    have hWT_le : LT k + delta (k + 1) ≤ WT (M + 1) := by
      rw [WT_succ]
      exact (add_le_add_right (delta_mono (Nat.succ_le_succ hkM)) (LT k)).trans
        (add_le_add_left (LT_strictMono.monotone hkM) _)
    have hsum : (WT (M + 1) + 1) + (LT k + delta (k + 1)) < DT (M + 1) * (2 : O) := by
      rw [ord_mul_two]
      exact add_lt_add_right (hWT_le.trans_lt (lt_add_one (WT (M + 1)))) (DT (M + 1))
    exact (hsum.trans (DT_mul_nat_lt_LT (M + 1) 2)).trans (LT_lt_LOmTower (M + 1))
  exact (reach_and_agree_lift hLk closedUnderD_LOmTower hRA_top hBlocks k le_rfl).2

/-- `L_ω + (ε₀ · ω + ω) = ⨆ k : ℕ, (L_ω + δ_{k+1})`. -/
lemma LOmTower_add_omega_eq_iSup :
    LOmTower + (eps0 * ω + ω) = ⨆ k : ℕ, (LOmTower + delta (k + 1)) := by
  apply le_antisymm
  · have hrew : LOmTower + (eps0 * ω + ω) = ⨆ n : ℕ, (LOmTower + (eps0 * ω + (n : O))) := by
      calc LOmTower + (eps0 * ω + ω)
          = LOmTower + (eps0 * ω + ⨆ n : ℕ, (n : O)) := by rw [Ordinal.iSup_natCast]
        _ = LOmTower + ⨆ n : ℕ, (eps0 * ω + (n : O)) := by rw [Ordinal.add_iSup]
        _ = ⨆ n : ℕ, (LOmTower + (eps0 * ω + (n : O))) := Ordinal.add_iSup _ _
    rw [hrew]
    refine Ordinal.iSup_le fun n => ?_
    have hle : LOmTower + (eps0 * ω + (n : O)) ≤ LOmTower + delta (n + 1) := by
      unfold delta
      rw [add_assoc (eps0 * ω) 2 ((n + 1 : ℕ) : O)]
      apply add_le_add_right
      apply add_le_add_right
      have h1 : (n : O) ≤ ((n + 1 : ℕ) : O) := Nat.cast_le.mpr (Nat.le_succ n)
      exact h1.trans le_add_self
    exact hle.trans (Ordinal.le_iSup (fun k : ℕ => LOmTower + delta (k + 1)) n)
  · refine Ordinal.iSup_le fun k => ?_
    apply add_le_add_right
    unfold delta
    rw [add_assoc]
    apply add_le_add_right
    have : (2 : O) + ((k + 1 : ℕ) : O) = ((k + 3 : ℕ) : O) := by norm_cast; omega
    rw [this]
    exact (Ordinal.natCast_lt_omega0 (k + 3)).le

/-- **Main Theorem 5 (Reachability at `L_ω = ε₀ · ω^ω`):**
`Reach (ε₀ · ω^ω) (ε₀ · ω^ω + ε₀ · ω + ω)` holds unconditionally in ZFC! -/
theorem reach_LOmTower_add_omega : Reach LOmTower (LOmTower + (eps0 * ω + ω)) := by
  classical
  have hsh : Shape 0 (fun _ => LOmTower) (fun _ => LOmTower + (eps0 * ω + ω)) :=
    ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => le_self_add⟩
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  have hK : ∃ K : ℕ, ∀ z ∈ F, z < LOmTower + delta (K + 1) := by
    by_cases hne : F.Nonempty
    · have hmax : F.max' hne < LOmTower + (eps0 * ω + ω) := hlow _ (F.max'_mem hne)
      rw [LOmTower_add_omega_eq_iSup, Ordinal.lt_iSup_iff] at hmax
      obtain ⟨K, hK⟩ := hmax
      exact ⟨K, fun z hz => (F.le_max' z hz).trans_lt hK⟩
    · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hne⟩
  obtain ⟨K, hKF⟩ := hK
  obtain ⟨f, rf⟩ := (reach_LOmTower_add_delta K).respond F hKF
  exact ⟨f, rf.mono, rf.fix,
    fun i hi hmem => by obtain rfl := Nat.le_zero.mp hi; exact absurd (hlow _ hmem) (lt_irrefl _),
    rf.bound, rf.keep⟩

/-- **Main Theorem 6 (Unguarded interval above `L_ω = ε₀ · ω^ω`):**
No ordinal `t` with `L_ω ≤ t < L_ω + (ε₀ · ω + ω)` is guarded (hence not a `HardWallE` and not a `Wall`). -/
theorem not_guard_LOmTower_lt_add_omega {t : O} (hlo : LOmTower ≤ t)
    (hhi : t < LOmTower + (eps0 * ω + ω)) : ¬ Guard t t := by
  rintro ⟨V, tV, hV, gd⟩
  obtain ⟨f, rf⟩ := reach_LOmTower_add_omega.respond V (fun z hz => (hV z hz).trans_lt hhi)
  exact ((gd f (posMap_of_response rf)).trans_lt (rf.bound t tV)).not_ge hlo

theorem not_wall_LOmTower_lt_add_omega {t : O} (hlo : LOmTower ≤ t)
    (hhi : t < LOmTower + (eps0 * ω + ω)) : ¬ Wall t :=
  fun hW => not_guard_LOmTower_lt_add_omega hlo hhi hW.top

end LOmTowerSection

end LogicUnity.CrossRepo.GeminiClosureEWallTower

#print axioms LogicUnity.CrossRepo.GeminiClosureEWallTower.wall_WT
#print axioms LogicUnity.CrossRepo.GeminiClosureEWallTower.wall_DT_mul_add_iff
#print axioms LogicUnity.CrossRepo.GeminiClosureEWallTower.reach_LT_WT
#print axioms LogicUnity.CrossRepo.GeminiClosureEWallTower.not_guard_LT_lt_WT
#print axioms LogicUnity.CrossRepo.GeminiClosureEWallTower.wall_W2
#print axioms LogicUnity.CrossRepo.GeminiClosureEWallTower.not_guard_lOm_lt_W2
#print axioms LogicUnity.CrossRepo.GeminiClosureEWallTower.closedUnderD_LOmTower
#print axioms LogicUnity.CrossRepo.GeminiClosureEWallTower.reach_LOmTower_add_delta
#print axioms LogicUnity.CrossRepo.GeminiClosureEWallTower.reach_LOmTower_add_omega
#print axioms LogicUnity.CrossRepo.GeminiClosureEWallTower.not_guard_LOmTower_lt_add_omega
