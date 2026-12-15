import LogicUnity.CrossRepo.RnRootKExact
import LogicUnity.CrossRepo.RnSharedCalibrationLaws

/-!
# The root step: least roots reaching `· + D + n` above a calibrated root

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-ROOTK-draft.md`.
Setting: `presents (· ≤ 2) false rows` alone.

A-R1045's `Level` step, with the base `ε₀` replaced by any calibrated root.

* `Tower rows Y D t Q`: `Y` is the least point with `Y ≤₁ Y + D`, its reach is exactly
  `Y + D` (a hard wall), it is an open wall and no row-two source inside its reach; and a
  type-invariant class `Q` of labellings of `0..t` witnesses this (every `Q`-labelling has
  a root `ρ ≤ g 0` with `ρ ≤₁ g t` and `ρ + D ≤ g t`; one `Q`-labelling sits on `[Y, Y+D]`).
* **`Tower.step`**: then `X = (Y + D)·ω` satisfies `Tower X (D+1) (t+1) Q'`.  So `X` is the
  least point with `X ≤₁ X + D + 1`, and `lh(X) = X + D + 1`; also `[X, X+D] ≅ [Y, Y+D]`.
* `tower_base`: `Tower (R_k) (T_k) (3k) (SCw k)` for every `k ≥ 1`.
* **`rk_isLeast`, `rk_isLh`**: with `r k 0 = R_k`, `r k (n+1) = (r k n + T_k + n)·ω`,
  `r k n` is the least `X` with `X ≤₁ X + T_k + n`, and `lh(r k n) = r k n + T_k + n`.
* **`rk_eq`**: for `k ≥ 2`, `r k n = R_k·ω^n`; `rk_one`: `r 1 n = ε₀·ω^(n+1)` for `n ≥ 1`
  (A-R1045's `W n`).
-/

namespace LogicUnity.CrossRepo.RnRootK

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnSharedExact
open LogicUnity.CrossRepo.RnKappaIndex (rows1_trans Min1 IsLh root root_mem root_le_of root_min laws)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between shift_down chain_lt chain_le exists_mul_above
  mul_nat_lt_mul_omega mul_omega_not_succ hardWall_mul Walls isoE_of_walls ge_mul_omega
  not_rows2_succ_target IsoBelow.mono mul_omega_of_le_two)
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e
local notation "wT" => LogicUnity.CrossRepo.RnTopPoint.w

/-! ### 1. Offsets keep the type -/

/-- Labels in `[Y, Y + β)` and their offsets from `X` have the same type when
`[X, X + β) ≅ [Y, Y + β)`. -/
theorem sameType_offset (hR : presents (· ≤ 2) false rows) {X Y β : Ord}
    (hI : IsoBelow rows X Y β) {N : ℕ} {g : ℕ → Ord}
    (hg : ∀ i < N, Y ≤ g i ∧ g i < Y + β) :
    SameType rows N g (fun i => X + (g i - Y)) := by
  apply sameType_of_rows
  intro i hi j hj
  have ei : Y + (g i - Y) = g i := Ordinal.add_sub_cancel_of_le (hg i hi).1
  have ej : Y + (g j - Y) = g j := Ordinal.add_sub_cancel_of_le (hg j hj).1
  have bj : g j - Y < β := sub_lt_of_lt_add' (hg j hj).1 (hg j hj).2
  have hle_iff : g i ≤ g j ↔ X + (g i - Y) ≤ X + (g j - Y) := by
    rw [add_le_add_iff_left]
    conv_lhs => rw [← ei, ← ej]
    exact add_le_add_iff_left Y
  refine ⟨hle_iff, fun k hk => ?_⟩
  by_cases hle : g i - Y ≤ g j - Y
  · rw [hI.row hk hle bj, ei, ej]
  · have hn : ¬ g i ≤ g j := fun h => hle (by rw [← add_le_add_iff_left Y, ei, ej]; exact h)
    exact iff_of_false (fun h => hn (rows_le hR (by omega) h))
      (fun h => hn (hle_iff.2 (rows_le hR (by omega) h)))

/-! ### 2. The tower invariant and its step -/

/-- A calibrated root `Y` with reach offset `D`, witnessed by the class `Q` on `0..t`. -/
structure Tower (rows : Rows) (Y D : Ord) (t : ℕ) (Q : (ℕ → Ord) → Prop) : Prop where
  pos : 0 < Y
  open_ : OpenWall rows Y
  reach : ∀ c ≤ D, rows 1 Y (Y + c)
  nr2 : ∀ c, 0 < c → c ≤ D → ¬ rows 2 Y (Y + c)
  least : ∀ X, rows 1 X (X + D) → Y ≤ X
  wall : HardWall rows (Y + D)
  room : P ≤ Y + D
  inv : ∀ u w, SameType rows (t + 1) u w → (Q u ↔ Q w)
  mono : ∀ g, Q g → ∀ i ≤ t, g 0 ≤ g i ∧ g i ≤ g t
  lower : ∀ g, Q g → ∃ ρ ≤ g 0, rows 1 ρ (g t) ∧ ρ + D ≤ g t
  exists_ : ∃ g, Q g ∧ g 0 = Y ∧ g t ≤ Y + D

/-- The class one level up: one more point, reached from the root. -/
def Qstep (rows : Rows) (Q : (ℕ → Ord) → Prop) (t : ℕ) (g : ℕ → Ord) : Prop :=
  Q g ∧ g t < g (t + 1) ∧ rows 1 (g 0) (g (t + 1))

section Step

variable {Y D : Ord} {t : ℕ} {Q : (ℕ → Ord) → Prop}

/-- An open wall reaching all of `[X, X + c]` is no row-two source of `X + c`, `c > 0`,
provided it is not a successor. -/
theorem nr2_of_reach (hR : presents (· ≤ 2) false rows) {X : Ord} (hX : OpenWall rows X)
    (hns : ∀ z, z + 1 ≠ X) {c : Ord} (hc0 : 0 < c)
    (hreach : ∀ c' ≤ c, rows 1 X (X + c')) : ¬ rows 2 X (X + c) := by
  rcases lt_or_ge 1 c with h1 | h1
  · refine not_rows2_of_reach hR hX ((add_lt_add_iff_left X).2 h1) fun z hz hzc => ?_
    have e : X + (z - X) = z := Ordinal.add_sub_cancel_of_le hz
    rw [← e]
    exact hreach _ (by rw [← add_le_add_iff_left X, e]; exact hzc.le)
  · have hc1 : c = 1 := le_antisymm h1 (by simpa using Order.add_one_le_of_lt hc0)
    subst hc1
    exact not_rows2_succ_target hR hns

theorem Tower.step (hR : presents (· ≤ 2) false rows) (T : Tower rows Y D t Q) :
    Tower rows ((Y + D) * ω) (D + 1) (t + 1) (Qstep rows Q t) := by
  set H := Y + D with hHdef
  set X := H * ω with hXdef
  have hH0 : 0 < H := T.pos.trans_le le_self_add
  have hk : ∀ γ < X, ∃ k : ℕ, γ < H * k ∧ HardWall rows (H * k) ∧ H * k + H + 1 ≤ X := by
    intro γ hγ
    obtain ⟨k, hk⟩ := exists_mul_above hγ
    refine ⟨k, hk, hardWall_mul hR T.wall k, ?_⟩
    rw [← mul_add_one, ← Nat.cast_succ]
    exact Order.add_one_le_of_lt (mul_nat_lt_mul_omega hH0 _)
  have hWalls : Walls rows X := by
    intro γ hγ
    obtain ⟨k, hγk, hwall, hroom⟩ := hk γ hγ
    exact ⟨H * k, hγk, hwall,
      (((add_le_add_iff_left _).2 T.room).trans_lt (lt_add_one _)).trans_le hroom⟩
  have hX0 : 0 < X := mul_pos hH0 omega0_pos
  have hopen := hWalls.openWall
  have hiso := isoE_of_walls hR hX0 hWalls
  have hns : ∀ z, z + 1 ≠ X := mul_omega_not_succ hH0
  have hwallsδ : ∀ c ≤ D + 1, ∀ γ < X, ∃ K, γ < K ∧ HardWall rows K ∧ K + Y + c ≤ X := by
    intro c hc γ hγ
    obtain ⟨k, hγk, hwall, hroom⟩ := hk γ hγ
    refine ⟨H * k, hγk, hwall, le_trans ?_ hroom⟩
    rw [add_assoc, add_assoc, hHdef, add_assoc Y D]
    exact (add_le_add_iff_left _).2 ((add_le_add_iff_left _).2 hc)
  have hreach_of : ∀ c ≤ D + 1, IsoBelow rows X Y c → rows 1 X (X + c) := fun c hc hI =>
    rows1_of_limit_walls hR T.pos hX0 (hwallsδ c hc) hI
  -- `[X, X + D] ≅ [Y, Y + D]`
  have hisoXY : IsoBelow rows X Y (D + 1) := by
    apply iso_of_zero hR hopen T.open_
    intro c hc hI
    have hcD : c ≤ D + 1 := hc.trans le_self_add
    refine ⟨iff_of_true (hreach_of c hcD hI) (T.reach c hc), ?_⟩
    rcases eq_zero_or_pos c with rfl | hc0
    · simp only [add_zero]
      exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
    · refine iff_of_false (nr2_of_reach hR hopen hns hc0 fun c' hc' => ?_) (T.nr2 c hc0 hc)
      exact hreach_of c' (hc'.trans hcD) (IsoBelow.mono hI hc')
  have hreach : ∀ c ≤ D + 1, rows 1 X (X + c) := fun c hc =>
    hreach_of c hc (IsoBelow.mono hisoXY hc)
  have hnr2 : ∀ c, 0 < c → c ≤ D + 1 → ¬ rows 2 X (X + c) := fun c hc0 hc =>
    nr2_of_reach hR hopen hns hc0 fun c' hc' => hreach c' (hc'.trans hc)
  -- least root
  have hleast : ∀ X', rows 1 X' (X' + (D + 1)) → X ≤ X' := by
    intro X' hX'
    let Q1 : (ℕ → Ord) → Prop := fun g => g 1 = g 0 + (D + 1) ∧ rows 1 (g 0) (g 1)
    have hshift : ∀ K g, HardWall rows K → (∀ i ≤ 1, K ≤ g i) → Q1 g →
        Q1 (fun i => g i - K) := by
      rintro K g hK hKg ⟨h1, h2⟩
      have h0 := hKg 0 (by omega)
      refine ⟨by simp only; rw [h1, add_sub_comm' h0], ?_⟩
      exact (shift_down hR hK (Or.inl rfl) h0 (by rw [h1]; exact le_self_add)).2 h2
    have hfit : ∀ g, Q1 g → g 1 ≤ H → False := by
      rintro g ⟨h1, h2⟩ hle
      have hD : rows 1 (g 0) (g 0 + D) :=
        rows1_between hR le_self_add (by rw [h1]; exact (add_le_add_iff_left _).2 le_self_add) h2
      have hY := T.least _ hD
      have : H + 1 ≤ g 1 := by
        rw [h1, ← add_assoc, hHdef]; exact add_le_add (add_le_add hY le_rfl) le_rfl
      exact (not_le.2 (lt_add_one H)) (this.trans hle)
    let g : ℕ → Ord := fun i => if i = 0 then X' else X' + (D + 1)
    have hQ : Q1 g := by
      refine ⟨by simp [g], ?_⟩
      simp only [g, if_pos rfl, if_neg one_ne_zero]
      exact hX'
    have hle : ∀ i ≤ 1, g 0 ≤ g i := by
      intro i _; by_cases hi : i = 0
      · simp [g, hi]
      · simp [g, hi]
    have := ge_mul_omega hR T.wall hshift hfit hQ hle hQ.2
    simpa [g] using this
  -- the class one level up
  have hlower : ∀ g, Qstep rows Q t g → ∃ ρ ≤ g 0, rows 1 ρ (g (t + 1)) ∧
      ρ + (D + 1) ≤ g (t + 1) := by
    rintro g ⟨hQ, hlt, h1⟩
    obtain ⟨ρ, hρ, hρ1, hρD⟩ := T.lower g hQ
    have hρ0 : rows 1 ρ (g 0) := rows1_between hR hρ ((T.mono g hQ t le_rfl).1) hρ1
    refine ⟨ρ, hρ, rows1_trans hR hρ0 h1, ?_⟩
    rw [← add_assoc]
    exact (add_le_add hρD le_rfl).trans (Order.add_one_le_of_lt hlt)
  have hmono : ∀ g, Qstep rows Q t g → ∀ i ≤ t + 1, g 0 ≤ g i ∧ g i ≤ g (t + 1) := by
    rintro g ⟨hQ, hlt, -⟩ i hi
    rcases (Nat.lt_succ_iff.1 (Nat.lt_succ_of_le hi)).lt_or_eq with h | rfl
    · have := T.mono g hQ i (by omega)
      exact ⟨this.1, this.2.trans hlt.le⟩
    · exact ⟨(T.mono g hQ t le_rfl).1.trans hlt.le, le_rfl⟩
  have hinv : ∀ u w, SameType rows (t + 1 + 1) u w →
      (Qstep rows Q t u ↔ Qstep rows Q t w) := by
    intro u w hT
    have hQ := T.inv u w (hT.mono (by omega))
    have hord := (hT t (by omega) (t + 1) (by omega)).1
    have hord' := (hT (t + 1) (by omega) t (by omega)).1
    have h1 := hT.row (i := 0) (j := t + 1) (by omega) (by omega) (Or.inl rfl)
    simp only [Qstep]
    rw [hQ, h1, ← not_le, ← not_le, hord']
  have hexists : ∃ g, Qstep rows Q t g ∧ g 0 = X ∧ g (t + 1) ≤ X + (D + 1) := by
    obtain ⟨g, hQ, hg0, hgt⟩ := T.exists_
    let g' : ℕ → Ord := fun i => if i ≤ t then X + (g i - Y) else X + (D + 1)
    have hrange : ∀ i < t + 1, Y ≤ g i ∧ g i < Y + (D + 1) := by
      intro i hi
      have := T.mono g hQ i (by omega)
      refine ⟨hg0 ▸ this.1, ?_⟩
      rw [← add_assoc]
      exact (this.2.trans hgt).trans_lt (lt_add_one _)
    have hT := sameType_offset hR hisoXY hrange
    have hT' : SameType rows (t + 1) g g' := by
      intro i hi j hj
      have ei : g' i = X + (g i - Y) := if_pos (by omega)
      have ej : g' j = X + (g j - Y) := if_pos (by omega)
      rw [ei, ej]; exact hT i hi j hj
    have hQ' : Q g' := (T.inv g g' hT').1 hQ
    have hg'0 : g' 0 = X := by
      simp only [g', if_pos (Nat.zero_le t), hg0, Ordinal.sub_self, add_zero]
    have hg't : g' t = X + (g t - Y) := if_pos le_rfl
    have hg't1 : g' (t + 1) = X + (D + 1) := if_neg (by omega)
    refine ⟨g', ⟨hQ', ?_, ?_⟩, hg'0, hg't1.le⟩
    · rw [hg't, hg't1, add_lt_add_iff_left]
      have : g t - Y ≤ D := by
        rw [← add_le_add_iff_left Y, Ordinal.add_sub_cancel_of_le (hg0 ▸ (T.mono g hQ t le_rfl).1)]
        exact hgt
      exact this.trans_lt (lt_add_one D)
    · rw [hg'0, hg't1]; exact hreach _ le_rfl
  -- the wall `X + D + 1`: least top of the class one level up
  have hleastTop : IsLeast {x | ∃ g, Qstep rows Q t g ∧ g (t + 1) = x} (X + (D + 1)) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨g, hg, hg0, hgt⟩ := hexists
      refine ⟨g, hg, le_antisymm hgt ?_⟩
      obtain ⟨ρ, hρ, hρ1, hρD⟩ := hlower g hg
      have hρX : X ≤ ρ := hleast ρ (rows1_between hR le_self_add hρD hρ1)
      exact (add_le_add hρX le_rfl).trans hρD
    · rintro x ⟨g, hg, rfl⟩
      obtain ⟨ρ, -, hρ1, hρD⟩ := hlower g hg
      exact (add_le_add (hleast ρ (rows1_between hR le_self_add hρD hρ1)) le_rfl).trans hρD
  have hwall : HardWall rows (X + (D + 1)) :=
    RnSharedCalibration.hardWall_of_isLeast hR (t := t + 1) (Qstep rows Q t) hinv
      (fun g hg i hi => (hmono g hg i hi).2) hleastTop
  exact ⟨hX0, hopen, hreach, hnr2, hleast, hwall,
    T.room.trans ((show H ≤ X by
      simpa using mul_le_mul_right (Order.one_le_iff_pos.2 omega0_pos) H).trans le_self_add),
    hinv, hmono, hlower, hexists⟩

end Step

/-! ### 3. The base: the least shared root -/

theorem scw_inv (k : ℕ) : ∀ u w, SameType rows (3 * k + 1) u w → (SCw rows k u ↔ SCw rows k w) := by
  intro u w hT
  have ho : ∀ i, i < 3 * k → (u i < u (i + 1) ↔ w i < w (i + 1)) := fun i hi => by
    rw [← not_le, ← not_le, (hT (i + 1) (by omega) i (by omega)).1]
  have h1 := hT.row (i := 0) (j := 3 * k) (by omega) (by omega) (Or.inl rfl)
  have h2 : ∀ q, q < k → (rows 2 (u (3 * q + 2)) (u (3 * q + 3)) ↔
      rows 2 (w (3 * q + 2)) (w (3 * q + 3))) := fun q hq =>
    hT.row (by omega) (by omega) (Or.inr rfl)
  simp only [SCw]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨fun i hi => (ho i hi).1 (a i hi), h1.1 b, fun q hq => (h2 q hq).1 (c q hq)⟩
  · rintro ⟨a, b, c⟩
    exact ⟨fun i hi => (ho i hi).2 (a i hi), h1.2 b, fun q hq => (h2 q hq).2 (c q hq)⟩

/-- An open wall reaching `X + Bw k` carries an `SCw` labelling on `[X, X + Bw k]`. -/
theorem exists_scw (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) {X : Ord}
    (hX : OpenWall rows X) (h : rows 1 X (X + Bw k)) :
    ∃ g, SCw rows k g ∧ g 0 = X ∧ g (3 * k) ≤ X + Bw k := by
  have hreach : ∀ z, X ≤ z → z ≤ X + Bw k → rows 1 X z := fun z hz hzc =>
    rows1_between hR hz hzc h
  have hXP : X + P ≤ X + Bw k := (add_le_add_iff_left X).2 (P_le_Bw hk)
  have hI : IsoBelow rows X eT (wT + eT + 1) := by
    rw [← P_eq_we]
    exact epoch_iso hR hX le_rfl (fun z hz hzc => hreach z hz (hzc.trans hXP))
  let e : ℕ → Ord := fun i => if i = 0 then X else X + mu k (i - 1)
  have es : ∀ i, i ≠ 0 → e i = X + mu k (i - 1) := fun i hi => if_neg hi
  have hmu_pos : ∀ i, 0 < mu k i := by
    intro i
    by_cases hi : i < 3 * k
    · exact lt_of_le_of_lt (by simp) (mu_block_gt hi)
    · exact lt_of_le_of_lt (by simp) (mu_tail_gt (k := k) (i := i) (by omega))
  have htop : e (3 * k) = X + Bw k := by
    rw [es _ (by omega)]
    have := mu_top hk 0
    simp only [Nat.cast_zero, add_zero] at this
    rw [this]
  refine ⟨e, ⟨fun i _ => ?_, ?_, fun q hq => ?_⟩, if_pos rfl, htop.le⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [show e 0 = X from if_pos rfl, es 1 (by omega)]
      exact lt_add_pos X (hmu_pos _)
    · rw [es i (by omega), es (i + 1) (by omega)]
      exact (add_lt_add_iff_left X).2 (mu_lt (by omega))
  · rw [show e 0 = X from if_pos rfl, htop]; exact h
  · rw [es _ (by omega), es _ (by omega), show 3 * q + 2 - 1 = 3 * q + 1 by omega,
      show 3 * q + 3 - 1 = 3 * q + 2 by omega, mu_block (by omega), mu_block (by omega),
      show (3 * q + 1) / 3 = q by omega, show (3 * q + 2) / 3 = q by omega,
      show (3 * q + 1) % 3 = 1 by omega, show (3 * q + 2) % 3 = 2 by omega]
    exact (unit_rows hR hX hreach hI hq le_rfl (show 1 ≤ 2 by omega) (by omega)).2 rfl rfl

/-- Every `SCw` labelling has a root `ρ ≤ g 0` reaching its top with `ρ + Bw k ≤` top. -/
theorem scw_lower (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) {g : ℕ → Ord}
    (hg : SCw rows k g) : ∃ ρ ≤ g 0, rows 1 ρ (g (3 * k)) ∧ ρ + Bw k ≤ g (3 * k) := by
  set ρ := root (rows 1) (g (3 * k))
  have hρ1 : rows 1 ρ (g (3 * k)) := root_mem (laws hR) _
  have hρ0 : ρ ≤ g 0 := root_le_of hg.2.1
  have hmin : Min1 (rows 1) ρ := root_min (laws hR) _
  have hOW : OpenWall rows ρ := fun u hu y hy h =>
    hmin u hu (rows1_between hR hu.le hy h)
  have hreach : ∀ z, ρ ≤ z → z ≤ g (3 * k) → rows 1 ρ z := fun z hz hzc =>
    rows1_between hR hz hzc hρ1
  have hmono := hg.1
  have hρ1' : ρ < g 1 := hρ0.trans_lt (hmono 0 (by omega))
  have hRP := reach_P hR hOW hreach (hρ1'.trans (chain_lt hmono (show 1 < 2 by omega) (by omega)))
    (chain_lt hmono (show 2 < 3 by omega) (by omega)) (chain_le hmono (by omega) le_rfl)
    (by simpa using hg.2.2 0 hk)
  have := pairs_lower hR hOW hreach hRP hmono hρ1' hg.2.2 le_rfl (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega, show 3 * (k - 1) + 3 = 3 * k by omega] at this
  exact ⟨ρ, hρ0, hρ1, this⟩

theorem rootMin_not_succ (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    ∀ z, z + 1 ≠ rootMin rows k := by
  intro z hz
  have hl := (rootMin_isLimitOfHardWalls hR hk)
  obtain ⟨H, hzH, hHR, -⟩ := hl.2 z (by rw [← hz]; exact lt_add_one z)
  rw [← hz] at hHR
  exact (not_le.2 hHR) (Order.add_one_le_of_lt hzH)

/-- **Base.** `Tower (R_k) (T_k) (3k) (SCw k)` for every `k ≥ 1`. -/
theorem tower_base (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    Tower rows (rootMin rows k) (Bw k) (3 * k) (SCw rows k) := by
  have hreach0 := (rootMin_isLeast hR hk).1
  change rows 1 (rootMin rows k) (rootMin rows k + Bw k) at hreach0
  have hOW := openWall_rootMin hR hk
  have hreach : ∀ c ≤ Bw k, rows 1 (rootMin rows k) (rootMin rows k + c) := fun c hc =>
    rows1_between hR le_self_add ((add_le_add_iff_left _).2 hc) hreach0
  refine ⟨RnFirstPairWitness.eps_pos.trans_le (eps_le_rootMin hR hk), hOW, hreach,
    fun c hc0 hc => nr2_of_reach hR hOW (rootMin_not_succ hR hk) hc0
      (fun c' hc' => hreach c' (hc'.trans hc)),
    fun X hX => (rootMin_isLeast hR hk).2 hX, ?_, ?_, scw_inv k, ?_, ?_, ?_⟩
  · have hW := value_hardWall hR k 0
    rwa [value_zero hR hk] at hW
  · exact (P_le_Bw hk).trans le_add_self
  · intro g hg i hi
    exact ⟨chain_le hg.1 (Nat.zero_le _) hi, chain_le hg.1 hi le_rfl⟩
  · exact fun g hg => scw_lower hR hk hg
  · exact exists_scw hR hk hOW hreach0

/-! ### 4. The ladder above `R_k` -/

/-- `r k n`: `r k 0 = R_k`, `r k (n+1) = (r k n + T_k + n)·ω`. -/
noncomputable def rk (rows : Rows) (k : ℕ) : ℕ → Ord
  | 0 => rootMin rows k
  | n + 1 => (rk rows k n + (Bw k + n)) * ω

/-- The class at level `n`. -/
def Qk (rows : Rows) (k : ℕ) : ℕ → (ℕ → Ord) → Prop
  | 0 => SCw rows k
  | n + 1 => Qstep rows (Qk rows k n) (3 * k + n)

theorem tower_rk (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    ∀ n : ℕ, Tower rows (rk rows k n) (Bw k + n) (3 * k + n) (Qk rows k n)
  | 0 => by simpa [rk, Qk] using tower_base hR hk
  | n + 1 => by
    have := (tower_rk hR hk n).step hR
    simpa [rk, Qk, Nat.cast_succ, add_assoc] using this

/-- **`r k n` is the least `X` with `X ≤₁ X + T_k + n`.** -/
theorem rk_isLeast (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    IsLeast {X | rows 1 X (X + (Bw k + n))} (rk rows k n) :=
  ⟨(tower_rk hR hk n).reach _ le_rfl, fun X hX => (tower_rk hR hk n).least X hX⟩

/-- **`lh(r k n) = r k n + T_k + n`**, a hard wall. -/
theorem rk_isLh (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    IsLh (rows 1) (rk rows k n) (rk rows k n + (Bw k + n)) := by
  have T := tower_rk hR hk n
  exact ⟨T.reach _ le_rfl, fun y hy => not_lt.1 fun hlt => T.wall _ le_self_add y hlt hy⟩

/-- `P·ω ≤ R_k` for `k ≥ 2`. -/
theorem P_omega_le_rootMin (hR : presents (· ≤ 2) false rows) : ∀ {k : ℕ}, 2 ≤ k →
    P * ω ≤ rootMin rows k
  | 2, _ => by
    apply wall_mul_omega_le_rootMin hR (by omega) (hardWall_P hR)
    exact (Bw_strictMono (show 1 < 2 by omega)).trans_le' (by rw [Bw_one]) |>.trans_le le_add_self
  | k + 3, _ => (P_omega_le_rootMin hR (show 2 ≤ k + 2 by omega)).trans
      (rootMin_mono hR (by omega))

theorem Bw_add_nat_lt_succ (k n : ℕ) : Bw k + (n : Ord) < Bw (k + 1) :=
  (add_lt_add_iff_left (Bw k)).2 (show (n : Ord) < P from
    (natCast_lt_omega0 n).trans_le ((omega0_lt_epsilon 0).le.trans e_le_P))

theorem Bw_add_nat_lt (k n : ℕ) : Bw k + (n : Ord) < P * ω := by
  refine (Bw_add_nat_lt_succ k n).trans ?_
  rw [RnIndexCalibration.Bw_eq_mul]
  exact mul_nat_lt_mul_omega (RnTopPoint.e_pos.trans_le e_le_P) _

/-- For one pair the recurrence coincides with the previously calibrated A family. -/
theorem rk_one_W (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    rk rows 1 n = RnAnFamily.W n := by
  induction n with
  | zero => exact rootMin_one hR
  | succ n ih =>
    rw [rk, ih, Bw_one]
    rfl

theorem rk_one (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    rk rows 1 (n + 1) = ε₀ * ω ^ (n + 2) := by
  rw [rk_one_W hR, RnAnFamily.W_succ_eq]

/-- **For `k ≥ 2`, `r k n = R_k·ω^n`.** -/
theorem rk_eq (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 2 ≤ k) :
    ∀ n : ℕ, rk rows k n = rootMin rows k * ω ^ n
  | 0 => by simp [rk]
  | n + 1 => by
    rw [rk, rk_eq hR hk n, pow_succ, ← mul_assoc]
    apply mul_omega_of_le_two le_self_add
    refine (add_le_add_iff_left _).2 (le_of_lt ?_)
    calc Bw k + (n : Ord) < P * ω := Bw_add_nat_lt k n
      _ ≤ rootMin rows k := P_omega_le_rootMin hR hk
      _ ≤ rootMin rows k * ω ^ n := by
        simpa using mul_le_mul_right (Order.one_le_iff_pos.2 (opow_pos (n : Ord) omega0_pos)) _

/-- All the finite offsets at level k fit inside the next serial block. -/
theorem rk_le_next (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    rk rows k n ≤ rootMin rows (k + 1) :=
  (rk_isLeast hR hk n).2 (rows1_between hR le_self_add
    ((add_le_add_iff_left _).2 (Bw_add_nat_lt_succ k n).le)
    (rootMin_isLeast hR (Nat.succ_pos k)).1)

/-- Taking the supremum of the finite steps improves the factor ω to ω^ω. -/
theorem rootMin_succ_ge_omega_pow (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) :
    rootMin rows k * ω ^ ω ≤ rootMin rows (k + 1) := by
  have bound (n : ℕ) : rootMin rows k * ω ^ n ≤ rk rows k n := by
    induction n with
    | zero => simp [rk]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, rk]
      exact mul_le_mul' (ih.trans le_self_add) le_rfl
  apply le_of_not_gt
  intro h
  obtain ⟨c, hc, hlt⟩ := (lt_mul_iff_of_isSuccLimit
    (isSuccLimit_opow one_lt_omega0 isSuccLimit_omega0)).1 h
  obtain ⟨i, hi, hci⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).1 hc
  obtain ⟨m, rfl⟩ := lt_omega0.1 hi
  rw [opow_natCast] at hci
  exact (not_le.2 hlt) ((mul_le_mul' le_rfl hci.le).trans ((bound m).trans (rk_le_next hR hk m)))

end LogicUnity.CrossRepo.RnRootK

#print axioms LogicUnity.CrossRepo.RnRootK.Tower.step
#print axioms LogicUnity.CrossRepo.RnRootK.tower_base
#print axioms LogicUnity.CrossRepo.RnRootK.rk_isLeast
#print axioms LogicUnity.CrossRepo.RnRootK.rk_isLh
#print axioms LogicUnity.CrossRepo.RnRootK.rk_eq
#print axioms LogicUnity.CrossRepo.RnRootK.rk_one
#print axioms LogicUnity.CrossRepo.RnRootK.rootMin_succ_ge_omega_pow
