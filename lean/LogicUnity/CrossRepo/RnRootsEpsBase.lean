import LogicUnity.CrossRepo.RnUpperWitnessBase
import LogicUnity.CrossRepo.RnDepthTwoBound

/-!
# `ε₁` is an open wall and reaches `ε₁·2` (pure R₂)

Lane: Claude, `Roots rows ε₁`.  Draft: `notes/drafts/I1-RN-ROOTS-EPS-draft.md`.
Setting: `presents (· ≤ 2) false rows` alone.

General laws:

* `cov_mono`, `pr_shift`, `cov_shift`: coverings of terms (`RnDepthTwo.Cov`) are monotone
  and move along an interval isomorphism `IsoBelow`.
* `exists_wall`: below an open wall that is a limit, hard walls are cofinal.
* **`reach_step`** (reach transfer): an additively principal open wall `X` reaches
  `X + D + 1` as soon as some open-wall limit `δ < X` reaches `δ + D`
  (and `[X, X + D] ≅ [δ, δ + D]`).  Copies of `[δ, δ + D]` sit at `H + δ` for the cofinal
  hard walls `H < X`; the top point `X + D` is matched by `δ + D`.
* **`tower_le_of_reach`** (root bound by the rank lemma): if `u < X` reaches an additively
  principal `X > P`, then every term covered below `X` above `1` has all its `ω`-exponential
  iterates `≤ u`.  The least such `u` (a root `ρ`) is an open wall with `[ρ, ρ+P] ≅ [ε₀, P]`;
  the relative shift copies every covering in `(1, y]` above `ρ + P + 1`, inside the reach of
  `ρ`, so `ρ` can `≤₁`-wrap it; the rank lemma then makes `ρ` divisible by `ω^(val t)`.

Consequences:

* **`openWall_of_principal`**: every additively principal `X` with `P < X ≤ ε₁` is an open
  wall (`≤₁`-minimal).  The seed term is "a `<₂`-pair, then a point", of value `ε₀ + 1`,
  whose iterates `ω^(ω^(…(ε₀+1)))` are cofinal in `ε₁`.
* **`reach_tower`**: `F η = ω^(ε₀+2+η)` reaches `F η + η` for every `η < ε₁`.
* **`eps_one_reach`**, **`eps_one_reach_two`**: `ε₁ ≤₁ ε₁ + c` for all `c < ε₁`, and
  `ε₁ ≤₁ ε₁·2` (the `k = 1` block of `Roots rows ε₁`).
-/

namespace LogicUnity.CrossRepo.RnRootsEps

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnSharedExact
open LogicUnity.CrossRepo.RnDepthTwo
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e
local notation "wT" => LogicUnity.CrossRepo.RnTopPoint.w

/-! ### 1. Coverings: monotonicity and transport -/

theorem cov_mono : ∀ (t : Tm) {u u' y y' : Ord}, Cov rows t u y → u' ≤ u → y ≤ y' →
    Cov rows t u' y'
  | .nil, _, _, _, _, h, hu, hy => hu.trans (h.trans hy)
  | .wrap _ r, _, _, _, _, ⟨z, ⟨x, hux, hCa, hx⟩, hCr⟩, hu, hy =>
      ⟨z, ⟨x, hu.trans_lt hux, hCa, hx⟩, cov_mono r hCr le_rfl hy⟩
  | .nest _ r, _, _, _, _, ⟨b, ⟨c, huc, hP⟩, hCr⟩, hu, hy =>
      ⟨b, ⟨c, hu.trans_lt huc, hP⟩, cov_mono r hCr le_rfl hy⟩

theorem offset_eq {Y p : Ord} (h : Y ≤ p) : Y + (p - Y) = p := Ordinal.add_sub_cancel_of_le h

theorem sub_mono {Y a b : Ord} (hYb : Y ≤ b) (h : a ≤ b) : a - Y ≤ b - Y :=
  Ordinal.sub_le.2 (h.trans (offset_eq hYb).ge)

/-- Nested pairs move along an interval isomorphism. -/
theorem pr_shift {X Y β : Ord} (hI : IsoBelow rows X Y β) :
    ∀ (j : ℕ) (a c : Ord), a ≤ c → c < β → Pr rows j (Y + a) (Y + c) → Pr rows j (X + a) (X + c)
  | 0, a, c, _, hc, ⟨hlt, h2⟩ =>
      ⟨(add_lt_add_iff_left X).2 ((add_lt_add_iff_left Y).1 hlt),
        (hI.row (Or.inr rfl) ((add_lt_add_iff_left Y).1 hlt).le hc).2 h2⟩
  | j + 1, a, c, hac, hc, ⟨⟨b', ⟨c', hc', hP⟩, hb'⟩, h2⟩ => by
      have hYc' : Y ≤ c' := le_self_add.trans hc'.le
      have hYb' : Y ≤ b' := hYc'.trans (Pr.lt hP).le
      have e1 := offset_eq hYc'
      have e2 := offset_eq hYb'
      have h1 : a < c' - Y := by
        rw [← e1] at hc'; exact (add_lt_add_iff_left Y).1 hc'
      have h3 : b' - Y < c := by
        rw [← e2] at hb'; exact (add_lt_add_iff_left Y).1 hb'
      have h4 : c' - Y ≤ b' - Y := sub_mono hYb' (Pr.lt hP).le
      rw [← e1, ← e2] at hP
      refine ⟨⟨X + (b' - Y), ⟨X + (c' - Y), (add_lt_add_iff_left X).2 h1,
        pr_shift hI j _ _ h4 (h3.trans hc) hP⟩, (add_lt_add_iff_left X).2 h3⟩, ?_⟩
      exact (hI.row (Or.inr rfl) hac hc).2 h2

/-- Coverings move along an interval isomorphism. -/
theorem cov_shift {X Y β : Ord} (hI : IsoBelow rows X Y β) :
    ∀ (t : Tm) (a c : Ord), a ≤ c → c < β → Cov rows t (Y + a) (Y + c) →
      Cov rows t (X + a) (X + c)
  | .nil, _, _, hac, _, _ => (add_le_add_iff_left X).2 hac
  | .wrap s r, a, c, _, hc, ⟨z, ⟨x, hux, hCa, hx⟩, hCr⟩ => by
      have hYx : Y ≤ x := le_self_add.trans hux.le
      have hxz : x ≤ z := hCa.le
      have hYz : Y ≤ z := hYx.trans hxz
      have hzc : z ≤ Y + c := hCr.le
      have e1 := offset_eq hYx
      have e2 := offset_eq hYz
      have h1 : a < x - Y := by rw [← e1] at hux; exact (add_lt_add_iff_left Y).1 hux
      have h2 : x - Y ≤ z - Y := sub_mono hYz hxz
      have h3 : z - Y ≤ c := by rw [← e2] at hzc; exact (add_le_add_iff_left Y).1 hzc
      rw [← e1, ← e2] at hCa hx
      rw [← e2] at hCr
      exact ⟨X + (z - Y), ⟨X + (x - Y), (add_lt_add_iff_left X).2 h1,
        cov_shift hI s _ _ h2 (h3.trans_lt hc) hCa,
        (hI.row (Or.inl rfl) h2 (h3.trans_lt hc)).2 hx⟩, cov_shift hI r _ _ h3 hc hCr⟩
  | .nest j r, a, c, _, hc, ⟨b, ⟨c₀, huc, hP⟩, hCr⟩ => by
      have hYc : Y ≤ c₀ := le_self_add.trans huc.le
      have hcb : c₀ ≤ b := (Pr.lt hP).le
      have hYb : Y ≤ b := hYc.trans hcb
      have hbc : b ≤ Y + c := hCr.le
      have e1 := offset_eq hYc
      have e2 := offset_eq hYb
      have h1 : a < c₀ - Y := by rw [← e1] at huc; exact (add_lt_add_iff_left Y).1 huc
      have h2 : c₀ - Y ≤ b - Y := sub_mono hYb hcb
      have h3 : b - Y ≤ c := by rw [← e2] at hbc; exact (add_le_add_iff_left Y).1 hbc
      rw [← e1, ← e2] at hP
      rw [← e2] at hCr
      exact ⟨X + (b - Y), ⟨X + (c₀ - Y), (add_lt_add_iff_left X).2 h1,
        pr_shift hI j _ _ h2 (h3.trans_lt hc) hP⟩, cov_shift hI r _ _ h3 hc hCr⟩

/-! ### 2. Hard walls below an open wall -/

/-- Below an open wall that is a limit, hard walls are cofinal. -/
theorem exists_wall (hR : presents (· ≤ 2) false rows) {X : Ord} (hX : OpenWall rows X)
    (hlim : ∀ o < X, o + 1 < X) {γ : Ord} (hγ : γ < X) :
    ∃ H, γ < H ∧ H < X ∧ HardWall rows H := by
  have L := RnKappaIndex.laws hR
  set g := γ + 1 with hg
  have hgX : g < X := hlim γ hγ
  set κ := RnKappaIndex.root (rows 1) g with hκ
  have hκg : rows 1 κ g := RnKappaIndex.root_mem L g
  have hκX : κ < X := (RnKappaIndex.root_le L g).trans_lt hgX
  have hb : RnKappaIndex.BoundedReach (rows 1) κ := ⟨X, hκX, hX κ hκX X le_rfl⟩
  obtain ⟨H, hH⟩ := RnKappaIndex.exists_isLh L (RnKappaIndex.closed hR) hb
  have hW : HardWall rows H := RnKappaIndex.wall_of_isLh L (RnKappaIndex.root_min L g) hH
  have hgH : g ≤ H := hH.2 hκg
  refine ⟨H, (lt_add_one γ).trans_le hgH, ?_, hW⟩
  by_contra hXH
  exact hX κ hκX X le_rfl
    (RnUpperWitness.rows1_between' hR hκX.le (not_lt.1 hXH) hH.1)

/-! ### 3. Reach transfer -/

/-- A limit that is not a successor. -/
theorem not_succ_of_principal {X : Ord} (hXap : IsPrincipal (· + ·) X) (hX1 : 1 < X) :
    ∀ z, z + 1 ≠ X := by
  intro z hz
  have hzX : z < X := by rw [← hz]; exact lt_add_one z
  exact (hXap hzX hX1).ne hz

/-- **Reach transfer.**  Let `X` be an additively principal open wall and `δ < X` an open
wall that is no successor and reaches `δ + D` (`D < X`).  Then `[X, X + D] ≅ [δ, δ + D]`
and `X` reaches `X + D + 1`. -/
theorem reach_step (hR : presents (· ≤ 2) false rows) {X δ D : Ord}
    (hX : OpenWall rows X) (hXap : IsPrincipal (· + ·) X) (hX1 : 1 < X)
    (hδ : OpenWall rows δ) (hδ0 : 0 < δ) (hδs : ∀ z, z + 1 ≠ δ) (hδX : δ < X) (hDX : D < X)
    (hreach : ∀ c ≤ D, rows 1 δ (δ + c)) :
    IsoBelow rows X δ (D + 1) ∧ rows 1 X (X + (D + 1)) := by
  have hXs := not_succ_of_principal hXap hX1
  have hX0 : 0 < X := zero_lt_one.trans hX1
  have hD1 : D + 1 < X := hXap hDX hX1
  have hwalls : ∀ c ≤ D + 1, ∀ γ < X, ∃ H, γ < H ∧ HardWall rows H ∧ H + δ + c ≤ X := by
    intro c hc γ hγ
    obtain ⟨H, h1, h2, h3⟩ := exists_wall hR hX (fun o ho => hXap ho hX1) hγ
    exact ⟨H, h1, h3, (hXap (hXap h2 hδX) (hc.trans_lt hD1)).le⟩
  have hiso : IsoBelow rows X δ (D + 1) := by
    refine iso_of_zero hR hX hδ fun c hc hI => ?_
    have h1X : rows 1 X (X + c) :=
      rows1_of_limit_walls hR hδ0 hX0 (hwalls c (hc.trans le_self_add)) hI
    refine ⟨iff_of_true h1X (hreach c hc), ?_⟩
    rcases eq_zero_or_pos c with rfl | hc0
    · simp only [add_zero]
      exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
    · rcases (Order.one_le_iff_pos.2 hc0).lt_or_eq with hc1 | hc1
      · refine iff_of_false ?_ ?_
        · exact not_rows2_of_reach hR hX ((add_lt_add_iff_left X).2 hc1)
            (fun z hz hzc => RnUpperWitness.rows1_between' hR hz hzc.le h1X)
        · exact not_rows2_of_reach hR hδ ((add_lt_add_iff_left δ).2 hc1)
            (fun z hz hzc => RnUpperWitness.rows1_between' hR hz hzc.le (hreach c hc))
      · subst hc1
        exact iff_of_false (RnAnFamily.not_rows2_succ_target hR hXs)
          (RnAnFamily.not_rows2_succ_target hR hδs)
  exact ⟨hiso, rows1_of_limit_walls hR hδ0 hX0 (hwalls (D + 1) le_rfl) hiso⟩

/-! ### 4. The root bound -/

/-- `ω`-exponential towers over a seed term. -/
def tw (t₀ : Tm) : ℕ → Tm
  | 0 => t₀
  | n + 1 => .wrap (tw t₀ n) .nil

theorem val_tw (t₀ : Tm) : ∀ n : ℕ, val (tw t₀ n) = (fun a => ω ^ a)^[n] (val t₀)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', ← val_tw t₀ n]
    simp [tw, val]

theorem P_eq' : P = wT + eT := P_eq_we

/-- **Root bound.**  If `u < X` reaches an additively principal `X > P` (with `u` below the
level bound `ε_ω`), every term covered in `(1, y₀]` with `y₀ < X` has all its exponential
iterates at most `u`. -/
theorem tower_le_of_reach (hR : presents (· ≤ 2) false rows) {X u y₀ : Ord} {t₀ : Tm}
    (hXap : IsPrincipal (· + ·) X) (hPX : P < X)
    (hu : u < X) (hlev : u < ε_ (ω ^ ((1 : ℕ) : Ord))) (huX : rows 1 u X)
    (hC : Cov rows t₀ 1 y₀) (hy₀ : y₀ < X) :
    nfp (fun a => ω ^ a) (val t₀) ≤ u := by
  have hP0 : 0 < P := P_pos
  have hX1 : 1 < X := by
    have : (1 : Ord) ≤ P := Order.one_le_iff_pos.2 hP0
    exact this.trans_lt hPX
  -- the root `ρ` of `X` below `X`
  set S : Set Ord := {v | v < X ∧ rows 1 v X} with hS
  have hSne : S.Nonempty := ⟨u, hu, huX⟩
  set ρ := sInf S with hρ
  have hρS : ρ ∈ S := csInf_mem hSne
  have hρu : ρ ≤ u := csInf_le' (show u ∈ S from ⟨hu, huX⟩)
  have hρX : ρ < X := hρS.1
  have hρXr : rows 1 ρ X := hρS.2
  have hρow : OpenWall rows ρ := by
    intro v hv z hz hvz
    have hvρ : rows 1 v ρ := RnUpperWitness.rows1_between' hR hv.le hz hvz
    have hvX : rows 1 v X := RnUpperWitness.rows1_trans' hR hvρ hρXr
    exact (not_lt.2 (csInf_le' (show v ∈ S from ⟨hv.trans hρX, hvX⟩))) hv
  have hreach : ∀ z, ρ ≤ z → z ≤ X → rows 1 ρ z := fun z h1 h2 =>
    RnUpperWitness.rows1_between' hR h1 h2 hρXr
  have hρ1 : 1 < ρ := by
    by_contra hle
    rcases Order.le_one_iff.1 (not_lt.1 hle) with h0 | h1
    · exact hardWall_zero hR ρ h0.le X (h0 ▸ hρX) hρXr
    · have : (0 : Ord) + 1 < X := by simpa using hX1
      exact not_rows1_succ hR this (by simpa [h1] using hρXr)
  have hρ0 : ρ ≠ 0 := (zero_lt_one.trans hρ1).ne'
  have hlevρ : ρ < ε_ (ω ^ ((1 : ℕ) : Ord)) := hρu.trans_lt hlev
  -- `[ρ, ρ + P] ≅ [ε₀, P]`
  have hPeq := P_eq'
  have hiso : IsoBelow rows ρ eT (wT + eT + 1) := by
    refine iso_of_zero hR hρow (openWall_e hR) fun c hc _ => ?_
    have hcP : c ≤ P := hPeq ▸ hc
    have hcX : ρ + c + 1 < X := hXap (hXap hρX (hcP.trans_lt hPX)) hX1
    refine ⟨iff_of_true (hreach _ le_self_add ((lt_add_one _).trans hcX).le) (rows1_e hR hc), ?_⟩
    rcases eq_zero_or_pos c with rfl | hc0
    · simp only [add_zero]
      exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
    · refine iff_of_false ?_ (not_rows2_e hR hc0)
      exact RnUpperWitness.not_rows2_of_reach_m hR le_rfl hlevρ (lt_add_pos ρ hc0)
        (hreach _ (le_self_add.trans le_self_add) (by simpa using hcX.le))
  -- the copy step
  have hstep : ∀ (t : Tm) (y : Ord), Cov rows t 1 y → y < X →
      Cov rows t ρ X ∧ ∃ y', y' < X ∧ Cov rows (.wrap t .nil) 1 y' := by
    intro t y hC hyX
    have h1y : (1 : Ord) ≤ y := hC.le
    set d := y - 1 with hd
    have hdy : 1 + d = y := offset_eq h1y
    have hdle : d ≤ y := Ordinal.sub_le_self y 1
    have hroom : ρ + P + 1 + y < X := hXap (hXap (hXap hρX hPX) hX1) hyX
    have hI2 := relative_shift hR hρow hiso (B := y)
      (fun z hz hz' => hreach z hz (hz'.trans hroom).le)
    have hC' : Cov rows t (1 + 0) (1 + d) := by simpa [hdy] using hC
    have hC2 := cov_shift hI2 t 0 d (zero_le : (0 : Ord) ≤ d) (Order.lt_add_one_iff.2 hdle) hC'
    rw [add_zero] at hC2
    have hK : ρ ≤ ρ + P + 1 := le_self_add.trans le_self_add
    have hyy : ρ + P + 1 + d < X := by
      exact ((add_le_add_iff_left _).2 hdle).trans_lt hroom
    have hC3 : Cov rows t ρ (ρ + P + 1 + d) := cov_mono t hC2 hK le_rfl
    refine ⟨cov_mono t hC3 le_rfl hyy.le, ρ + P + 1 + d, hyy, ?_⟩
    exact ⟨ρ + P + 1 + d, ⟨ρ, hρ1, hC3, hreach _ (hK.trans le_self_add) hyy.le⟩,
      (le_rfl : ρ + P + 1 + d ≤ ρ + P + 1 + d)⟩
  have htw : ∀ n : ℕ, ∃ y, y < X ∧ Cov rows (tw t₀ n) 1 y := by
    intro n
    induction n with
    | zero => exact ⟨y₀, hy₀, hC⟩
    | succ n ih =>
      obtain ⟨y, hyX, hCy⟩ := ih
      obtain ⟨y', hy', hC'⟩ := (hstep _ y hCy hyX).2
      exact ⟨y', hy', hC'⟩
  have hbound : ∀ n : ℕ, ω ^ val (tw t₀ n) ≤ ρ := by
    intro n
    obtain ⟨y, hyX, hCy⟩ := htw n
    have hcov := (hstep _ y hCy hyX).1
    exact Ordinal.le_of_dvd hρ0 (rank hR _ (tw t₀ n) rfl ρ X hρXr hcov)
  refine nfp_le fun n => ?_
  refine le_trans ?_ hρu
  rw [← val_tw]
  exact (right_le_opow _ one_lt_omega0).trans (hbound n)

/-! ### 5. Additively principal points below `ε₁` are open walls -/

/-- The seed: a `<₂`-pair and then a point. -/
def seed0 : Tm := .nest 0 (.wrap .nil .nil)

theorem val_seed0 : val seed0 = ε₀ + 1 := by simp [seed0, val]

theorem cov_seed0 (hR : presents (· ≤ 2) false rows) : Cov rows seed0 1 (P + 1) := by
  have hw1 : (1 : Ord) < wT := (Order.one_le_iff_pos.2 RnTopPoint.e_pos).trans_lt
    RnTopPoint.e_lt_w
  refine ⟨P, ⟨wT, hw1, ?_⟩, ?_⟩
  · exact ⟨by rw [P_eq']; exact lt_add_pos _ RnTopPoint.e_pos, by rw [P_eq']; exact rows2_w_P hR⟩
  · exact ⟨P + 1, ⟨P + 1, lt_add_one P, le_rfl, rows_refl hR one_pos (by decide) _⟩, le_rfl⟩

theorem nfp_seed0 : nfp (fun a => ω ^ a) (val seed0) = ε_ 1 := by
  rw [val_seed0]
  have h := epsilon_succ_eq_nfp 0
  rw [Order.succ_eq_add_one, Order.succ_eq_add_one, zero_add] at h
  exact h.symm

theorem eps_one_lt_level : ε_ 1 < ε_ (ω ^ ((1 : ℕ) : Ord)) := by
  rw [Nat.cast_one, opow_one]
  exact (veblen_right_strictMono 1) one_lt_omega0

/-- **Every additively principal `X` with `P < X ≤ ε₁` is an open wall.** -/
theorem openWall_of_principal (hR : presents (· ≤ 2) false rows) {X : Ord}
    (hXap : IsPrincipal (· + ·) X) (hPX : P < X) (hXE : X ≤ ε_ 1) : OpenWall rows X := by
  intro u hu y hy h
  have huX : rows 1 u X := RnUpperWitness.rows1_between' hR hu.le hy h
  have hP1X : P + 1 < X := hXap hPX ((Order.one_le_iff_pos.2 P_pos).trans_lt hPX)
  have := tower_le_of_reach hR hXap hPX hu ((hu.trans_le hXE).trans eps_one_lt_level) huX
    (cov_seed0 hR) hP1X
  rw [nfp_seed0] at this
  exact (not_lt.2 this) (hu.trans_le hXE)

/-! ### 6. Reach: the tower `ω^(ε₀+2+η)` and `ε₁` -/

/-- The family `F η = ω^(ε₀+2+η)`. -/
noncomputable def F (η : Ord) : Ord := ω ^ (ε₀ + 2 + η)

theorem P_lt_F (η : Ord) : P < F η := by
  have h0 : P < ω ^ (ε₀ + 2) := by
    rw [opow_add, omega0_opow_epsilon, P_eq']
    show ε₀ * ω + ε₀ < ε₀ * ω ^ (2 : Ord)
    rw [← mul_add_one]
    refine (mul_lt_mul_iff_right₀ (epsilon_pos 0)).2 ?_
    have hω2 : ω < ω ^ (2 : Ord) := by
      have := (opow_lt_opow_iff_right one_lt_omega0).2 (show (1 : Ord) < 2 by norm_num)
      rwa [opow_one] at this
    exact isPrincipal_add_omega0_opow 2 hω2 (one_lt_omega0.trans hω2)
  exact h0.trans_le (opow_le_opow_right omega0_pos le_self_add)

theorem F_principal (η : Ord) : IsPrincipal (· + ·) (F η) := isPrincipal_add_omega0_opow _

theorem F_lt_F {η η' : Ord} (h : η' < η) : F η' < F η :=
  (opow_lt_opow_iff_right one_lt_omega0).2 ((add_lt_add_iff_left _).2 h)

theorem eps_one_principal : IsPrincipal (· + ·) (ε_ 1) := by
  have hp := isPrincipal_add_omega0_opow (ε_ 1)
  rwa [omega0_opow_epsilon] at hp

theorem lt_eps_one_of {η : Ord} (hη : η < ε_ 1) : ε₀ + 2 + η < ε_ 1 := by
  have h0 : ε₀ < ε_ 1 := (veblen_right_strictMono 1) zero_lt_one
  have h2 : (2 : Ord) < ε_ 1 := by exact_mod_cast natCast_lt_epsilon 2 1
  exact eps_one_principal (eps_one_principal h0 h2) hη

theorem F_lt_eps_one {η : Ord} (hη : η < ε_ 1) : F η < ε_ 1 := by
  have h := (opow_lt_opow_iff_right one_lt_omega0).2 (lt_eps_one_of hη)
  rwa [omega0_opow_epsilon] at h

theorem one_lt_F (η : Ord) : 1 < F η :=
  (Order.one_le_iff_pos.2 P_pos).trans_lt (P_lt_F η)

theorem le_F (η : Ord) : η ≤ F η :=
  le_add_self.trans (right_le_opow (ε₀ + 2 + η) one_lt_omega0)

theorem P_lt_eps_one : P < ε_ 1 := (P_lt_F 0).trans (F_lt_eps_one (epsilon_pos 1))

theorem one_lt_eps_one : (1 : Ord) < ε_ 1 :=
  (Order.one_le_iff_pos.2 P_pos).trans_lt P_lt_eps_one

theorem openWall_F (hR : presents (· ≤ 2) false rows) {η : Ord} (hη : η < ε_ 1) :
    OpenWall rows (F η) :=
  openWall_of_principal hR (F_principal η) (P_lt_F η) (F_lt_eps_one hη).le

theorem F_not_succ (η : Ord) : ∀ z, z + 1 ≠ F η :=
  not_succ_of_principal (F_principal η) (one_lt_F η)

/-- **The tower reaches.** `F η = ω^(ε₀+2+η)` reaches `F η + η` for every `η < ε₁`. -/
theorem reach_tower (hR : presents (· ≤ 2) false rows) :
    ∀ η, η < ε_ 1 → ∀ c ≤ η, rows 1 (F η) (F η + c) := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
  intro hη
  have hstep : ∀ η' < η, rows 1 (F η) (F η + (η' + 1)) := fun η' hη' =>
    (reach_step hR (openWall_F hR hη) (F_principal η) (one_lt_F η)
      (openWall_F hR (hη'.trans hη)) (zero_lt_one.trans (one_lt_F η')) (F_not_succ η')
      (F_lt_F hη') (hη'.trans_le (le_F η)) (ih η' hη' (hη'.trans hη))).2
  have hlt : ∀ c < η, rows 1 (F η) (F η + c) := fun c hc =>
    RnUpperWitness.rows1_between' hR le_self_add
      ((add_le_add_iff_left _).2 (le_self_add : c ≤ c + 1)) (hstep c hc)
  intro c hc
  rcases hc.lt_or_eq with hc | rfl
  · exact hlt c hc
  · rcases eq_zero_or_pos c with h0 | hc0
    · rw [h0, add_zero]; exact rows_refl hR one_pos (by decide) _
    · by_cases hsucc : ∃ η', η' + 1 = c
      · obtain ⟨η', rfl⟩ := hsucc
        exact hstep η' (lt_add_one η')
      · refine RnUpperWitness.reach_closed_block hR (fun o ho => ?_) hc0 hlt
        rcases (Order.add_one_le_of_lt ho).lt_or_eq with h1 | h1
        · exact h1
        · exact absurd ⟨o, h1⟩ hsucc

/-- `ε₁` is an open wall (`≤₁`-minimal). -/
theorem eps_one_openWall (hR : presents (· ≤ 2) false rows) : OpenWall rows (ε_ 1) :=
  openWall_of_principal hR eps_one_principal P_lt_eps_one le_rfl

/-- **`[ε₁, ε₁ + c] ≅ [F c, F c + c]` and `ε₁ ≤₁ ε₁ + c + 1`** for every `c < ε₁`. -/
theorem eps_one_iso (hR : presents (· ≤ 2) false rows) {c : Ord} (hc : c < ε_ 1) :
    IsoBelow rows (ε_ 1) (F c) (c + 1) ∧ rows 1 (ε_ 1) (ε_ 1 + (c + 1)) :=
  reach_step hR (eps_one_openWall hR) eps_one_principal one_lt_eps_one (openWall_F hR hc)
    (zero_lt_one.trans (one_lt_F c)) (F_not_succ c) (F_lt_eps_one hc) hc (reach_tower hR c hc)

/-- **`ε₁ ≤₁ ε₁ + c`** for every `c < ε₁`. -/
theorem eps_one_reach (hR : presents (· ≤ 2) false rows) {c : Ord} (hc : c < ε_ 1) :
    rows 1 (ε_ 1) (ε_ 1 + c) :=
  RnUpperWitness.rows1_between' hR le_self_add
    ((add_le_add_iff_left _).2 (le_self_add : c ≤ c + 1)) (eps_one_iso hR hc).2

/-- **`ε₁ ≤₁ ε₁·2`.** -/
theorem eps_one_reach_two (hR : presents (· ≤ 2) false rows) : rows 1 (ε_ 1) (ε_ 1 * 2) := by
  have h2 : ε_ 1 * 2 = ε_ 1 + ε_ 1 := by
    rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
  rw [h2]
  exact RnUpperWitness.reach_closed_block hR (fun o ho => eps_one_principal ho one_lt_eps_one)
    (epsilon_pos 1) (fun c hc => eps_one_reach hR hc)

end LogicUnity.CrossRepo.RnRootsEps

#print axioms LogicUnity.CrossRepo.RnRootsEps.cov_shift
#print axioms LogicUnity.CrossRepo.RnRootsEps.reach_step
#print axioms LogicUnity.CrossRepo.RnRootsEps.tower_le_of_reach
#print axioms LogicUnity.CrossRepo.RnRootsEps.openWall_of_principal
#print axioms LogicUnity.CrossRepo.RnRootsEps.reach_tower
#print axioms LogicUnity.CrossRepo.RnRootsEps.eps_one_iso
#print axioms LogicUnity.CrossRepo.RnRootsEps.eps_one_reach_two
