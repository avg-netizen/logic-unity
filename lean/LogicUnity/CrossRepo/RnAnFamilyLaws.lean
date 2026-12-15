import LogicUnity.CrossRepo.RnTopPointUnconditional

/-!
# General laws for the `A n` family (pure R₂)

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-AN-FAMILY-draft.md`.
Setting: `presents (· ≤ 2) false rows` and nothing else.  `e = ε₀`, `w = ε₀·ω`,
`P = w + e = ε₀·(ω+1)`.

* `shift_down`: translating labels down by a hard wall below them keeps rows one and two.
* `hardWall_mul`: `H·k` is a hard wall for a hard wall `H`.
* **`ge_mul_omega` (block law):** if `H` is a hard wall and no labelling with property `Q`
  (closed under translation down by hard walls) fits under `H` with its root reaching its
  top, then every such labelling has root `≥ H·ω`.  This replaces A-R1033's three-case
  analysis (Step 3) by one translation.
* `not_rows2_succ_target`: a non-successor is never a row-two source of a successor.
* **`isoE_of_walls`:** a point `X > 0` with hard walls `H` cofinal below it and room
  `H + P < X` is an open wall and `[X, X + w + e] ≅ [ε₀, P]` (via `iso_of_zero`).
* Consequences of `[X, X + w + e] ≅ [ε₀, P]` for an open wall `X`: proper pairs from `X`
  have target `≥ X + w + e` (`pf_of_iso`) and source `≥ X + w` (`src_of_iso`), the pair
  `X + w <₂ X + w + e` (`pair_of_iso`), interior points stop below `X + w + e + 1`
  (`interior_of_iso`), and `X` is no row-two source up to `X + w + e` (`nr2_low`).
-/

namespace LogicUnity.CrossRepo.RnAnFamily

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e
local notation "wT" => LogicUnity.CrossRepo.RnTopPoint.w

/-! ### 1. Translation, multiples, the block law -/

theorem shift_down (hR : presents (· ≤ 2) false rows) {K : Ord} (hK : HardWall rows K)
    {k : ℕ} (hk : k = 1 ∨ k = 2) {a b : Ord} (ha : K ≤ a) (hab : a ≤ b) :
    rows k (a - K) (b - K) ↔ rows k a b := by
  have ea : K + (a - K) = a := Ordinal.add_sub_cancel_of_le ha
  have eb : K + (b - K) = b := Ordinal.add_sub_cancel_of_le (ha.trans hab)
  have hle : a - K ≤ b - K := by
    rw [← add_le_add_iff_left K, ea, eb]; exact hab
  rw [← shift_row hR hK hk hle, ea, eb]

theorem sub_lt_sub_of_le {K a b : Ord} (ha : K ≤ a) (hab : a < b) : a - K < b - K := by
  have ea : K + (a - K) = a := Ordinal.add_sub_cancel_of_le ha
  have eb : K + (b - K) = b := Ordinal.add_sub_cancel_of_le (ha.trans hab.le)
  rw [← add_lt_add_iff_left K, ea, eb]; exact hab

/-- Multiples of a hard wall are hard walls. -/
theorem hardWall_mul (hR : presents (· ≤ 2) false rows) {H : Ord} (hH : HardWall rows H) :
    ∀ k : ℕ, HardWall rows (H * k)
  | 0 => by simpa using hardWall_zero hR
  | k + 1 => by
    rw [Nat.cast_succ, mul_add_one]
    exact hardWall_add hR (hardWall_mul hR hH k) hH

theorem exists_mul_above {H γ : Ord} (hγ : γ < H * ω) : ∃ k : ℕ, γ < H * k := by
  obtain ⟨c, hc, hγc⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hγ
  obtain ⟨n, rfl⟩ := lt_omega0.1 hc
  exact ⟨n, hγc⟩

theorem mul_nat_lt_mul_omega {H : Ord} (hH : 0 < H) (k : ℕ) : H * k < H * ω :=
  (mul_lt_mul_iff_right₀ hH).2 (natCast_lt_omega0 k)

theorem mul_omega_not_succ {H : Ord} (hH : 0 < H) (z : Ord) : z + 1 ≠ H * ω := by
  intro h
  obtain ⟨k, hk⟩ := exists_mul_above (show z < H * ω by rw [← h]; exact lt_add_one z)
  have h1 : z + 1 ≤ H * k := Order.add_one_le_of_lt hk
  rw [h] at h1
  exact (not_le.2 (mul_nat_lt_mul_omega hH k)) h1

/-- **Block law.** Let `H` be a hard wall and `Q` a property of labellings of `0..m` that is
kept by translation down by any hard wall lying below all labels.  If no `Q`-labelling has its
top at or below `H`, then every `Q`-labelling whose root reaches its top in row one has root
at least `H·ω`. -/
theorem ge_mul_omega (hR : presents (· ≤ 2) false rows) {H : Ord} (hH : HardWall rows H)
    {m : ℕ} {Q : (ℕ → Ord) → Prop}
    (hshift : ∀ K g, HardWall rows K → (∀ i ≤ m, K ≤ g i) → Q g → Q (fun i => g i - K))
    (hfit : ∀ g, Q g → g m ≤ H → False)
    {g : ℕ → Ord} (hQ : Q g) (hle : ∀ i ≤ m, g 0 ≤ g i) (hroot : rows 1 (g 0) (g m)) :
    H * ω ≤ g 0 := by
  by_contra hlt
  push Not at hlt
  have hex : ∃ k : ℕ, g 0 ≤ H * ((k + 1 : ℕ) : Ord) := by
    obtain ⟨k, hk⟩ := exists_mul_above hlt
    refine ⟨k, hk.le.trans ?_⟩
    exact mul_le_mul_right (by exact_mod_cast Nat.le_succ k) H
  have hk : g 0 ≤ H * ((Nat.find hex + 1 : ℕ) : Ord) := Nat.find_spec hex
  have hK : H * (Nat.find hex : Ord) ≤ g 0 := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
      have := Nat.find_min hex (show j < Nat.find hex by omega)
      rw [hj]; exact (not_le.1 this).le
  have htop : g m ≤ H * (Nat.find hex : Ord) + H := by
    rw [← mul_add_one, ← Nat.cast_succ]
    by_contra hc
    exact hardWall_mul hR hH (Nat.find hex + 1) _ hk _ (not_le.1 hc) hroot
  apply hfit _ (hshift _ g (hardWall_mul hR hH _) (fun i hi => hK.trans (hle i hi)) hQ)
  exact Ordinal.sub_le.2 htop

/-! ### 2. Successors -/

/-- `∃ x ∀ y, y ≤ x`: below the bound there is a largest point. -/
theorem sigma_largest (bound : Ord) (v : ℕ → Ord) :
    sigma rows (· ≤ 2) false bound (.le 0 1) [1, 1] v ↔
      ∃ x < bound, ∀ y < bound, y ≤ x := by
  rw [RnFirstPairWitness.sigma_two]
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x 0, hx 0, fun y hy => ?_⟩
    have := h (fun _ => y) (fun _ => hy)
    simpa [OriginalProblems.Patterns.Matrix.eval, RnFirstPairWitness.push] using this
  · rintro ⟨x, hx, h⟩
    refine ⟨fun _ => x, fun _ => hx, fun y hy => ?_⟩
    simpa [OriginalProblems.Patterns.Matrix.eval, RnFirstPairWitness.push] using h (y 0) (hy 0)

/-- **Successor targets.** A point that is not a successor is never a row-two source of a
successor `b + 1 > X`. -/
theorem not_rows2_succ_target (hR : presents (· ≤ 2) false rows) {X b : Ord}
    (hX : ∀ z, z + 1 ≠ X) : ¬ rows 2 X (b + 1) := by
  intro h
  have key := ((hR.2 2 two_pos le_rfl X (b + 1)).1 h).2 [1, 1] (by simp) 0 (.le 0 1)
    (by simp [OriginalProblems.Patterns.Matrix.inScope]) (fun _ => 0)
    (fun i hi => absurd hi (Nat.not_lt_zero _))
  have htop : sigma rows (· ≤ 2) false (b + 1) (.le 0 1) [1, 1] (fun _ => 0) :=
    (sigma_largest _ _).2 ⟨b, lt_add_one b, fun y hy => Order.lt_add_one_iff.1 hy⟩
  obtain ⟨x, hx, hall⟩ := (sigma_largest _ _).1 (key.2 htop)
  rcases (Order.add_one_le_of_lt hx).lt_or_eq with h1 | h1
  · exact (not_le.2 (lt_add_one x)) (hall _ h1)
  · exact hX x h1

/-- Ordinals in `(A, A + n]` are `A + (j+1)` with `j < n`. -/
theorem le_add_nat_cases {A c : Ord} : ∀ {n : ℕ}, c ≤ A + n →
    c ≤ A ∨ ∃ j : ℕ, j < n ∧ c = A + ((j + 1 : ℕ) : Ord)
  | 0, h => Or.inl (by simpa using h)
  | n + 1, h => by
    rw [Nat.cast_succ, ← add_assoc] at h
    rcases Order.le_succ_iff_eq_or_le.1 (show c ≤ Order.succ (A + n) by
      rwa [Order.succ_eq_add_one]) with h1 | h1
    · refine Or.inr ⟨n, by omega, ?_⟩
      rw [h1, Order.succ_eq_add_one, Nat.cast_succ, add_assoc]
    · rcases le_add_nat_cases h1 with h2 | ⟨j, hj, rfl⟩
      · exact Or.inl h2
      · exact Or.inr ⟨j, by omega, rfl⟩

/-! ### 3. Iso bookkeeping -/

theorem IsoBelow.mono {X Y β β' : Ord} (h : IsoBelow rows X Y β) (hβ : β' ≤ β) :
    IsoBelow rows X Y β' :=
  fun a c hac hc => h a c hac (hc.trans_le hβ)

/-- No proper pair `(X + a, X + c')` with `c' < c ≤ w + e`, given `[X, X + c) ≅ [ε₀, ε₀ + c)`. -/
theorem no_pair_above (hR : presents (· ≤ 2) false rows) {X c : Ord} (hcB : c ≤ wT + eT)
    (hI : IsoBelow rows X eT c) {p q : Ord} (hp : X ≤ p) (hpq : p < q)
    (hq : q < X + c) : ¬ rows 2 p q := by
  intro h
  have ep : X + (p - X) = p := Ordinal.add_sub_cancel_of_le hp
  have eq : X + (q - X) = q := Ordinal.add_sub_cancel_of_le (hp.trans hpq.le)
  have hlt : p - X < q - X := by
    rw [← add_lt_add_iff_left X, ep, eq]; exact hpq
  have hc' : q - X < c := sub_lt_of_lt_add' (hp.trans hpq.le) hq
  have h2 := (hI.row (Or.inr rfl) hlt.le hc').1 (by rw [ep, eq]; exact h)
  have hP := pairTargets_P hR _ _ ((add_lt_add_iff_left eT).2 hlt) h2
  exact (not_le.2 (e_add_lt_P (hc'.trans_le hcB))) hP

/-! ### 4. Open walls with hard walls cofinal below them -/

/-- Hard walls cofinal below `X`, each with room for a first epoch. -/
def Walls (rows : Rows) (X : Ord) : Prop := ∀ γ < X, ∃ H, γ < H ∧ HardWall rows H ∧ H + P < X

theorem Walls.openWall {X : Ord} (hW : Walls rows X) : OpenWall rows X := by
  intro u hu y hy h
  obtain ⟨H, huH, hH, hroom⟩ := hW u hu
  exact hH u huH.le y ((le_self_add.trans_lt hroom).trans_le hy) h

/-- **`[X, X + w + e] ≅ [ε₀, P]`** for every `X > 0` with hard walls cofinal below it. -/
theorem isoE_of_walls (hR : presents (· ≤ 2) false rows) {X : Ord} (hX0 : 0 < X)
    (hW : Walls rows X) : IsoBelow rows X eT (wT + eT + 1) := by
  apply iso_of_zero hR hW.openWall (openWall_e hR)
  intro c hc hI
  have hwalls : ∀ γ < X, ∃ H, γ < H ∧ HardWall rows H ∧ H + eT + c ≤ X := by
    intro γ hγ
    obtain ⟨H, hγH, hH, hroom⟩ := hW γ hγ
    refine ⟨H, hγH, hH, ?_⟩
    rw [add_assoc]
    exact ((add_le_add_iff_left H).2 (e_add_le_P hc)).trans hroom.le
  refine ⟨iff_of_true (rows1_of_limit_walls hR RnTopPoint.e_pos hX0 hwalls hI) (rows1_e hR hc),
    ?_⟩
  rcases eq_zero_or_pos c with rfl | hc0
  · simp only [add_zero]
    exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
  · refine iff_of_false ?_ (not_rows2_e hR hc0)
    refine not_rows2_of_pairs_cofinal hR (lt_add_pos _ hc0) ?_ ?_
    · intro x hx
      obtain ⟨H, hxH, hH, hroom⟩ := hW x hx
      refine ⟨H + wT, H + P, hxH.trans_le le_self_add, (add_lt_add_iff_left H).2 w_lt_P, hroom,
        ?_⟩
      exact (shift_row hR hH (Or.inr rfl) w_lt_P.le).2 (rows2_w_P hR)
    · intro p q hp hpq hq
      exact no_pair_above hR hc hI hp.le hpq hq

/-! ### 5. Consequences of `[X, X + w + e] ≅ [ε₀, P]` -/

section Iso

variable {X : Ord}

/-- Every proper pair with source `≥ X` has target `≥ X + w + e`. -/
theorem pf_of_iso (hR : presents (· ≤ 2) false rows) (hI : IsoBelow rows X eT (wT + eT + 1))
    {p q : Ord} (hp : X ≤ p) (hpq : p < q) (h : rows 2 p q) : X + wT + eT ≤ q := by
  by_contra hq
  rw [add_assoc] at hq
  exact no_pair_above hR le_rfl (IsoBelow.mono hI le_self_add) hp hpq (not_le.1 hq) h

/-- `X + w <₂ X + w + e`. -/
theorem pair_of_iso (hI : IsoBelow rows X eT (wT + eT + 1))
    (hR : presents (· ≤ 2) false rows) : rows 2 (X + wT) (X + wT + eT) := by
  have h := hI.row (Or.inr rfl) (show wT ≤ wT + eT from le_self_add)
    (Order.lt_add_one_iff.2 le_rfl)
  rw [add_assoc]
  refine h.2 ?_
  rw [e_add_w, e_add_we]
  exact rows2_w_P hR

/-- Interior points of `(X, X + w + e]` do not reach `X + w + e + 1`. -/
theorem interior_of_iso (hR : presents (· ≤ 2) false rows) (hX : OpenWall rows X)
    (hI : IsoBelow rows X eT (wT + eT + 1)) {a : Ord} (ha : 0 < a) (haB : a ≤ wT + eT) :
    ¬ rows 1 (X + a) (X + wT + eT + 1) := by
  have h := open_step hR hX (openWall_e hR) hI ha (haB.trans le_self_add) (Or.inl rfl)
  rw [add_assoc, add_assoc, ← add_assoc wT, h, ← add_assoc eT, e_add_we]
  exact hardWall_P hR _ (e_add_le_P haB) _ (lt_add_one _)

/-- Rows one is right-convex. -/
theorem rows1_between (hR : presents (· ≤ 2) false rows) {a b c : Ord} (hab : a ≤ b)
    (hbc : b ≤ c) (h : rows 1 a c) : rows 1 a b :=
  Proofs.N61.rowOne_between hR (show (1 : ℕ) ≤ 2 by decide) hab hbc h

/-- Every proper pair with source in `(X, ∞)` has source `≥ X + w`. -/
theorem src_of_iso (hR : presents (· ≤ 2) false rows) (hX : OpenWall rows X)
    (hI : IsoBelow rows X eT (wT + eT + 1)) {p q : Ord} (hp : X < p) (hpq : p < q)
    (h : rows 2 p q) : X + wT ≤ p := by
  by_contra hlt
  push Not at hlt
  have ep : X + (p - X) = p := Ordinal.add_sub_cancel_of_le hp.le
  have ha0 : 0 < p - X := by
    rcases eq_zero_or_pos (p - X) with h0 | h0
    · rw [h0, add_zero] at ep; exact absurd ep hp.ne
    · exact h0
  have haw : p - X < wT := by rw [← add_lt_add_iff_left X, ep]; exact hlt
  rcases le_or_gt q (X + wT + eT) with hq | hq
  · have eq : X + (q - X) = q := Ordinal.add_sub_cancel_of_le (hp.le.trans hpq.le)
    have hlt' : p - X < q - X := by rw [← add_lt_add_iff_left X, ep, eq]; exact hpq
    have hqB : q - X < wT + eT + 1 := by
      rw [Order.lt_add_one_iff, ← add_le_add_iff_left X, eq, ← add_assoc]; exact hq
    have h2 := (hI.row (Or.inr rfl) hlt'.le hqB).1 (by rw [ep, eq]; exact h)
    have hs := (leastPair hR _ _ ((add_lt_add_iff_left eT).2 hlt') h2).1
    have : eT + (p - X) < wT := by
      calc eT + (p - X) < eT + wT := (add_lt_add_iff_left eT).2 haw
        _ = wT := e_add_w
    exact (not_le.2 this) hs
  · have h1 := rows1_between hR (show p ≤ X + wT + eT + 1 from ?_) (Order.add_one_le_of_lt hq)
      (rows2_rows1 hR h)
    · rw [← ep] at h1
      exact interior_of_iso hR hX hI ha0 (haw.le.trans le_self_add) h1
    · exact (hlt.le.trans (le_self_add.trans le_self_add))

/-- `X` is no row-two source of `X + c` for `0 < c ≤ w + e`. -/
theorem nr2_low (hR : presents (· ≤ 2) false rows) (hI : IsoBelow rows X eT (wT + eT + 1))
    {c : Ord} (hc0 : 0 < c) (hc : c ≤ wT + eT) : ¬ rows 2 X (X + c) := by
  have h := hI.row (Or.inr rfl) (show (0 : Ord) ≤ c from hc0.le) (Order.lt_add_one_iff.2 hc)
  rw [add_zero, add_zero] at h
  rw [h]
  exact not_rows2_e hR hc0

/-- With `X` not a successor, `X` is no row-two source of `X + c` for `0 < c ≤ w + e + n`. -/
theorem nr2_of_iso (hR : presents (· ≤ 2) false rows) (hI : IsoBelow rows X eT (wT + eT + 1))
    (hX : ∀ z, z + 1 ≠ X) {n : ℕ} {c : Ord} (hc0 : 0 < c) (hc : c ≤ wT + eT + n) :
    ¬ rows 2 X (X + c) := by
  rcases le_add_nat_cases hc with h | ⟨j, -, rfl⟩
  · exact nr2_low hR hI hc0 h
  · rw [Nat.cast_succ, ← add_assoc, ← add_assoc]
    exact not_rows2_succ_target hR hX

end Iso

end LogicUnity.CrossRepo.RnAnFamily
