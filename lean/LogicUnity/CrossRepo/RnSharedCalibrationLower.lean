import LogicUnity.CrossRepo.RnSharedCalibrationLaws

/-!
# A lower bound for the shared-root values: `ε₀·ω^(ω²) < W(k,n)` for `k ≥ 2`

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-SHARED-CALIBRATION-draft.md`.
Setting: `presents (· ≤ 2) false rows`.

`LC j m` ("root, one pair, `j` reaching blocks, `m` free points") is the class of labellings
`g` of `0 < 1 < … < 2j+m+2` with `g 0 ≤₁ g (2j+m+2)`, `g 1 <₂ g 2`, and
`g (2i+3) ≤₁ g (2i+4)` for `i < j`.  `LC 0 m` is A-R1045's `ACov m`.  No code is used: the
least tops are hard walls by the least-top law (`hardWall_of_isLeast`).

* **`LC_root`**: every `LC j m` labelling has root `≥ ε₀·ω^(ω·j+m)`.  Proof: `j = 0` is
  A-R1045 (`level`); `m → m+1` is the containment law (`step_law`, drop the last point);
  `j → j+1` is the limit step: a reaching block source `x <₁ y` is a limit, so the
  `LC j m` labelling obtained by replacing everything from `x` on with `m` successors of the
  previous top keeps the root, for every `m`.
* **`lc_of_scov`**: every two-unit shared-root prefix contains, with the same root, an
  `LC j m` labelling for every `j, m`: the second unit's proper pair `b <₂ c` supplies
  cofinally many `x < b` with `x ≤₁ c` (`higher_predecessors_reach_target`).
* **`shared_root_ge`**, **`omega_sq_lt_shared`**: every cover of `sharedCode k n`, `k ≥ 2`, has
  root `≥ ε₀·ω^(ω²)`, hence `ε₀·ω^(ω²) < W(k,n)`.  This improves A-R1045's `ε₀·ω^ω < W(k,n)`.
-/

namespace LogicUnity.CrossRepo.RnSharedCalibration

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnAnFamily
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e

/-! ### 1. The class `LC j m` -/

/-- Top index of `LC j m`: `tpi j m = 2 * j + m + 2` (a macro, so that `omega` sees it). -/
local macro "tpi " j:term:max m:term:max : term => `(2 * $j + $m + 2)

/-- Root, one pair, `j` reaching blocks, `m` free points. -/
def LC (rows : Rows) (j m : ℕ) (g : ℕ → Ord) : Prop :=
  (∀ i, i < tpi j m → g i < g (i + 1)) ∧ rows 1 (g 0) (g (tpi j m)) ∧ rows 2 (g 1) (g 2) ∧
    ∀ i, i < j → rows 1 (g (2 * i + 3)) (g (2 * i + 4))

section LC

variable {j m : ℕ} {g : ℕ → Ord}

theorem LC.le (h : LC rows j m g) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ tpi j m) : g i ≤ g k :=
  chain_le h.1 hik hk

theorem LC.lt (h : LC rows j m g) {i k : ℕ} (hik : i < k) (hk : k ≤ tpi j m) : g i < g k :=
  chain_lt h.1 hik hk

theorem LC.of_sameType (h : LC rows j m g) {w : ℕ → Ord}
    (hT : SameType rows (tpi j m + 1) g w) : LC rows j m w := by
  have hlt : ∀ i k, i < tpi j m + 1 → k < tpi j m + 1 → g i < g k → w i < w k :=
    fun i k hi hk h => by
      rw [← not_le] at h ⊢
      exact fun h' => h ((hT k hk i hi).1.2 h')
  refine ⟨fun i hi => hlt i (i + 1) (by omega) (by omega) (h.1 i hi),
    (hT 0 (by omega) _ (by omega)).2.1.1 h.2.1, (hT 1 (by omega) 2 (by omega)).2.2.1 h.2.2.1,
    fun i hi => (hT _ (by omega) _ (by omega)).2.1.1 (h.2.2.2 i hi)⟩

theorem LC.inv : ∀ u w, SameType rows (tpi j m + 1) u w → (LC rows j m u ↔ LC rows j m w) :=
  fun _ _ hT => ⟨fun h => h.of_sameType hT, fun h => h.of_sameType fun i hi k hk =>
    ⟨(hT i hi k hk).1.symm, (hT i hi k hk).2.1.symm, (hT i hi k hk).2.2.symm⟩⟩

theorem LC.shift (hR : presents (· ≤ 2) false rows) {K : Ord} (hK : HardWall rows K)
    (hKg : ∀ i ≤ tpi j m, K ≤ g i) (h : LC rows j m g) : LC rows j m (fun i => g i - K) := by
  refine ⟨fun i hi => sub_lt_sub_of_le (hKg i (by omega)) (h.1 i hi), ?_, ?_, fun i hi => ?_⟩
  · exact (shift_down hR hK (Or.inl rfl) (hKg 0 (by omega)) (h.le (Nat.zero_le _) le_rfl)).2
      h.2.1
  · exact (shift_down hR hK (Or.inr rfl) (hKg 1 (by omega))
      (h.le (show 1 ≤ 2 by omega) (by omega))).2 h.2.2.1
  · exact (shift_down hR hK (Or.inl rfl) (hKg _ (by omega))
      (h.le (show 2 * i + 3 ≤ 2 * i + 4 by omega) (by omega))).2 (h.2.2.2 i hi)

/-- Drop the last free point. -/
theorem LC.restrict (hR : presents (· ≤ 2) false rows) (h : LC rows j (m + 1) g) :
    LC rows j m g := by
  refine ⟨fun i hi => h.1 i (by omega), ?_, h.2.2.1, h.2.2.2⟩
  exact rows1_between hR (h.le (Nat.zero_le _) (by omega)) (h.le (by omega) le_rfl) h.2.1

/-- Drop the last reaching block. -/
theorem LC.dropBlock (hR : presents (· ≤ 2) false rows) (h : LC rows (j + 1) 0 g) :
    LC rows j 0 g := by
  refine ⟨fun i hi => h.1 i (by omega), ?_, h.2.2.1, fun i hi => h.2.2.2 i (by omega)⟩
  exact rows1_between hR (h.le (Nat.zero_le _) (by omega)) (h.le (by omega) le_rfl) h.2.1

/-- Append one free point `g top + 1` below a bound `c` with room. -/
theorem LC.extend_tail (hR : presents (· ≤ 2) false rows) {c b : Ord} (h : LC rows j m g)
    (hroot : rows 1 (g 0) b) (hcb : c ≤ b) (hroom : ∀ a < c, a + 1 < c)
    (htop : g (tpi j m) < c) :
    ∃ g', LC rows j (m + 1) g' ∧ g' 0 = g 0 ∧ g' (tpi j (m + 1)) < c := by
  let g' : ℕ → Ord := fun i => if i ≤ tpi j m then g i else g (tpi j m) + 1
  have e : ∀ i, i ≤ tpi j m → g' i = g i := fun i hi => if_pos hi
  have et : g' (tpi j (m + 1)) = g (tpi j m) + 1 := if_neg (by omega)
  have hnew := hroom _ htop
  refine ⟨g', ⟨fun i hi => ?_, ?_, ?_, fun i hi => ?_⟩, e 0 (by omega), et ▸ hnew⟩
  · rcases (show i < tpi j m ∨ i = tpi j m by omega) with hlt | rfl
    · rw [e i (by omega), e (i + 1) (by omega)]; exact h.1 i hlt
    · rw [e _ le_rfl, show tpi j m + 1 = tpi j (m + 1) by omega, et]; exact lt_add_one _
  · rw [e 0 (by omega), et]
    exact rows1_between hR ((h.le (Nat.zero_le _) le_rfl).trans le_self_add)
      (hnew.le.trans hcb) hroot
  · rw [e 1 (by omega), e 2 (by omega)]; exact h.2.2.1
  · rw [e _ (by omega), e _ (by omega)]; exact h.2.2.2 i hi

theorem LC.extend_tails (hR : presents (· ≤ 2) false rows) {c b : Ord} (h : LC rows j m g)
    (hroot : rows 1 (g 0) b) (hcb : c ≤ b) (hroom : ∀ a < c, a + 1 < c)
    (htop : g (tpi j m) < c) :
    ∀ n : ℕ, ∃ g', LC rows j (m + n) g' ∧ g' 0 = g 0 ∧ g' (tpi j (m + n)) < c
  | 0 => ⟨g, h, rfl, htop⟩
  | n + 1 => by
    obtain ⟨g', h', e', t'⟩ := LC.extend_tails hR h hroot hcb hroom htop n
    obtain ⟨g'', h'', e'', t''⟩ := h'.extend_tail hR (e' ▸ hroot) hcb hroom t'
    exact ⟨g'', h'', e''.trans e', t''⟩

/-- Append one reaching block `x ≤₁ x + 1`, with `x` supplied below `c` reaching `b`. -/
theorem LC.extend_block (hR : presents (· ≤ 2) false rows) {c b : Ord} (h : LC rows j 0 g)
    (hroot : rows 1 (g 0) b) (hcb : c ≤ b) (hroom : ∀ a < c, a + 1 < c)
    (hcof : ∀ p < c, ∃ x < c, p < x ∧ rows 1 x b) (htop : g (tpi j 0) < c) :
    ∃ g', LC rows (j + 1) 0 g' ∧ g' 0 = g 0 ∧ g' (tpi (j + 1) 0) < c := by
  obtain ⟨x, hxc, hgx, hxb⟩ := hcof _ htop
  have hx1 := hroom x hxc
  let g' : ℕ → Ord := fun i => if i ≤ tpi j 0 then g i else if i = tpi j 0 + 1 then x else x + 1
  have e : ∀ i, i ≤ tpi j 0 → g' i = g i := fun i hi => if_pos hi
  have e1 : g' (tpi j 0 + 1) = x := by simp [g']
  have e2 : g' (tpi j 0 + 2) = x + 1 := by simp [g']
  have et : tpi (j + 1) 0 = tpi j 0 + 2 := by omega
  refine ⟨g', ⟨fun i hi => ?_, ?_, ?_, fun i hi => ?_⟩, e 0 (by omega), et ▸ e2 ▸ hx1⟩
  · rcases (show i < tpi j 0 ∨ i = tpi j 0 ∨ i = tpi j 0 + 1 by omega) with hlt | rfl | rfl
    · rw [e i (by omega), e (i + 1) (by omega)]; exact h.1 i hlt
    · rw [e _ le_rfl, e1]; exact hgx
    · rw [e1, e2]; exact lt_add_one x
  · rw [e 0 (by omega), et, e2]
    exact rows1_between hR ((h.le (Nat.zero_le _) le_rfl).trans (hgx.le.trans le_self_add))
      (hx1.le.trans hcb) hroot
  · rw [e 1 (by omega), e 2 (by omega)]; exact h.2.2.1
  · rcases (show i < j ∨ i = j by omega) with hlt | rfl
    · rw [e _ (by omega), e _ (by omega)]; exact h.2.2.2 i hlt
    · rw [show 2 * i + 3 = tpi i 0 + 1 by omega, show 2 * i + 4 = tpi i 0 + 2 by omega, e1, e2]
      exact rows1_between hR le_self_add (hx1.le.trans hcb) hxb

end LC

/-! ### 2. The root bound `ε₀·ω^(ω·j+m)` -/

theorem lc_zero_acov {m : ℕ} {g : ℕ → Ord} (h : LC rows 0 m g) : ACov rows m g := by
  obtain ⟨h1, h2, h3, -⟩ := h
  exact ⟨fun i hi => h1 i (by omega), by simpa using h2, h3⟩

theorem e_opow_le_W : ∀ m : ℕ, eT * ω ^ (m : Ord) ≤ W m
  | 0 => by simp [W]
  | m + 1 => by
    rw [W_succ_eq, opow_natCast]
    exact mul_le_mul' le_rfl (pow_le_pow_right₀ one_lt_omega0.le (by omega))

/-- The `m → m+1` step: the containment law at the least top of `LC j m`. -/
theorem lc_root_succ (hR : presents (· ≤ 2) false rows) {j m : ℕ}
    (ih : ∀ g, LC rows j m g → eT * ω ^ (ω * (j : Ord) + m) ≤ g 0) :
    ∀ g, LC rows j (m + 1) g → eT * ω ^ (ω * (j : Ord) + ((m + 1 : ℕ) : Ord)) ≤ g 0 := by
  intro g hg
  have key := step_law (t := tpi j m) (t' := tpi j (m + 1)) (Q := LC rows j m)
    (Q' := LC rows j (m + 1)) hR LC.inv (fun g hg i hi => hg.le hi le_rfl)
    (fun K g hK hKg h => h.shift hR hK hKg) (fun g hg i hi => hg.le (Nat.zero_le _) hi)
    (fun g hg => hg.2.1)
    (fun g hg => ⟨g, hg.restrict hR, rfl, hg.1 _ (by omega)⟩) ih g hg
  rwa [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one, opow_succ, ← mul_assoc]

/-- **Root bound.** Every `LC j m` labelling has root `≥ ε₀·ω^(ω·j+m)`. -/
theorem LC_root (hR : presents (· ≤ 2) false rows) :
    ∀ j m : ℕ, ∀ g, LC rows j m g → eT * ω ^ (ω * (j : Ord) + m) ≤ g 0 := by
  intro j
  induction j with
  | zero =>
    intro m g hg
    simp only [Nat.cast_zero, mul_zero, zero_add]
    exact (e_opow_le_W m).trans ((level hR m).root g (lc_zero_acov hg))
  | succ j ihj =>
    intro m
    induction m with
    | zero =>
      intro g hg
      -- the last block source `x = g (2j+3)` reaches `g (2j+4)`: room below `x`
      have hxy : g (2 * j + 3) < g (2 * j + 4) := hg.1 _ (by omega)
      have hrx := hg.2.2.2 j (by omega)
      have hroom : ∀ a < g (2 * j + 3), a + 1 < g (2 * j + 3) := fun a ha => by
        simpa using add_nat_lt_of_rows1 hR hxy hrx ha 1
      have hroot : rows 1 (g 0) (g (2 * j + 4)) := by
        have := hg.2.1; rwa [show tpi (j + 1) 0 = 2 * j + 4 by omega] at this
      have hd := hg.dropBlock hR
      have htop : g (tpi j 0) < g (2 * j + 3) := hg.1 _ (by omega)
      have hall : ∀ n : ℕ, eT * ω ^ (ω * (j : Ord) + n) ≤ g 0 := by
        intro n
        obtain ⟨g', hg', e', -⟩ := hd.extend_tails hR hroot hxy.le hroom htop n
        rw [← e']
        simpa using ihj n g' (by simpa using hg')
      simpa [Nat.cast_succ] using ge_succ_block hall
    | succ m ihm => exact lc_root_succ hR ihm

/-! ### 3. Every `LC j m` sits inside a two-unit shared-root prefix -/

/-- **Embedding.** A two-unit shared-root prefix contains, with the same root, an `LC j m`
labelling for every `j, m`. -/
theorem lc_of_scov (hR : presents (· ≤ 2) false rows) {g : ℕ → Ord} (hg : SCov rows g) :
    ∀ j m : ℕ, ∃ h, LC rows j m h ∧ h 0 = g 0 := by
  have h56 : g 5 < g 6 := hg.1 5 (by omega)
  have hb1 : rows 1 (g 5) (g 6) := rows2_rows1 hR hg.2.2.2
  have hroom : ∀ a < g 5, a + 1 < g 5 := fun a ha => by
    simpa using add_nat_lt_of_rows1 hR h56 hb1 ha 1
  have hcof : ∀ p < g 5, ∃ x < g 5, p < x ∧ rows 1 x (g 6) :=
    RnAncestorSupply.higher_predecessors_reach_target hR (show (1 : ℕ) ≤ 2 by decide)
      (le_refl 2) (show (2 : ℕ) ≤ 2 from le_rfl) h56 hg.2.2.2
  -- the base: root, first pair
  let g0 : ℕ → Ord := fun i => if i = 0 then g 0 else if i = 1 then g 2 else g 3
  have hlt : ∀ {i k : ℕ}, i < k → k ≤ 6 → g i < g k := fun hik hk => chain_lt hg.1 hik hk
  have hbase : LC rows 0 0 g0 := by
    refine ⟨fun i hi => ?_, ?_, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simpa [g0] using hlt (show 0 < 2 by omega) (by omega)
      · simpa [g0] using hlt (show 2 < 3 by omega) (by omega)
    · simpa [g0] using rows1_between hR (hlt (show 0 < 3 by omega) (by omega)).le
        (hlt (show 3 < 6 by omega) le_rfl).le hg.2.1
    · simpa [g0] using hg.2.2.1
  have hbtop : g0 (tpi 0 0) < g 5 := by simpa [g0] using hlt (show 3 < 5 by omega) (by omega)
  -- blocks
  have hblocks : ∀ j : ℕ, ∃ h, LC rows j 0 h ∧ h 0 = g 0 ∧ h (tpi j 0) < g 5 := by
    intro j
    induction j with
    | zero => exact ⟨g0, hbase, by simp [g0], hbtop⟩
    | succ j ih =>
      obtain ⟨h, hh, e, ht⟩ := ih
      obtain ⟨h', hh', e', ht'⟩ := hh.extend_block hR (e ▸ hg.2.1) h56.le hroom hcof ht
      exact ⟨h', hh', e'.trans e, ht'⟩
  intro j m
  obtain ⟨h, hh, e, ht⟩ := hblocks j
  obtain ⟨h', hh', e', -⟩ := hh.extend_tails hR (e ▸ hg.2.1) h56.le hroom ht m
  exact ⟨h', by simpa using hh', e'.trans e⟩

/-! ### 4. The shared-root values -/

/-- A cover of `sharedCode k n`, `k ≥ 2`, read on natural indices, is a two-unit prefix. -/
theorem scov_of_covers {k n : ℕ} (hk : 2 ≤ k)
    {f : Fin (size (RnSharedRootCode.sharedCode k n)) → Ord}
    (hf : covers rows 2 (RnSharedRootCode.sharedCode k n) f) :
    ∃ g : ℕ → Ord, SCov rows g ∧ g 0 = f ⟨0, by rw [RnSharedRootCode.sharedCode_size]; omega⟩ ∧
      g 1 = f ⟨1, by rw [RnSharedRootCode.sharedCode_size]; omega⟩ := by
  have hs := RnSharedRootCode.sharedCode_size k n
  let g : ℕ → Ord := fun i =>
    if h : i < size (RnSharedRootCode.sharedCode k n) then f ⟨i, h⟩ else 0
  have e : ∀ i (h : i < 3 * k + 1 + n), g i = f ⟨i, by omega⟩ := fun i h => by
    simp [g, show i < size (RnSharedRootCode.sharedCode k n) by omega]
  refine ⟨g, ⟨fun i hi => ?_, ?_, ?_, ?_⟩, e 0 (by omega), e 1 (by omega)⟩
  · rw [e i (by omega), e (i + 1) (by omega)]
    exact hf.1 (show (⟨i, _⟩ : Fin (size (RnSharedRootCode.sharedCode k n))) < ⟨i + 1, _⟩
      from Nat.lt_succ_self i)
  · rw [e 0 (by omega), e 6 (by omega)]
    exact hf.2 1 (by decide) ⟨0, _⟩ ⟨6, _⟩
      ((RnSharedRootCode.sharedCode_first (i := 0) (j := 6) (by omega) (by omega)).2
        (by unfold RnSharedRootCode.first; omega))
  · rw [e 2 (by omega), e 3 (by omega)]
    exact hf.2 2 le_rfl ⟨2, _⟩ ⟨3, _⟩
      ((RnSharedRootCode.sharedCode_second (i := 2) (j := 3) (by omega) (by omega)).2
        (by unfold RnSharedRootCode.second; omega))
  · rw [e 5 (by omega), e 6 (by omega)]
    exact hf.2 2 le_rfl ⟨5, _⟩ ⟨6, _⟩
      ((RnSharedRootCode.sharedCode_second (i := 5) (j := 6) (by omega) (by omega)).2
        (by unfold RnSharedRootCode.second; omega))

/-- **Root bound.** Every two-unit shared-root prefix has root `≥ ε₀·ω^(ω²)`. -/
theorem scov_root_ge (hR : presents (· ≤ 2) false rows) {g : ℕ → Ord} (hg : SCov rows g) :
    eT * ω ^ (ω ^ 2) ≤ g 0 := by
  refine ge_omega_sq fun j => ?_
  obtain ⟨h, hh, e⟩ := lc_of_scov hR hg j 0
  rw [← e]
  simpa using LC_root hR j 0 h hh

/-- Every cover of `sharedCode k n`, `k ≥ 2`, has root `≥ ε₀·ω^(ω²)`. -/
theorem shared_root_ge (hR : presents (· ≤ 2) false rows) {k n : ℕ} (hk : 2 ≤ k)
    {f : Fin (size (RnSharedRootCode.sharedCode k n)) → Ord}
    (hf : covers rows 2 (RnSharedRootCode.sharedCode k n) f) :
    eT * ω ^ (ω ^ 2) ≤ f ⟨0, by rw [RnSharedRootCode.sharedCode_size]; omega⟩ := by
  obtain ⟨g, hg, e0, -⟩ := scov_of_covers hk hf
  rw [← e0]
  exact scov_root_ge hR hg

/-- **`ε₀·ω^(ω²) < W(k,n)`** for every `k ≥ 2` and `n`. -/
theorem omega_sq_lt_shared (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    eT * ω ^ (ω ^ 2) < RnSharedRootCode.value k n := by
  obtain ⟨f, hf, hfV⟩ := (RnSharedRootCode.value_spec hR k n).1
  obtain ⟨g, hg, e0, e1⟩ := scov_of_covers hk hf
  refine (scov_root_ge hR hg).trans_lt ((hg.1 0 (by omega)).trans_le ?_)
  rw [e1]
  exact hfV.2 ⟨_, rfl⟩

/-- The A-R1045 bound is strictly improved: `ε₀·ω^ω < ε₀·ω^(ω²)`. -/
theorem omega_lt_omega_sq : eT * ω ^ ω < eT * ω ^ (ω ^ 2) := by
  apply (mul_lt_mul_iff_right₀ RnTopPoint.e_pos).2
  apply (opow_lt_opow_iff_right one_lt_omega0).2
  simp [pow_two]

end LogicUnity.CrossRepo.RnSharedCalibration

#print axioms LogicUnity.CrossRepo.RnSharedCalibration.LC_root
#print axioms LogicUnity.CrossRepo.RnSharedCalibration.lc_of_scov
#print axioms LogicUnity.CrossRepo.RnSharedCalibration.omega_sq_lt_shared
