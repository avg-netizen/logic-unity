import LogicUnity.CrossRepo.RnAnFamily
import LogicUnity.CrossRepo.RnSharedRootCode

/-!
# Placement of the `A n` values: `V(k,n) < A(1) < A(2) < … < ε₀·ω^ω < W(k,n)`, `k ≥ 2`

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-AN-FAMILY-draft.md`.
Checks Gemini `processed/2026-12-15-rn-revlex-coverability-unitblocks-and-an-vs-wb-hierarchy.md`
§4 as far as `W(2,0)`.  Setting: `presents (· ≤ 2) false rows`.

* `serial_lt_val_one`: every serial value `V(k,n) = ε₀·(ω·k+1)+n` (`k ≥ 1`) lies below
  `val 1 = ε₀·(ω²+ω+1)+1`.
* `scov_root`: every positive cover of the shared-root code with two units (points `0..6`)
  has root `≥ W m` for every `m` (block law at the hard walls `val m`; the translated cover
  would need a second proper pair inside `[W m, val m]`, whose points above `W m + w + e` are
  successors).
* **`sup_lt_shared`**: `ε₀·ω^ω < W(k,n)` (Astra's `RnSharedRootCode.value k n`) for all
  `k ≥ 2`, `n`.
-/

namespace LogicUnity.CrossRepo.RnAnFamily

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e
local notation "wT" => LogicUnity.CrossRepo.RnTopPoint.w

/-! ### 1. Below `A(1)`: the serial values -/

theorem nat_lt_wω (n : ℕ) : ((n : ℕ) : Ord) < wT * ω :=
  (natCast_lt_omega0 n).trans_le (by
    simpa using (mul_le_mul' (show (1 : Ord) ≤ wT from
      Order.one_le_iff_pos.2 RnTopPoint.w_pos) (le_refl ω)))

/-- **`V(k,n) < A(1)`** for every `k ≥ 1`, `n`. -/
theorem serial_lt_val_one (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    RnCompositionalCode.value k n < val 1 := by
  rw [value_eq hR hk n]
  have h1 : Bw k < wT * ω := by rw [W_eq]; exact Bw_lt_top k
  refine (RnTopPoint.add_lt_wω h1 (nat_lt_wω n)).trans_le ?_
  rw [W_eq, ← W_one]
  exact W_le_val 1

/-! ### 2. Above `ε₀·ω^ω`: the shared-root values with at least two units -/

/-- The first seven points of a shared-root cover: root `0 ≤₁ 6`, pairs `2 <₂ 3`, `5 <₂ 6`. -/
def SCov (rows : Rows) (g : ℕ → Ord) : Prop :=
  (∀ i, i < 6 → g i < g (i + 1)) ∧ rows 1 (g 0) (g 6) ∧ rows 2 (g 2) (g 3) ∧ rows 2 (g 5) (g 6)

theorem SCov.shift (hR : presents (· ≤ 2) false rows) {g : ℕ → Ord} {K : Ord}
    (hK : HardWall rows K) (hKg : ∀ i ≤ 6, K ≤ g i) (h : SCov rows g) :
    SCov rows (fun i => g i - K) := by
  refine ⟨fun i hi => sub_lt_sub_of_le (hKg i (by omega)) (h.1 i hi), ?_, ?_, ?_⟩
  · exact (shift_down hR hK (Or.inl rfl) (hKg 0 (by omega))
      (chain_le h.1 (Nat.zero_le _) le_rfl)).2 h.2.1
  · exact (shift_down hR hK (Or.inr rfl) (hKg 2 (by omega))
      (chain_le h.1 (show 2 ≤ 3 by omega) (by omega))).2 h.2.2.1
  · exact (shift_down hR hK (Or.inr rfl) (hKg 5 (by omega))
      (chain_le h.1 (show 5 ≤ 6 by omega) le_rfl)).2 h.2.2.2

/-- **Root bound for two shared units**: root `≥ W m` for every `m`. -/
theorem scov_root (hR : presents (· ≤ 2) false rows) : ∀ m, ∀ g, SCov rows g → W m ≤ g 0
  | 0, g, hg => by
    by_contra hlt
    have hP := pairTargets_P hR _ _ (hg.1 2 (by omega)) hg.2.2.1
    exact openWall_e hR (g 0) (not_le.1 hlt) (g 6)
      (e_le_P.trans (hP.trans (chain_le hg.1 (show 3 ≤ 6 by omega) le_rfl))) hg.2.1
  | m + 1, g, hg => by
    refine ge_mul_omega hR (level hR m).wall (m := 6) (Q := SCov rows)
      (fun K g hK hKg h => h.shift hR hK hKg) ?_ hg
      (fun i hi => chain_le hg.1 (Nat.zero_le _) hi) hg.2.1
    intro g' hg' htop
    have h0 := scov_root hR m g' hg'
    have h3 := pf_of_iso hR (level hR m).iso
      (h0.trans (chain_le hg'.1 (Nat.zero_le 2) (by omega))) (hg'.1 2 (by omega)) hg'.2.2.1
    have h35 : W m + wT + eT < g' 5 := h3.trans_lt (chain_lt hg'.1 (show 3 < 5 by omega) (by omega))
    have h56 : g' 5 < g' 6 := hg'.1 5 (by omega)
    have h5 : g' 5 ≤ W m + wT + eT + m := by
      have := h56.le.trans htop
      rwa [val, D, ← add_assoc, ← add_assoc] at this
    rcases le_add_nat_cases h5 with h | ⟨j, -, hj⟩
    · exact (not_le.2 h35) h
    · rw [hj, Nat.cast_succ, ← add_assoc] at h56
      have h1 := rows2_rows1 hR hg'.2.2.2
      rw [hj, Nat.cast_succ, ← add_assoc] at h1
      exact not_rows1_succ hR h56 h1

/-- **`ε₀·ω^ω < W(k,n)`** for every `k ≥ 2` and `n`: the shared-root values lie above every
`A n` value and above their supremum. -/
theorem sup_lt_shared (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    eT * ω ^ ω < RnSharedRootCode.value k n := by
  obtain ⟨f, hf, hfV⟩ := (RnSharedRootCode.value_spec hR k n).1
  have hs := RnSharedRootCode.sharedCode_size k n
  let g : ℕ → Ord := fun i => if h : i < size (RnSharedRootCode.sharedCode k n) then f ⟨i, h⟩ else 0
  have e : ∀ i (h : i < 3 * k + 1 + n), g i = f ⟨i, by omega⟩ := fun i h => by
    simp [g, show i < size (RnSharedRootCode.sharedCode k n) by omega]
  have hg : SCov rows g := by
    refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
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
  have hroot : eT * ω ^ ω ≤ g 0 := by
    refine val_isLUB.2 ?_
    rintro _ ⟨m, rfl⟩
    exact ((val_lt_W_succ m).trans_le (scov_root hR (m + 1) g hg)).le
  refine hroot.trans_lt ((hg.1 0 (by omega)).trans_le ?_)
  rw [e 1 (by omega)]
  exact hfV.2 ⟨_, rfl⟩

/-! ### 3. The chain -/

/-- **Placement chain** (Gemini 2026-12-15 §4, as far as `W(k,n)`):
`V(k,n) < A(1) < A(2) < … < ε₀·ω^ω = sup_n A(n) < W(k',n')` for `k ≥ 1`, `k' ≥ 2`. -/
theorem placement (hR : presents (· ≤ 2) false rows) :
    (∀ k n : ℕ, 0 < k → RnCompositionalCode.value k n < val 1) ∧ StrictMono val ∧
      (⨆ n, val n) = eT * ω ^ ω ∧
      ∀ k n : ℕ, 2 ≤ k → eT * ω ^ ω < RnSharedRootCode.value k n :=
  ⟨fun _ n hk => serial_lt_val_one hR hk n, val_strictMono, iSup_val,
    fun _ n hk => sup_lt_shared hR hk n⟩

end LogicUnity.CrossRepo.RnAnFamily

#print axioms LogicUnity.CrossRepo.RnAnFamily.placement
