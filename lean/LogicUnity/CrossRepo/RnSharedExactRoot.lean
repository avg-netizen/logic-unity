import LogicUnity.CrossRepo.RnSharedExactCover

/-!
# The least shared root as a reach minimum

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-SHARED-EXACT-draft.md`.
Setting: `presents (· ≤ 2) false rows` alone.

* **`rootMin_isLeast`**: for `k ≥ 1`, `R_k = rootMin k` is the least `X` with
  `X ≤₁ X + ε₀·(ω·k+1)`.  So the remaining half of A-R1050's conjecture is the pure reach
  statement `IsLeast {X | X ≤₁ X + ε₀·(ω·k+1)} (ε₀^k)`.
* `rootMin_one`: `R_1 = ε₀` (pure-R₁: nothing below ε₀ reaches ε₀), recovering
  `W(1,n) = ε₀·(ω+1) + n`.
* `rootMin_mono`: `R_k ≤ R_{k+1}`.
-/

namespace LogicUnity.CrossRepo.RnSharedExact

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnAnFamily (chain_lt chain_le rows1_between)
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e
local notation "wT" => LogicUnity.CrossRepo.RnTopPoint.w

/-- Ordinals reaching `k` serial epochs past themselves. -/
def reachSet (rows : Rows) (k : ℕ) : Set Ord := {X | rows 1 X (X + Bw k)}

/-- The least root reaches `R_k + Bw k`. -/
theorem rootMin_reach (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    rows 1 (rootMin rows k) (rootMin rows k + Bw k) := by
  obtain ⟨g0, hg0, hg00⟩ := rootMin_mem hR k
  have hRW := openWall_rootMin hR hk
  have hreach : ∀ z, rootMin rows k ≤ z → z ≤ g0 (3 * k) → rows 1 (rootMin rows k) z :=
    fun z hz hzc => rows1_between hR hz hzc (by rw [← hg00]; exact hg0.2.1)
  have hmono := hg0.1
  have hR1 : rootMin rows k < g0 1 := by rw [← hg00]; exact hmono 0 (by omega)
  have hRP := reach_P hR hRW hreach (hR1.trans (chain_lt hmono (show 1 < 2 by omega) (by omega)))
      (chain_lt hmono (show 2 < 3 by omega) (by omega)) (chain_le hmono (by omega) le_rfl)
      (by simpa using hg0.2.2 0 hk)
  have hRk : rootMin rows k + Bw k ≤ g0 (3 * k) := by
    have := pairs_lower hR hRW hreach hRP hmono hR1 hg0.2.2 le_rfl (k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega, show 3 * (k - 1) + 3 = 3 * k by omega] at this
  exact hreach _ le_self_add hRk

/-- An open wall reaching `X + Bw k` is a shared root. -/
theorem mem_roots_of_reach (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) {X : Ord}
    (hX : OpenWall rows X) (h : rows 1 X (X + Bw k)) : X ∈ roots rows k := by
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
  refine ⟨e, ⟨fun i _ => ?_, ?_, fun q hq => ?_⟩, if_pos rfl⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [show e 0 = X from if_pos rfl, es 1 (by omega)]
      exact lt_add_pos X (hmu_pos _)
    · rw [es i (by omega), es (i + 1) (by omega)]
      exact (add_lt_add_iff_left X).2 (mu_lt (by omega))
  · rw [show e 0 = X from if_pos rfl, es _ (by omega)]
    have := mu_top hk 0
    simp only [Nat.cast_zero, add_zero] at this
    rw [this]
    exact h
  · rw [es _ (by omega), es _ (by omega), show 3 * q + 2 - 1 = 3 * q + 1 by omega,
      show 3 * q + 3 - 1 = 3 * q + 2 by omega, mu_block (by omega), mu_block (by omega),
      show (3 * q + 1) / 3 = q by omega, show (3 * q + 2) / 3 = q by omega,
      show (3 * q + 1) % 3 = 1 by omega, show (3 * q + 2) % 3 = 2 by omega]
    exact (unit_rows hR hX hreach hI hq le_rfl (show 1 ≤ 2 by omega) (by omega)).2 rfl rfl

/-- **`R_k` is the least `X` with `X ≤₁ X + ε₀·(ω·k+1)`.** -/
theorem rootMin_isLeast (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    IsLeast (reachSet rows k) (rootMin rows k) := by
  refine ⟨rootMin_reach hR hk, ?_⟩
  intro X hX
  induction X using WellFoundedLT.induction with
  | _ X ih =>
  by_cases hOW : OpenWall rows X
  · exact rootMin_le (mem_roots_of_reach hR hk hOW hX)
  · simp only [OpenWall, not_forall, not_not] at hOW
    obtain ⟨u, hu, y, hy, huy⟩ := hOW
    have huX : rows 1 u X := rows1_between hR hu.le hy huy
    have huXk : rows 1 u (X + Bw k) :=
      Proofs.N61.rowOne_transitive hR (show (1 : ℕ) ≤ 2 by decide) huX hX
    have hu' : u ∈ reachSet rows k :=
      rows1_between hR le_self_add (add_le_add hu.le le_rfl) huXk
    exact (ih u hu hu').trans hu.le

theorem rootMin_isLeast' (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    IsLeast {X : Ord | rows 1 X (X + ε₀ * (ω * (k : Ord) + 1))} (rootMin rows k) := by
  have h := rootMin_isLeast hR hk
  rwa [reachSet, Bw_eq hk] at h

/-- `R_k ≤ R_{k+1}`. -/
theorem rootMin_mono (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    rootMin rows k ≤ rootMin rows (k + 1) :=
  (rootMin_isLeast hR hk).2 (rows1_between hR le_self_add
    ((add_le_add_iff_left _).2 (Bw_strictMono.monotone (Nat.le_succ k)))
    (rootMin_isLeast hR (Nat.succ_pos k)).1)

/-- **`R_1 = ε₀`.** -/
theorem rootMin_one (hR : presents (· ≤ 2) false rows) : rootMin rows 1 = ε₀ := by
  apply (rootMin_isLeast hR one_pos).unique
  refine ⟨?_, fun X hX => ?_⟩
  · show rows 1 eT (eT + Bw 1)
    rw [Bw_one, P_eq_we]
    exact rows1_e hR le_rfl
  · by_contra hlt
    rw [not_le] at hlt
    have hXP : (ε₀ : Ord) ≤ X + Bw 1 := by
      rw [Bw_one]; exact (eps_le_off 2).trans (le_of_eq off_two) |>.trans le_add_self
    have h1 : rows 1 X ε₀ := rows1_between hR hlt.le hXP hX
    have h2 := (agree_P hR (eps_le_off 2 |>.trans (le_of_eq off_two))).1 h1
    exact LogicUnity.CrossRepo.RnEpsilonLowerBound.no_pureR1_predecessor_epsilon hlt h2

/-- `W(1,n) = ε₀ + ε₀·(ω+1) + n`, recovered from the reduction. -/
theorem value_one (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    RnSharedRootCode.value 1 n = ε₀ + Bw 1 + n := by
  rw [value_eq_rootMin hR one_pos, rootMin_one hR]

end LogicUnity.CrossRepo.RnSharedExact

#print axioms LogicUnity.CrossRepo.RnSharedExact.rootMin_isLeast
#print axioms LogicUnity.CrossRepo.RnSharedExact.rootMin_one
#print axioms LogicUnity.CrossRepo.RnSharedExact.value_one
