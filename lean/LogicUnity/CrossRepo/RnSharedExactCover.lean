import LogicUnity.CrossRepo.RnSharedExactShift
import LogicUnity.CrossRepo.RnSharedRootCode
import LogicUnity.CrossRepo.RnAnFamilyCode

/-!
# The shared-root values reduce to the least root: `W(k,n) = R_k + T_k + n`

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-SHARED-EXACT-draft.md`.
Setting: `presents (· ≤ 2) false rows` alone.

`roots k` is the set of `g 0` over labellings `g` of `0 < 1 < … < 3k` with `g 0 ≤₁ g (3k)`
and proper pairs `g (3q+2) <₂ g (3q+3)` for `q < k` (the root and the pairs of
`sharedCode k n`; the unit sources and their row-one edges are not required).  `rootMin k`
is its least element.

* `openWall_rootMin`: the least root is an open wall (a lower point reaching across would
  be a smaller root, by transitivity).
* `epoch_iso`, `reach_P`: an open wall reaching past a proper pair reaches `X + P`, and
  then `[X, X + P] ≅ [ε₀, P]` (its zero atoms are fixed by `not_rows2_of_reach`).
* `tail_pair_lower`: above such a root, inside its reach, every proper pair `(x, y)` with
  `y > X + Bw j` has `y ≥ X + Bw (j+1)`.  The first epoch holds one pair; above `X + P` the
  relative-wall shift (`relative_shift`, B1) moves pairs to the base, where A-R1040's
  `pair_lower` applies.
* **`value_eq_rootMin`**: for every `k ≥ 1` and `n`,
  `W(k,n) = RnSharedRootCode.value k n = rootMin k + Bw k + n`, where
  `Bw k = ε₀·(ω·k+1) = T_k`.  The explicit cover is `rootMin k`, then A-R1040's serial
  cover `mu k` translated by `rootMin k`.
-/

namespace LogicUnity.CrossRepo.RnSharedExact

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnAnFamily (chain_lt chain_le chain_add interior_of_iso no_pair_above
  rows1_between not_rows2_succ_target)
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e
local notation "wT" => LogicUnity.CrossRepo.RnTopPoint.w

/-! ### 1. Bookkeeping -/

theorem Bw_one : Bw 1 = P := by simp [Bw]

theorem P_add_Bw : ∀ m : ℕ, P + Bw m = Bw (m + 1)
  | 0 => by simp [Bw]
  | m + 1 => by rw [Bw_succ, ← add_assoc, P_add_Bw m, ← Bw_succ]

theorem P_le_Bw {m : ℕ} (hm : 1 ≤ m) : P ≤ Bw m := by
  rw [← Bw_one]; exact Bw_strictMono.monotone hm

theorem omega_le_off (r : ℕ) : ω ≤ off r :=
  (omega0_lt_epsilon 0).le.trans (eps_le_off r)

theorem omega_le_Bw_off (m r : ℕ) : ω ≤ Bw m + off r :=
  (omega_le_off r).trans le_add_self

/-- A tail unit `R + (Bw (m+1) + a)` sits at `R + P + 1 + (Bw m + a)`. -/
theorem tail_point (R : Ord) (m r : ℕ) :
    R + (Bw (m + 1) + off r) = R + P + 1 + (Bw m + off r) := by
  rw [← P_add_Bw, add_assoc (R + P), one_add_of_omega0_le (omega_le_Bw_off m r),
    add_assoc R, add_assoc P]

/-! ### 2. The first epoch of a reaching open wall -/

/-- An open wall reaching `[X, X + B]`, `B ≤ P`, has `[X, X + B] ≅ [ε₀, ε₀ + B]`. -/
theorem epoch_iso (hR : presents (· ≤ 2) false rows) {X B : Ord} (hX : OpenWall rows X)
    (hB : B ≤ P) (hreach : ∀ z, X ≤ z → z ≤ X + B → rows 1 X z) :
    IsoBelow rows X eT (B + 1) := by
  apply iso_of_zero hR hX (openWall_e hR)
  intro c hc _
  have hcP : c ≤ wT + eT := hc.trans (hB.trans P_eq_we.le)
  refine ⟨iff_of_true (hreach _ le_self_add ((add_le_add_iff_left X).2 hc)) (rows1_e hR hcP),
    ?_⟩
  rcases eq_zero_or_pos c with rfl | hc0
  · simp only [add_zero]
    exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
  · refine iff_of_false ?_ (not_rows2_e hR hc0)
    rcases lt_or_ge 1 c with h1 | h1
    · exact not_rows2_of_reach hR hX ((add_lt_add_iff_left X).2 h1)
        (fun z hz hzc => hreach z hz (hzc.le.trans ((add_le_add_iff_left X).2 hc)))
    · have hc1 : c = 1 := le_antisymm h1 (by simpa using Order.add_one_le_of_lt hc0)
      subst hc1
      have hns : ∀ z, z + 1 ≠ X := by
        intro z hz
        have h := hreach (X + 1) le_self_add ((add_le_add_iff_left X).2 hc)
        rw [← hz] at h
        exact not_rows1_succ hR (lt_add_one _) h
      exact not_rows2_succ_target hR hns

/-- An open wall reaching past a proper pair above it reaches `X + P`. -/
theorem reach_P (hR : presents (· ≤ 2) false rows) {X c x y : Ord} (hX : OpenWall rows X)
    (hreach : ∀ z, X ≤ z → z ≤ c → rows 1 X z) (hXx : X < x) (hxy : x < y) (hyc : y ≤ c)
    (h2 : rows 2 x y) : X + P ≤ c := by
  by_contra hlt
  rw [not_le] at hlt
  have hXc : X ≤ c := hXx.le.trans (hxy.le.trans hyc)
  have hcB : X + (c - X) = c := Ordinal.add_sub_cancel_of_le hXc
  have hBP : c - X < P := by rw [← add_lt_add_iff_left X, hcB]; exact hlt
  have hI := epoch_iso hR hX hBP.le (fun z hz hzc => hreach z hz (hcB ▸ hzc))
  have hB1 : c - X + 1 ≤ wT + eT := by rw [← P_eq_we]; exact Order.add_one_le_of_lt hBP
  exact no_pair_above hR hB1 hI hXx.le hxy
    (by rw [← add_assoc, hcB]; exact hyc.trans_lt (lt_add_one c)) h2

/-! ### 3. Pairs above a reaching open wall -/

/-- **Pair targets above a reaching root.**  Inside the reach `c ≥ X + P` of an open wall
`X`, a proper pair `(x, y)` with `X < x` and `y > X + Bw j` has `y ≥ X + Bw (j+1)`. -/
theorem tail_pair_lower (hR : presents (· ≤ 2) false rows) {X c x y : Ord}
    (hX : OpenWall rows X) (hreach : ∀ z, X ≤ z → z ≤ c → rows 1 X z) (hXP : X + P ≤ c)
    (hXx : X < x) (hxy : x < y) (hyc : y ≤ c) (h2 : rows 2 x y) {j : ℕ}
    (hj : X + Bw j < y) : X + Bw (j + 1) ≤ y := by
  have hI : IsoBelow rows X eT (wT + eT + 1) := by
    rw [← P_eq_we]
    exact epoch_iso hR hX le_rfl (fun z hz hzc => hreach z hz (hzc.trans hXP))
  rcases le_or_gt y (X + P) with hyP | hyP
  · have hj0 : j = 0 := by
      by_contra hj0
      have : X + P ≤ X + Bw j := (add_le_add_iff_left X).2 (P_le_Bw (by omega))
      exact absurd (hj.trans_le hyP) (not_lt.2 this)
    subst hj0
    rw [zero_add, Bw_one]
    by_contra hlt
    exact no_pair_above hR le_rfl (RnAnFamily.IsoBelow.mono hI le_self_add) hXx.le hxy
      (by rw [← P_eq_we]; exact not_le.1 hlt) h2
  · have hK1y : X + P + 1 ≤ y := Order.add_one_le_of_lt hyP
    have hx : X + P + 1 ≤ x := by
      by_contra hxl
      have hxP : x ≤ X + P := Order.lt_add_one_iff.1 (not_le.1 hxl)
      have ha : X + (x - X) = x := Ordinal.add_sub_cancel_of_le hXx.le
      have ha0 : 0 < x - X := by
        rcases eq_zero_or_pos (x - X) with h0 | h0
        · rw [h0, add_zero] at ha; exact absurd ha hXx.ne
        · exact h0
      have haP : x - X ≤ wT + eT := by rw [← P_eq_we]; exact Ordinal.sub_le.2 hxP
      have h1 := rows1_between hR (hxP.trans le_self_add) hK1y (rows2_rows1 hR h2)
      have hno := interior_of_iso hR hX hI ha0 haP
      rw [ha, add_assoc X wT eT, ← P_eq_we] at hno
      exact hno h1
    have hK1c : X + P + 1 ≤ c := hK1y.trans hyc
    have hcB : X + P + 1 + (c - (X + P + 1)) = c := Ordinal.add_sub_cancel_of_le hK1c
    have hI' := relative_shift hR hX hI (B := c - (X + P + 1))
      (fun z hz hzc => hreach z hz (by rw [hcB] at hzc; exact hzc.le))
    have ex : X + P + 1 + (x - (X + P + 1)) = x := Ordinal.add_sub_cancel_of_le hx
    have ey : X + P + 1 + (y - (X + P + 1)) = y := Ordinal.add_sub_cancel_of_le hK1y
    have hdxy : x - (X + P + 1) < y - (X + P + 1) := by
      rw [← add_lt_add_iff_left (X + P + 1), ex, ey]; exact hxy
    have hdyB : y - (X + P + 1) < c - (X + P + 1) + 1 := by
      apply Order.lt_add_one_iff.2
      rw [← add_le_add_iff_left (X + P + 1), ey, hcB]; exact hyc
    have h2' : rows 2 (1 + (x - (X + P + 1))) (1 + (y - (X + P + 1))) :=
      (hI'.row (Or.inr rfl) hdxy.le hdyB).1 (by rw [ex, ey]; exact h2)
    have hy' : y = X + P + (1 + (y - (X + P + 1))) := by rw [← add_assoc, ey]
    rcases j with _ | m
    · rw [zero_add, Bw_one]; exact hyP.le
    · have hm : Bw m < 1 + (y - (X + P + 1)) := by
        have : X + P + Bw m < X + P + (1 + (y - (X + P + 1))) := by
          rw [← hy', add_assoc, P_add_Bw]; exact hj
        exact (add_lt_add_iff_left _).1 this
      have hl := (pair_lower hR ((add_lt_add_iff_left 1).2 hdxy) h2' hm).1
      rw [hy', ← P_add_Bw, ← add_assoc]
      exact (add_le_add_iff_left _).2 hl

/-- **Pair count.**  `k` successive proper pairs above a reaching open wall `X`, inside its
reach, end at or above `X + Bw k`. -/
theorem pairs_lower (hR : presents (· ≤ 2) false rows) {X c : Ord} (hX : OpenWall rows X)
    (hreach : ∀ z, X ≤ z → z ≤ c → rows 1 X z) (hXP : X + P ≤ c) {k : ℕ} {g : ℕ → Ord}
    (hmono : ∀ i, i < 3 * k → g i < g (i + 1)) (hX1 : X < g 1)
    (hpair : ∀ q, q < k → rows 2 (g (3 * q + 2)) (g (3 * q + 3))) (htop : g (3 * k) ≤ c) :
    ∀ q, q < k → X + Bw (q + 1) ≤ g (3 * q + 3) := by
  intro q
  induction q with
  | zero =>
    intro hk
    exact tail_pair_lower hR hX hreach hXP (hX1.trans (chain_lt hmono (by omega) (by omega)))
      (chain_lt hmono (by omega) (by omega)) (htop.trans' (chain_le hmono (by omega) le_rfl))
      (hpair 0 hk) (by simpa [Bw] using hX1.trans (chain_lt hmono (show 1 < 3 by omega)
        (by omega)))
  | succ q ih =>
    intro hk
    have hprev := ih (by omega)
    exact tail_pair_lower hR hX hreach hXP (hX1.trans_le (chain_le hmono (by omega) (by omega)))
      (chain_lt hmono (by omega) (by omega)) ((chain_le hmono (by omega) le_rfl).trans htop)
      (hpair _ hk) (hprev.trans_lt (chain_lt hmono (by omega) (by omega)))

/-! ### 4. Unit atoms above a reaching open wall -/

/-- Row-one and row-two atoms of a translated serial unit block. -/
theorem unit_rows (hR : presents (· ≤ 2) false rows) {X c : Ord} (hX : OpenWall rows X)
    (hreach : ∀ z, X ≤ z → z ≤ c → rows 1 X z) (hI : IsoBelow rows X eT (wT + eT + 1))
    {k q : ℕ} (hq : q < k) (hXk : X + Bw k ≤ c) {r s : ℕ} (hrs : r ≤ s) (hs : s < 3) :
    rows 1 (X + (Bw q + off r)) (X + (Bw q + off s)) ∧
      (r = 1 → s = 2 → rows 2 (X + (Bw q + off r)) (X + (Bw q + off s))) := by
  have hoff : off r ≤ off s := by
    rcases hrs.lt_or_eq with h | rfl
    · exact (off_lt h hs).le
    · exact le_rfl
  rcases q with _ | m
  · -- first epoch: `X + a ↦ ε₀ + a`
    have hsB : off s < wT + eT + 1 := Order.lt_add_one_iff.2 (P_eq_we ▸ off_le_P s)
    simp only [Bw, zero_add]
    refine ⟨(hI.row (Or.inl rfl) hoff hsB).2 ?_, fun hr1 hs2 => (hI.row (Or.inr rfl) hoff hsB).2 ?_⟩
    · have hroot : R1Calculator.PureR1.R1 eT (eT + P) :=
        RnFirstPairWitness.epsilon_reaches le_self_add
      have hloc := RnFirstPairWitness.pure_locality hroot (off s) (off_le_P s) (off r) (off_pos r)
      exact (agree_P hR (e_add_le_P (P_eq_we ▸ off_le_P s))).2 (hloc.2 (R1_off hrs hs))
    · subst hr1; subst hs2
      rw [off_one, off_two]
      show rows 2 (eT + wT) (eT + (wT + eT))
      rw [e_add_w, e_add_we]
      exact rows2_w_P hR
  · -- tail: the relative-wall shift, then the epoch copy
    have hBk : ∀ t, t < 3 → Bw (m + 1) + off t ≤ Bw k := fun t ht =>
      ((add_le_add_iff_left _).2 (off_le_P t)).trans
        (Bw_strictMono.monotone (show m + 1 + 1 ≤ k by omega))
    have hK1c : X + P + 1 ≤ c := by
      have h2 : X + P + 1 ≤ X + (Bw (m + 1) + off 0) := by
        rw [tail_point]; exact le_self_add
      exact h2.trans (((add_le_add_iff_left X).2 (hBk 0 (by omega))).trans hXk)
    have hcB : X + P + 1 + (c - (X + P + 1)) = c := Ordinal.add_sub_cancel_of_le hK1c
    have hI' := relative_shift hR hX hI (B := c - (X + P + 1))
      (fun z hz hzc => hreach z hz (by rw [hcB] at hzc; exact hzc.le))
    have hsB : Bw m + off s < c - (X + P + 1) + 1 := by
      apply Order.lt_add_one_iff.2
      rw [← add_le_add_iff_left (X + P + 1), hcB, ← tail_point]
      exact ((add_le_add_iff_left X).2 (hBk s hs)).trans hXk
    rw [tail_point, tail_point]
    have hle : Bw m + off r ≤ Bw m + off s := (add_le_add_iff_left _).2 hoff
    have e1 : ∀ t, 1 + (Bw m + off t) = Bw m + off t := fun t =>
      one_add_of_omega0_le (omega_le_Bw_off m t)
    have base1 : rows 1 (Bw m + off r) (Bw m + off s) :=
      (epoch_copy hR m hoff).1.2 ((agree_P hR (off_le_P s)).2 (R1_off hrs hs))
    refine ⟨(hI'.row (Or.inl rfl) hle hsB).2 (by rw [e1, e1]; exact base1),
      fun hr1 hs2 => (hI'.row (Or.inr rfl) hle hsB).2 ?_⟩
    rw [e1, e1]
    subst hr1; subst hs2
    refine (epoch_copy hR m hoff).2.2 ?_
    rw [off_one, off_two]
    exact RnFirstPairWitness.firstPair_witness_of_presents' hR

/-! ### 5. The least shared root -/

/-- The root and the proper pairs of `sharedCode k n`, on natural indices. -/
def SCw (rows : Rows) (k : ℕ) (g : ℕ → Ord) : Prop :=
  (∀ i, i < 3 * k → g i < g (i + 1)) ∧ rows 1 (g 0) (g (3 * k)) ∧
    ∀ q, q < k → rows 2 (g (3 * q + 2)) (g (3 * q + 3))

/-- Roots of `k` successive proper pairs reached in row one. -/
def roots (rows : Rows) (k : ℕ) : Set Ord := {X | ∃ g, SCw rows k g ∧ g 0 = X}

/-- **The least shared root** `R_k`. -/
noncomputable def rootMin (rows : Rows) (k : ℕ) : Ord := sInf (roots rows k)

/-- A cover read on natural indices. -/
noncomputable def ext {k n : ℕ} (f : Fin (size (RnSharedRootCode.sharedCode k n)) → Ord)
    (i : ℕ) : Ord :=
  if h : i < size (RnSharedRootCode.sharedCode k n) then f ⟨i, h⟩ else 0

theorem ext_eq {k n : ℕ} (f : Fin (size (RnSharedRootCode.sharedCode k n)) → Ord) {i : ℕ}
    (h : i < 3 * k + 1 + n) :
    ext f i = f ⟨i, by rw [RnSharedRootCode.sharedCode_size]; exact h⟩ := by
  simp [ext, RnSharedRootCode.sharedCode_size, h]

section Covers

variable {k n : ℕ} {f : Fin (size (RnSharedRootCode.sharedCode k n)) → Ord}

theorem ext_mono (hf : covers rows 2 (RnSharedRootCode.sharedCode k n) f) :
    ∀ i, i < 3 * k + n → ext f i < ext f (i + 1) := by
  intro i hi
  rw [ext_eq f (by omega), ext_eq f (by omega)]
  exact hf.1 (show (⟨i, _⟩ : Fin _) < ⟨i + 1, _⟩ from Nat.lt_succ_self i)

theorem scw_of_covers (hf : covers rows 2 (RnSharedRootCode.sharedCode k n) f) :
    SCw rows k (ext f) := by
  refine ⟨fun i hi => ext_mono hf i (by omega), ?_, fun q hq => ?_⟩
  · rw [ext_eq f (by omega), ext_eq f (by omega)]
    exact hf.2 1 (by decide) ⟨0, _⟩ ⟨3 * k, _⟩
      ((RnSharedRootCode.sharedCode_first (i := 0) (j := 3 * k) (by omega) (by omega)).2
        (by unfold RnSharedRootCode.first; omega))
  · rw [ext_eq f (by omega), ext_eq f (by omega)]
    exact hf.2 2 le_rfl ⟨3 * q + 2, _⟩ ⟨3 * q + 3, _⟩
      ((RnSharedRootCode.sharedCode_second (i := 3 * q + 2) (j := 3 * q + 3) (by omega)
        (by omega)).2 (by unfold RnSharedRootCode.second; omega))

end Covers

theorem roots_nonempty (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    (roots rows k).Nonempty := by
  obtain ⟨f, hf⟩ := RnSharedRootCode.sharedCode_coverable hR k 0
  exact ⟨_, ext f, scw_of_covers hf, rfl⟩

theorem rootMin_mem (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    rootMin rows k ∈ roots rows k := csInf_mem (roots_nonempty hR k)

theorem rootMin_le {k : ℕ} {X : Ord} (h : X ∈ roots rows k) : rootMin rows k ≤ X :=
  csInf_le' h

/-- **The least root is an open wall.** -/
theorem openWall_rootMin (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    OpenWall rows (rootMin rows k) := by
  intro u hu y hy h
  obtain ⟨g, hg, hg0⟩ := rootMin_mem hR k
  have hu1 : rows 1 u (rootMin rows k) := rows1_between hR hu.le hy h
  have hut : rows 1 u (g (3 * k)) :=
    Proofs.N61.rowOne_transitive hR (show (1 : ℕ) ≤ 2 by decide) hu1 (hg0 ▸ hg.2.1)
  let g' : ℕ → Ord := fun i => if i = 0 then u else g i
  have hg' : SCw rows k g' := by
    refine ⟨fun i hi => ?_, ?_, fun q hq => ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp only [g', if_pos rfl, if_neg (show (0 : ℕ) + 1 ≠ 0 by omega)]
        have := hg.1 0 (by omega)
        rw [hg0] at this
        exact hu.trans this
      · simp only [g', if_neg (show i ≠ 0 by omega), if_neg (show i + 1 ≠ 0 by omega)]
        exact hg.1 i hi
    · simp only [g', if_pos rfl, if_neg (show 3 * k ≠ 0 by omega)]
      exact hut
    · simp only [g', if_neg (show 3 * q + 2 ≠ 0 by omega), if_neg (show 3 * q + 3 ≠ 0 by omega)]
      exact hg.2.2 q hq
  exact (not_le.2 hu) (rootMin_le ⟨g', hg', by simp [g']⟩)

/-! ### 6. `W(k,n) = R_k + T_k + n` -/

/-- **Exactness modulo the root.**  For every `k ≥ 1` and `n`, the shared-root value is the
least shared root followed by the serial wall: `W(k,n) = R_k + Bw k + n`, with
`Bw k = ε₀·(ω·k+1)`.  The least cover is `R_k`, then the serial least cover of A-R1040
translated by `R_k`, then the free tail. -/
theorem value_eq_rootMin (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    RnSharedRootCode.value k n = rootMin rows k + Bw k + n := by
  set R := rootMin rows k with hRdef
  obtain ⟨g0, hg0, hg00⟩ := rootMin_mem hR k
  have hg00' : g0 0 = R := hg00
  have hRW : OpenWall rows R := openWall_rootMin hR hk
  have hreach : ∀ z, R ≤ z → z ≤ g0 (3 * k) → rows 1 R z := fun z hz hzc =>
    rows1_between hR hz hzc (by rw [← hg00']; exact hg0.2.1)
  have hmono := hg0.1
  have hR1 : R < g0 1 := by rw [← hg00']; exact hmono 0 (by omega)
  have hpair := hg0.2.2
  have hRP : R + P ≤ g0 (3 * k) :=
    reach_P hR hRW hreach (hR1.trans (chain_lt hmono (show 1 < 2 by omega) (by omega)))
      (chain_lt hmono (show 2 < 3 by omega) (by omega)) (chain_le hmono (by omega) le_rfl)
      (by simpa using hpair 0 hk)
  have hRk : R + Bw k ≤ g0 (3 * k) := by
    have := pairs_lower hR hRW hreach hRP hmono hR1 hpair le_rfl (k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega, show 3 * (k - 1) + 3 = 3 * k by omega] at this
  have hI : IsoBelow rows R eT (wT + eT + 1) := by
    rw [← P_eq_we]
    exact epoch_iso hR hRW le_rfl (fun z hz hzc => hreach z hz (hzc.trans hRP))
  -- the explicit cover
  let e : ℕ → Ord := fun i => if i = 0 then R else R + mu k (i - 1)
  have e0 : e 0 = R := if_pos rfl
  have es : ∀ i, i ≠ 0 → e i = R + mu k (i - 1) := fun i hi => if_neg hi
  have hmu_pos : ∀ i, 0 < mu k i := by
    intro i
    by_cases h : i < 3 * k
    · exact lt_of_le_of_lt (by simp) (mu_block_gt h)
    · exact lt_of_le_of_lt (by simp) (mu_tail_gt (k := k) (i := i) (by omega))
  have he_mono : StrictMono e := by
    intro i j hij
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [e0, es j (by omega)]
      exact lt_add_pos R (hmu_pos _)
    · rw [es i (by omega), es j (by omega)]
      exact (add_lt_add_iff_left R).2 (mu_lt (by omega))
  have hblock : ∀ i, 1 ≤ i → i ≤ 3 * k →
      e i = R + (Bw ((i - 1) / 3) + off ((i - 1) % 3)) := fun i h1 h2 => by
    rw [es i (by omega), mu_block (by omega)]
  have hrel1 : ∀ i j, RnSharedRootCode.first k i j → rows 1 (e i) (e j) := by
    intro i j h
    obtain ⟨hle, h⟩ := h
    rcases h with rfl | ⟨hj3, h⟩
    · exact rows_refl hR one_pos (by decide) _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact rows_refl hR one_pos (by decide) _
      rw [e0, hblock j hj hj3]
      refine hreach _ le_self_add (le_trans ?_ hRk)
      exact (add_le_add_iff_left R).2 (((add_le_add_iff_left _).2 (off_le_P _)).trans
        (Bw_strictMono.monotone (show (j - 1) / 3 + 1 ≤ k by omega)))
    · have hb : (i - 1) / 3 = (j - 1) / 3 := by rcases h with h | h <;> omega
      rw [hblock i hi (by omega), hblock j (by omega) hj3, hb]
      exact (unit_rows hR hRW hreach hI (show (j - 1) / 3 < k by omega) hRk
        (show (i - 1) % 3 ≤ (j - 1) % 3 by omega) (Nat.mod_lt _ (by omega))).1
  have hrel2 : ∀ i j, RnSharedRootCode.second k i j → rows 2 (e i) (e j) := by
    intro i j h
    rcases h with rfl | ⟨hi3, rfl, hj3⟩
    · exact rows_refl hR two_pos le_rfl _
    rw [hblock i (by omega) (by omega), hblock (i + 1) (by omega) hj3,
      show (i + 1 - 1) / 3 = (i - 1) / 3 by omega]
    exact (unit_rows hR hRW hreach hI (show (i - 1) / 3 < k by omega) hRk
      (show (i - 1) % 3 ≤ (i + 1 - 1) % 3 by omega) (Nat.mod_lt _ (by omega))).2
      (by omega) (by omega)
  have hcov : covers rows 2 (RnSharedRootCode.sharedCode k n) (fun i => e i.val) := by
    refine ⟨fun i j hij => he_mono hij, ?_⟩
    intro r hr i j hij
    have hi : (i : ℕ) < 3 * k + 1 + n := lt_of_lt_of_eq i.isLt (RnSharedRootCode.sharedCode_size k n)
    have hj : (j : ℕ) < 3 * k + 1 + n := lt_of_lt_of_eq j.isLt (RnSharedRootCode.sharedCode_size k n)
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · exact (hR.1 _ _).2 (he_mono.monotone (by simpa [rel] using hij))
    · exact hrel1 _ _ ((RnSharedRootCode.sharedCode_first hi hj).1 hij)
    · exact hrel2 _ _ ((RnSharedRootCode.sharedCode_second hi hj).1 hij)
  apply le_antisymm
  · have hg := RnHardWall.isGreatest_last (m := size (RnSharedRootCode.sharedCode k n))
      (by rw [RnSharedRootCode.sharedCode_size]; omega) hcov.1
    have htop : e (size (RnSharedRootCode.sharedCode k n) - 1) = R + Bw k + n := by
      rw [RnSharedRootCode.sharedCode_size, es _ (by omega),
        show 3 * k + 1 + n - 1 - 1 = 3 * k + n - 1 by omega, mu_top hk, add_assoc]
    simp only at hg
    rw [htop] at hg
    exact (RnSharedRootCode.value_spec hR k n).2 ⟨_, hcov, hg⟩
  · obtain ⟨f, hf, hfV⟩ := (RnSharedRootCode.value_spec hR k n).1
    have hsc := scw_of_covers hf
    have hRX : R ≤ ext f 0 := rootMin_le ⟨_, hsc, rfl⟩
    have h3k : R + Bw k ≤ ext f (3 * k) := by
      rcases le_or_gt (ext f (3 * k)) (g0 (3 * k)) with hle | hgt
      · have := pairs_lower hR hRW hreach hRP hsc.1 (hRX.trans_lt (hsc.1 0 (by omega)))
          hsc.2.2 hle (k - 1) (by omega)
        rwa [show k - 1 + 1 = k by omega, show 3 * (k - 1) + 3 = 3 * k by omega] at this
      · exact hRk.trans hgt.le
    have hadd := chain_add (ext_mono hf) (3 * k) n le_rfl
    have hstep : R + Bw k + (n : Ord) ≤ ext f (3 * k) + (n : Ord) := add_le_add h3k le_rfl
    calc R + Bw k + (n : Ord) ≤ ext f (3 * k) + (n : Ord) := hstep
      _ ≤ ext f (3 * k + n) := hadd
      _ = f ⟨3 * k + n, _⟩ := ext_eq f (by omega)
      _ ≤ RnSharedRootCode.value k n := hfV.2 ⟨_, rfl⟩

/-- In the conjecture's form: `W(k,n) = R_k + ε₀·(ω·k+1) + n`. -/
theorem value_eq_rootMin' (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    RnSharedRootCode.value k n = rootMin rows k + ε₀ * (ω * (k : Ord) + 1) + n := by
  rw [value_eq_rootMin hR hk, Bw_eq hk]

end LogicUnity.CrossRepo.RnSharedExact

#print axioms LogicUnity.CrossRepo.RnSharedExact.tail_pair_lower
#print axioms LogicUnity.CrossRepo.RnSharedExact.openWall_rootMin
#print axioms LogicUnity.CrossRepo.RnSharedExact.value_eq_rootMin
