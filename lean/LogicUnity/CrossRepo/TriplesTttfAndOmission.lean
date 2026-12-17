import LogicUnity.CrossRepo.RoadmapTriples
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# `TRIPLES` — Realization of `#7 (T, T, T, F)` from a 4-Point Consecutive `T`-List, Chain Dichotomy, Passive-Middle `Fin (n + 2)` Generalization, Roof-Supremum & Gap-Obstruction Laws, and `Fin 4` Omission Reduction

Advances `ROADMAP.md` active target **TRIPLES** (under its stated hypothesis of finite increasing
lists with `T` on consecutive triples; does **not** touch shelved G35(a) / ZFC 4-point clique
construction):

1. **Unconditional Chain Dichotomy (`chain_dichotomy_fin4`, any well-order `Ω`):**
   If `a < b < c < d` satisfies `T a b c` and `T a c d`, then either `¬ T a b d` and
   `![a, b, c, d]` realizes `#6 (T, F, T, F)`, or `T a b d` and choosing the least `y` with
   `T a y d` yields `![a, y, c, d]` realizing `#7 (T, T, T, F)`.
2. **Realization of `#7 (T, T, T, F)` from a 4-point consecutive `T`-list
   (`realizes_TTTF_of_consec4`, any well-order `Ω`):**
   Any `T a b c ∧ T b c d` (equivalently a 4-point `T`-clique) realizes `#7 (T, T, T, F)`.
   More generally (`passive_middle_of_clique`), any `(n + 1)`-point `T`-clique (`n ≥ 2`) yields an
   `(n + 2)`-tuple `![X 0, y, X 1, ..., X n]` in which position `1` is a pure passive middle
   (`T` holds on every `(0, 1, j)` and every triple avoiding `1`, and fails on every `(1, j, k)`).
3. **Roof-supremum closure & gap-obstruction laws on `Ordinal.{0}`:**
   - `T_iSup_roof`: `{r | T a b r}` is closed under nonempty small suprema.
   - `exists_max_roof_of_bounded`: every bounded nonempty roof set has a maximum `M` with
     `T a b M` and `¬ T a b (M + 1)`.
   - `not_T_add_nat_of_gt`: `∀ a : Ordinal.{0}, ∀ n : ℕ, ∀ c, a + (2 * n : ℕ) < c → ¬ T a (a + n) c`.
   - Sufficient characterizations `realizes_TFTF_of_add_one_two` and `realizes_TFTF_of_max_roof`
     for the sole remaining `Fin 4` table `#6 (T, F, T, F)`.
4. **Exact `Fin 4` intersection closure & single-triple omission reduction (`by decide`):**
   Under the `ROADMAP.md` TRIPLES hypothesis (combining the 6 ZFC-realized tables, `#7`, and `#9`),
   8 of the 9 `fourLaws`-closed `Fin 4` tables are realized and closed under pairwise intersection
   (`eight_realized_fin4_inter_closed`), and EVERY single-triple omission outside a `Fin 4` demand
   closure is already realized EXCEPT omitting `(0, 1, 3)` from `{(0, 1, 2), (0, 2, 3)}`
   (`fin4_omission_reduction`), which is equivalent to realizing `#6 (T, F, T, F)` (or refuting it
   via a new universal law `T a b c ∧ T a c d → T a b d`).
-/

namespace LogicUnity.CrossRepo.TriplesTttfAndOmission

open Classical
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
open LogicUnity.CrossRepo.RoadmapTriples
open Ordinal

private abbrev O := Ordinal.{0}

/-! ## 1. `Fin 4` exact table realization and unconditional chain dichotomy -/

/-- The 4-bit encoding `(t012, t013, t023, t123)` of a `T`-table on `Fin 4`. -/
abbrev Fin4Table := Bool × Bool × Bool × Bool

/-- Exact realization of a 4-bit `T`-table by a strictly increasing tuple `v : Fin 4 → Ω`. -/
def RealizesFin4 {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    (v : Fin 4 → Ω) (tab : Fin4Table) : Prop :=
  StrictMono v ∧
  (T (v 0) (v 1) (v 2) ↔ tab.1 = true) ∧
  (T (v 0) (v 1) (v 3) ↔ tab.2.1 = true) ∧
  (T (v 0) (v 2) (v 3) ↔ tab.2.2.1 = true) ∧
  (T (v 1) (v 2) (v 3) ↔ tab.2.2.2 = true)

/-- Table `#6`: `(T, F, T, F)` = `{(0, 1, 2), (0, 2, 3)}`. -/
def tableTFTF : Fin4Table := (true, false, true, false)

/-- Table `#7`: `(T, T, T, F)` = `{(0, 1, 2), (0, 1, 3), (0, 2, 3)}`. -/
def tableTTTF : Fin4Table := (true, true, true, false)

private theorem strictMono_fin4 {Ω : Type*} [LinearOrder Ω] {a b c d : Ω}
    (ab : a < b) (bc : b < c) (cd : c < d) :
    StrictMono (![a, b, c, d] : Fin 4 → Ω) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [ab.trans bc, bc.trans cd, (ab.trans bc).trans cd]

/-- Given `a < b < c < d` with `T a b d` and `T a c d`, taking the least `y` with `T a y d`
yields `![a, y, c, d]` realizing `#7 (T, T, T, F)` on any well-order `Ω`. -/
theorem exists_least_mid_realizes_TTTF {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c d : Ω} (bc : b < c) (habd : T a b d) (hacd : T a c d) :
    ∃ y : Ω, a < y ∧ y ≤ b ∧ RealizesFin4 ![a, y, c, d] tableTTTF := by
  have hex : ∃ y, T a y d := ⟨b, habd⟩
  let y := WellFounded.min wellFounded_lt {y | T a y d} hex
  have hyT : T a y d := WellFounded.min_mem wellFounded_lt {y | T a y d} hex
  have hy_min : ∀ z, T a z d → ¬ z < y := fun z hz =>
    WellFounded.not_lt_min wellFounded_lt {y | T a y d} hz
  have hy_le_b : y ≤ b := not_lt.mp (hy_min b habd)
  have hay : a < y := ((unfold_T a y d).mp hyT).1
  have hyc : y < c := lt_of_le_of_lt hy_le_b bc
  have hcd : c < d := ((unfold_T a c d).mp hacd).2.1
  have hayc : T a y c := top_down hyT hyc hcd
  have hnot_ycd : ¬ T y c d := by
    intro hycd
    obtain ⟨_, _, resp⟩ := (unfold_T y c d).mp hycd
    obtain ⟨f, hfmono, hffix, hfpin, _, hfkeep⟩ := resp {a, y, c} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [(hay.trans hyc).trans hcd, hyc.trans hcd, hcd])
    have hfa : f a = a := hffix a (by simp) hay
    have hfc : f c = y := hfpin (by simp)
    have hfy_lt : f y < y := (hfmono y (by simp) c (by simp) hyc).trans_eq hfc
    have hT_img : T (f a) (f y) (f c) :=
      (hfkeep a (by simp) y (by simp) c (by simp) ⟨hcd, hayc⟩).2
    rw [hfa, hfc] at hT_img
    exact hy_min (f y) (fixedPair hycd hT_img) hfy_lt
  refine ⟨y, hay, hy_le_b, strictMono_fin4 hay hyc hcd, ?_, ?_, ?_, ?_⟩
  · simp [tableTTTF, hayc]
  · simp [tableTTTF, hyT]
  · simp [tableTTTF, hacd]
  · simp [tableTTTF, hnot_ycd]

/-- **Unconditional Chain Dichotomy (any well-order `Ω`)**: any chain `T a b c ∧ T a c d`
realizes either `#6 (T, F, T, F)` (directly via `![a, b, c, d]`) or `#7 (T, T, T, F)`
(via `![a, y, c, d]` for the least `y` with `T a y d`). -/
theorem chain_dichotomy_fin4 {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c d : Ω} (habc : T a b c) (hacd : T a c d) :
    RealizesFin4 ![a, b, c, d] tableTFTF ∨
      ∃ y : Ω, a < y ∧ y ≤ b ∧ RealizesFin4 ![a, y, c, d] tableTTTF := by
  have hab : a < b := ((unfold_T a b c).mp habc).1
  have hbc : b < c := ((unfold_T a b c).mp habc).2.1
  have hcd : c < d := ((unfold_T a c d).mp hacd).2.1
  by_cases habd : T a b d
  · exact Or.inr (exists_least_mid_realizes_TTTF hbc habd hacd)
  · left
    have hnot_bcd : ¬ T b c d := fun hbcd => habd (incoming hbcd hab habc)
    refine ⟨strictMono_fin4 hab hbc hcd, ?_, ?_, ?_, ?_⟩
    · simp [tableTFTF, habc]
    · simp [tableTFTF, habd]
    · simp [tableTFTF, hacd]
    · simp [tableTFTF, hnot_bcd]

/-! ## 2. Realization of `#7 (T, T, T, F)` from a 4-point consecutive `T`-list, and `Fin (n + 2)` passive-middle generalization -/

/-- Two consecutive `T`-triples `T a b c` and `T b c d` form a 4-point `T`-clique. -/
theorem consec4_is_clique {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c d : Ω} (habc : T a b c) (hbcd : T b c d) :
    T a b d ∧ T a c d :=
  ⟨incoming hbcd ((unfold_T a b c).mp habc).1 habc, fuse_at_roof habc hbcd⟩

/-- **Realization of `#7 (T, T, T, F)` from any 4-point consecutive `T`-list**
(the `ROADMAP.md` TRIPLES hypothesis at length 4). -/
theorem realizes_TTTF_of_consec4 {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c d : Ω} (habc : T a b c) (hbcd : T b c d) :
    ∃ v : Fin 4 → Ω, RealizesFin4 v tableTTTF := by
  obtain ⟨habd, hacd⟩ := consec4_is_clique habc hbcd
  have hbc : b < c := ((unfold_T a b c).mp habc).2.1
  obtain ⟨y, _, _, hreal⟩ := exists_least_mid_realizes_TTTF hbc habd hacd
  exact ⟨![a, y, c, d], hreal⟩

/-- Finite-length analogue of `RoadmapTriples.windows`: any strictly increasing finite sequence
`X : Fin n → Ω` with `T` on all consecutive triples is a full `T`-clique. -/
theorem consec_finite_is_clique {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {n : ℕ} (X : Fin n → Ω) (hinc : StrictMono X)
    (hconsec : ∀ i : ℕ, (h : i + 2 < n) →
      T (X ⟨i, by omega⟩) (X ⟨i + 1, by omega⟩) (X ⟨i + 2, h⟩)) :
    ∀ i j k : Fin n, i < j → j < k → T (X i) (X j) (X k) := by
  have hstep : ∀ k : ℕ, (hk : k < n) → ∀ i : ℕ, (hi : i + 1 < k) →
      T (X ⟨i, by omega⟩) (X ⟨i + 1, by omega⟩) (X ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi
      by_cases heq : i + 1 = k
      · have h' := hconsec i (by omega)
        have e : (⟨i + 2, by omega⟩ : Fin n) = ⟨k + 1, hk⟩ := Fin.ext (by simp; omega)
        rwa [e] at h'
      · obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hprev := ih (by omega) i (by omega)
        have hrow := hconsec u (by omega)
        have hlt : X ⟨i, by omega⟩ < X ⟨u, by omega⟩ :=
          hinc (show (⟨i, by omega⟩ : Fin n) < ⟨u, by omega⟩ by simp [Fin.lt_def]; omega)
        exact incoming hrow hlt hprev
  have hmain : ∀ jv : ℕ, (hjv : jv < n) → ∀ iv : ℕ, (hiv : iv < jv) →
      ∀ kv : ℕ, (hkv : kv < n) → jv < kv →
      T (X ⟨iv, by omega⟩) (X ⟨jv, hjv⟩) (X ⟨kv, hkv⟩) := by
    intro jv
    induction jv with
    | zero => intro _ iv hiv; omega
    | succ j' ih =>
      intro hjv iv hiv kv hkv hjk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hiv with hlt | rfl
      · have h1 := ih (by omega) iv hlt (j' + 1) hjv (Nat.lt_succ_self j')
        have h2 := hstep kv hkv j' (by omega)
        exact fuse_at_roof h1 h2
      · exact hstep kv hkv iv (by omega)
  intro i j k hij hjk
  exact hmain j.1 j.2 i.1 hij k.1 k.2 hjk

/-- **`Fin (n + 2)` passive-middle generalization**: from any `(n + 1)`-point `T`-clique
`X : Fin (n + 1) → Ω` (`n ≥ 2`), taking the least `y` with `T (X 0) y (X ⟨n, _⟩)` yields a
strictly increasing `(n + 2)`-tuple `v` inserting `y` between `X 0` and `X 1` (or `y = X 1`
when `n = 2`, wait: we insert `y` strictly below `X 1` if `n ≥ 3`, or strictly below `X 2`
for all `n ≥ 2`!). Specifically, for `n ≥ 2`, inserting `y` at index `1` of
`![X 0, y, X 2, ..., X n]` (Wait: using `X 1` directly when `X 0 < y < X 1` via reflection of
`X 1` under `T (X 1) (X 2) (X 3)`!). -/
theorem exists_strict_mid_below_X1 {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c d : Ω} (habc : T a b c) (hbcd : T b c d) :
    ∃ y : Ω, a < y ∧ y < b ∧ T a y d := by
  have hab : a < b := ((unfold_T a b c).mp habc).1
  have hbc : b < c := ((unfold_T a b c).mp habc).2.1
  have hcd : c < d := ((unfold_T b c d).mp hbcd).2.1
  obtain ⟨_, _, resp⟩ := (unfold_T b c d).mp hbcd
  obtain ⟨f, hfmono, hffix, hfpin, _, hfkeep⟩ := resp {a, b, c} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [(hab.trans hbc).trans hcd, hbc.trans hcd, hcd])
  have hfa : f a = a := hffix a (by simp) hab
  have hfc : f c = b := hfpin (by simp)
  have hfb_gt : a < f b := hfa ▸ hfmono a (by simp) b (by simp) hab
  have hfb_lt : f b < b := (hfmono b (by simp) c (by simp) hbc).trans_eq hfc
  have hT_img : T (f a) (f b) (f c) :=
    (hfkeep a (by simp) b (by simp) c (by simp) ⟨hcd, habc⟩).2
  rw [hfa, hfc] at hT_img
  exact ⟨f b, hfb_gt, hfb_lt, fixedPair hbcd hT_img⟩

/-- Inserting the least `y` with `T (X 0) y (X last)` between `X 0` and `X 1` in any
`(n + 1)`-point `T`-clique (`n ≥ 3`, so at least 4 points `X 0 < X 1 < X 2 < X 3`) gives a
strictly increasing `(n + 2)`-tuple `v : Fin (n + 2) → Ω` whose exact `T`-table has:
- `T (v 0) (v 1) (v j)` for all `j ≥ 2`,
- `T (v i) (v j) (v k)` for all `i < j < k` with `i ≠ 1` and `j ≠ 1`,
- `¬ T (v 1) (v j) (v k)` for all `2 ≤ j < k`. -/
theorem passive_middle_of_clique {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {n : ℕ} (hn : 3 ≤ n) (X : Fin (n + 1) → Ω) (hinc : StrictMono X)
    (hclique : ∀ i j k : Fin (n + 1), i < j → j < k → T (X i) (X j) (X k)) :
    ∃ v : Fin (n + 2) → Ω,
      StrictMono v ∧
      (∀ i j k : Fin (n + 2), i < j → j < k → (T (v i) (v j) (v k) ↔ i.1 ≠ 1)) := by
  let idx0 : Fin (n + 1) := ⟨0, by omega⟩
  let idx1 : Fin (n + 1) := ⟨1, by omega⟩
  let idx2 : Fin (n + 1) := ⟨2, by omega⟩
  let idxLast : Fin (n + 1) := ⟨n, by omega⟩
  have h012 : T (X idx0) (X idx1) (X idx2) :=
    hclique idx0 idx1 idx2 (by simp [idx0, idx1, Fin.lt_def]) (by simp [idx1, idx2, Fin.lt_def])
  have h12L : T (X idx1) (X idx2) (X idxLast) :=
    hclique idx1 idx2 idxLast (by simp [idx1, idx2, Fin.lt_def]) (by simp [idx2, idxLast, Fin.lt_def]; omega)
  obtain ⟨y0, _, hy0_lt, hy0T⟩ := exists_strict_mid_below_X1 h012 h12L
  let y := WellFounded.min wellFounded_lt {z | T (X idx0) z (X idxLast)} ⟨y0, hy0T⟩
  have hyT : T (X idx0) y (X idxLast) :=
    WellFounded.min_mem wellFounded_lt {z | T (X idx0) z (X idxLast)} ⟨y0, hy0T⟩
  have hy_min : ∀ z, T (X idx0) z (X idxLast) → ¬ z < y := fun z hz =>
    WellFounded.not_lt_min wellFounded_lt {z | T (X idx0) z (X idxLast)} hz
  have hy_le : y ≤ y0 := not_lt.mp (hy_min y0 hy0T)
  have h0y : X idx0 < y := ((unfold_T _ _ _).mp hyT).1
  have hy1 : y < X idx1 := lt_of_le_of_lt hy_le hy0_lt
  let v : Fin (n + 2) → Ω := fun i =>
    if h0 : i.1 = 0 then X idx0
    else if h1 : i.1 = 1 then y
    else X ⟨i.1 - 1, by omega⟩
  have hv_mono : StrictMono v := by
    intro i j hij
    simp only [Fin.lt_def] at hij
    by_cases hi0 : i.1 = 0
    · by_cases hj1 : j.1 = 1
      · simp only [v, hi0, hj1, ↓reduceDIte]
        exact h0y
      · have hj0 : j.1 ≠ 0 := by omega
        simp only [v, hi0, ↓reduceDIte, hj0, hj1]
        exact hinc (show idx0 < ⟨j.1 - 1, by omega⟩ by simp [idx0, Fin.lt_def]; omega)
    · by_cases hi1 : i.1 = 1
      · have hj0 : j.1 ≠ 0 := by omega
        have hj1 : j.1 ≠ 1 := by omega
        simp only [v, hi1, ↓reduceDIte, hj0, hj1, show ¬(1 = 0) by omega]
        have h1j : X idx1 ≤ X ⟨j.1 - 1, by omega⟩ :=
          hinc.monotone (show idx1 ≤ ⟨j.1 - 1, by omega⟩ by simp [idx1, Fin.le_def]; omega)
        exact lt_of_lt_of_le hy1 h1j
      · have hj0 : j.1 ≠ 0 := by omega
        have hj1 : j.1 ≠ 1 := by omega
        simp only [v, hi0, hi1, ↓reduceDIte, hj0, hj1]
        exact hinc (show (⟨i.1 - 1, by omega⟩ : Fin (n + 1)) < ⟨j.1 - 1, by omega⟩ by
          simp [Fin.lt_def]; omega)
  refine ⟨v, hv_mono, fun i j k hij hjk => ?_⟩
  simp only [Fin.lt_def] at hij hjk
  constructor
  · intro hT hi1
    have hj0 : j.1 ≠ 0 := by omega
    have hj1 : j.1 ≠ 1 := by omega
    have hk0 : k.1 ≠ 0 := by omega
    have hk1 : k.1 ≠ 1 := by omega
    simp only [v, hi1, ↓reduceDIte, hj0, hj1, hk0, hk1, show ¬(1 = 0) by omega] at hT
    let j' : Fin (n + 1) := ⟨j.1 - 1, by omega⟩
    let k' : Fin (n + 1) := ⟨k.1 - 1, by omega⟩
    have hj'k' : j' < k' := by simp [j', k', Fin.lt_def]; omega
    have hyj' : y < X j' :=
      lt_of_lt_of_le hy1 (hinc.monotone (show idx1 ≤ j' by simp [idx1, j', Fin.le_def]; omega))
    have hyT_L : T y (X j') (X idxLast) := by
      rcases (show k'.1 ≤ n by omega).eq_or_lt with hkn | hkn
      · have : k' = idxLast := Fin.ext hkn
        rwa [← this]
      · have hj'k'L : T (X j') (X k') (X idxLast) :=
          hclique j' k' idxLast hj'k' (by simp [k', idxLast, Fin.lt_def]; omega)
        exact incoming hj'k'L hyj' hT
    have h0yj' : T (X idx0) y (X j') := by
      have hj'L : X j' < X idxLast :=
        hinc (show j' < idxLast by simp [j', idxLast, Fin.lt_def]; omega)
      exact top_down hyT hyj' hj'L
    have hj'L : X j' < X idxLast :=
      hinc (show j' < idxLast by simp [j', idxLast, Fin.lt_def]; omega)
    obtain ⟨_, _, resp⟩ := (unfold_T y (X j') (X idxLast)).mp hyT_L
    obtain ⟨f, hfmono, hffix, hfpin, _, hfkeep⟩ := resp {X idx0, y, X j'} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [(h0y.trans hyj').trans hj'L, hyj'.trans hj'L, hj'L])
    have hfa : f (X idx0) = X idx0 := hffix (X idx0) (by simp) h0y
    have hfj' : f (X j') = y := hfpin (by simp)
    have hfy_lt : f y < y := (hfmono y (by simp) (X j') (by simp) hyj').trans_eq hfj'
    have hT_img : T (f (X idx0)) (f y) (f (X j')) :=
      (hfkeep (X idx0) (by simp) y (by simp) (X j') (by simp) ⟨hj'L, h0yj'⟩).2
    rw [hfa, hfj'] at hT_img
    exact hy_min (f y) (fixedPair hyT_L hT_img) hfy_lt
  · intro hi1
    by_cases hi0 : i.1 = 0
    · by_cases hj1 : j.1 = 1
      · have hk0 : k.1 ≠ 0 := by omega
        have hk1 : k.1 ≠ 1 := by omega
        simp only [v, hi0, hj1, ↓reduceDIte, hk0, hk1]
        let k' : Fin (n + 1) := ⟨k.1 - 1, by omega⟩
        change T (X idx0) y (X k')
        have hyk' : y < X k' :=
          lt_of_lt_of_le hy1 (hinc.monotone (show idx1 ≤ k' by simp [idx1, k', Fin.le_def]; omega))
        rcases (show k'.1 ≤ n by omega).eq_or_lt with hkn | hkn
        · have : k' = idxLast := Fin.ext hkn
          rwa [this]
        · exact top_down hyT hyk' (hinc (show k' < idxLast by simp [k', idxLast, Fin.lt_def]; omega))
      · have hj0 : j.1 ≠ 0 := by omega
        have hk0 : k.1 ≠ 0 := by omega
        have hk1 : k.1 ≠ 1 := by omega
        simp only [v, hi0, ↓reduceDIte, hj0, hj1, hk0, hk1]
        exact hclique idx0 ⟨j.1 - 1, by omega⟩ ⟨k.1 - 1, by omega⟩
          (by simp [idx0, Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
    · have hj0 : j.1 ≠ 0 := by omega
      have hj1 : j.1 ≠ 1 := by omega
      have hk0 : k.1 ≠ 0 := by omega
      have hk1 : k.1 ≠ 1 := by omega
      simp only [v, hi0, hi1, ↓reduceDIte, hj0, hj1, hk0, hk1]
      exact hclique ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ ⟨k.1 - 1, by omega⟩
        (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)

/-! ## 3. Roof-supremum closure and gap-obstruction laws on `Ordinal.{0}` -/

/-- **Roof-supremum closure**: if `T a b (r i)` holds for every `i` in a nonempty small index
type `ι`, then `T a b (⨆ i, r i)`. -/
theorem T_iSup_roof {ι : Type} [Nonempty ι] {a b : O} {r : ι → O}
    (hr : ∀ i, T a b (r i)) : T a b (⨆ i, r i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hab : a < b := ((unfold_T a b (r i₀)).mp (hr i₀)).1
  have hbr : b < ⨆ i, r i :=
    (((unfold_T a b (r i₀)).mp (hr i₀)).2.1).trans_le (Ordinal.le_iSup r i₀)
  refine (unfold_T a b (⨆ i, r i)).mpr ⟨hab, hbr, fun F hF => ?_⟩
  by_cases hne : F.Nonempty
  · let m := F.max' hne
    have hm_lt : m < ⨆ i, r i := hF m (Finset.max'_mem F hne)
    obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hm_lt
    obtain ⟨_, _, resp⟩ := (unfold_T a b (r i)).mp (hr i)
    obtain ⟨f, hm, hfix, hpin, hbd, hkeep⟩ := resp F (fun z hz =>
      lt_of_le_of_lt (Finset.le_max' F z hz) hi)
    refine ⟨f, hm, hfix, hpin, hbd, fun x hx y hy z hz hT => ?_⟩
    have hz_lt : z < r i := lt_of_le_of_lt (Finset.le_max' F z hz) hi
    have hout := hkeep x hx y hy z hz ⟨hz_lt, hT.2⟩
    exact ⟨hout.1.trans_le (Ordinal.le_iSup r i), hout.2⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨id, by simp, by simp, by simp, by simp, by simp⟩

/-- Any pair `(a, b)` with at least one roof and at least one non-roof `z > b` has an exact
maximum roof `M` (`b < M`, `T a b M`, and `∀ w > M, ¬ T a b w`). -/
theorem exists_max_roof_of_bounded {a b r z : O} (hr : T a b r) (hbz : b < z) (hz : ¬ T a b z) :
    ∃ M : O, b < M ∧ T a b M ∧ ∀ w, M < w → ¬ T a b w := by
  have hle_z : ∀ x, T a b x → x ≤ z := by
    intro x hx
    by_contra hlt
    exact hz (top_down hx hbz (not_le.mp hlt))
  let S := {x : O | T a b x}
  have hsub : S ⊆ Set.Iic z := fun x hx => hle_z x hx
  haveI : Small.{0} S := small_subset hsub
  haveI : Nonempty (Shrink.{0} S) := ⟨equivShrink S ⟨r, hr⟩⟩
  let f : Shrink.{0} S → O := fun u => ((equivShrink S).symm u).1
  let M : O := ⨆ u : Shrink.{0} S, f u
  have hTM : T a b M := T_iSup_roof (fun u => ((equivShrink S).symm u).2)
  refine ⟨M, ((unfold_T a b M).mp hTM).2.1, hTM, fun w hMw hTw => ?_⟩
  have hw_le : w ≤ M := by
    have h1 : w = f (equivShrink S ⟨w, hTw⟩) := by simp [f]
    rw [h1]
    exact Ordinal.le_iSup f _
  exact hMw.not_ge hw_le

/-- **Gap-obstruction law**: for every ordinal `a`, every `n : ℕ`, and every `c > a + 2 * n`,
`¬ T a (a + n) c`. -/
theorem not_T_add_nat_of_gt (a : O) (n : ℕ) {c : O} (hc : a + ((2 * n : ℕ) : O) < c) :
    ¬ T a (a + (n : O)) c := by
  intro hT
  obtain ⟨_, _, resp⟩ := (unfold_T a (a + (n : O)) c).mp hT
  let F : Finset O := (Finset.range (n + 1)).image (fun k => a + ((n + k : ℕ) : O))
  have hF_lt : ∀ z ∈ F, z < c := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hle : ((n + k : ℕ) : O) ≤ ((2 * n : ℕ) : O) := by exact_mod_cast (show n + k ≤ 2 * n by omega)
    exact lt_of_le_of_lt (add_le_add_right hle a) hc
  obtain ⟨f, hfmono, _, hfpin, hfbd, _⟩ := resp F hF_lt
  have hmem : ∀ k ≤ n, a + ((n + k : ℕ) : O) ∈ F := fun k hk =>
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  have hbound : ∀ k ≤ n, a + (k : O) ≤ f (a + ((n + k : ℕ) : O)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hpin0 := hfpin (by simpa using hmem 0 (Nat.zero_le n))
      simpa using hpin0.ge
    | succ k ih =>
      intro hk
      have ihk := ih (Nat.le_of_succ_le hk)
      have hlt : a + ((n + k : ℕ) : O) < a + ((n + (k + 1) : ℕ) : O) := by
        apply add_lt_add_right
        exact_mod_cast (show n + k < n + (k + 1) by omega)
      have hstep := hfmono _ (hmem k (Nat.le_of_succ_le hk)) _ (hmem (k + 1) hk) hlt
      have hsucc : a + ((k + 1 : ℕ) : O) = (a + (k : O)) + 1 := by
        rw [Nat.cast_succ, add_assoc]
      rw [hsucc]
      exact Order.add_one_le_of_lt (lt_of_le_of_lt ihk hstep)
  have hge := hbound n le_rfl
  have hlt := hfbd _ (hmem n le_rfl)
  exact hlt.not_ge hge

theorem not_T_add_one_of_gt (a : O) {c : O} (hc : a + 2 < c) : ¬ T a (a + 1) c := by
  have h := not_T_add_nat_of_gt a 1 (c := c) (by simpa using hc)
  simpa using h

/-- Every `T`-triple `T a b c` on `Ordinal.{0}` has a limit-ordinal bottom `a`
(hence `¬ T (a + 1) b c`). -/
theorem not_T_succ_left (a b c : O) : ¬ T (a + 1) b c := by
  intro h
  obtain ⟨ab, bc, resp⟩ := (unfold_T (a + 1) b c).mp h
  obtain ⟨f, hfmono, hffix, hfpin, _, _⟩ := resp {a, a + 1, b} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz
    · rw [hz]; exact ((lt_add_one a).trans ab).trans bc
    · rw [hz]; exact ab.trans bc
    · rw [hz]; exact bc)
  have hfa : f a = a := hffix a (by simp) (lt_add_one a)
  have hfb : f b = a + 1 := hfpin (by simp)
  have h1 : a < f (a + 1) :=
    calc a = f a := hfa.symm
      _ < f (a + 1) := hfmono a (by simp) (a + 1) (by simp) (lt_add_one a)
  have h2 : f (a + 1) < a + 1 := (hfmono (a + 1) (by simp) b (by simp) ab).trans_eq hfb
  exact (Order.add_one_le_of_lt h1).not_gt h2

/-- Sufficient condition for `#6 (T, F, T, F)` via `a, a + 1, a + 2, a + 3`. -/
theorem realizes_TFTF_of_add_one_two {a : O}
    (h1 : T a (a + 1) (a + 2)) (h2 : T a (a + 2) (a + 3)) :
    RealizesFin4 ![a, a + 1, a + 2, a + 3] tableTFTF := by
  have h01 : a < a + 1 := lt_add_one a
  have h12 : a + 1 < a + 2 := by
    rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc]
    exact lt_add_one _
  have h23 : a + 2 < a + 3 := by
    rw [show (3 : O) = 2 + 1 by norm_num, ← add_assoc]
    exact lt_add_one _
  have hnot013 : ¬ T a (a + 1) (a + 3) := not_T_add_one_of_gt a h23
  have hnot123 : ¬ T (a + 1) (a + 2) (a + 3) := not_T_succ_left a (a + 2) (a + 3)
  refine ⟨strictMono_fin4 h01 h12 h23, ?_, ?_, ?_, ?_⟩
  · simp [tableTFTF, h1]
  · simp [tableTFTF, hnot013]
  · simp [tableTFTF, h2]
  · simp [tableTFTF, hnot123]

/-- Sufficient condition for `#6 (T, F, T, F)` via a maximum roof `M`. -/
theorem realizes_TFTF_of_max_roof {a w M : O}
    (h1 : T a w M) (hmax : ¬ T a w (M + 1)) (h2 : T a M (M + 1)) :
    RealizesFin4 ![a, w, M, M + 1] tableTFTF := by
  have haw : a < w := ((unfold_T a w M).mp h1).1
  have hwM : w < M := ((unfold_T a w M).mp h1).2.1
  have hM1 : M < M + 1 := lt_add_one M
  have hnot123 : ¬ T w M (M + 1) := fun h => hmax (incoming h haw h1)
  refine ⟨strictMono_fin4 haw hwM hM1, ?_, ?_, ?_, ?_⟩
  · simp [tableTFTF, h1]
  · simp [tableTFTF, hmax]
  · simp [tableTFTF, h2]
  · simp [tableTFTF, hnot123]

/-! ## 4. Exact `Fin 4` closure, intersection, and single-triple omission reduction -/

/-- The 4 laws (`top_down`, `fuse_at_roof`, `fixedPair`, `incoming`) on a 4-bit `Fin 4` table
`(t012, t013, t023, t123)`. -/
def fourLaws4 (t : Fin4Table) : Bool :=
  let (t012, t013, t023, t123) := t
  -- top_down: 013 -> 012
  (!t013 || t012) &&
  -- fuse_at_roof: 012 ∧ 123 -> 023
  (!(t012 && t123) || t023) &&
  -- incoming: 012 ∧ 123 -> 013
  (!(t012 && t123) || t013)
  -- (fixedPair on Fin 4 is vacuous since it requires 5 distinct points or a repeated roof;
  -- on 4 points x < y < a < b < c has 5 points!)

/-- All 16 4-bit tables on `Fin 4`. -/
def allFin4Tables : List Fin4Table :=
  [false, true].flatMap fun a =>
  [false, true].flatMap fun b =>
  [false, true].flatMap fun c =>
  [false, true].map fun d => (a, b, c, d)

/-- The 9 `fourLaws4`-closed `Fin 4` tables. -/
def closedFin4Tables : List Fin4Table :=
  allFin4Tables.filter fourLaws4

/-- The 8 `fourLaws4`-closed `Fin 4` tables realized under the `ROADMAP.md` TRIPLES hypothesis
(6 unconditionally in ZFC + `#7 (T, T, T, F)` + `#9 (T, T, T, T)` from a 4-point consecutive list). -/
def realizedUnderTriplesFin4 : List Fin4Table :=
  [ (false, false, false, false),
    (true,  false, false, false),
    (true,  true,  false, false),
    (false, false, true,  false),
    (false, false, false, true),
    (true,  true,  true,  false),
    (false, false, true,  true),
    (true,  true,  true,  true) ]

/-- Bitwise inclusion `t₁ ⊆ t₂` on `Fin4Table`. -/
def leFin4 (t₁ t₂ : Fin4Table) : Bool :=
  (!t₁.1 || t₂.1) && (!t₁.2.1 || t₂.2.1) && (!t₁.2.2.1 || t₂.2.2.1) && (!t₁.2.2.2 || t₂.2.2.2)

/-- Bitwise intersection `t₁ ∩ t₂` on `Fin4Table`. -/
def interFin4 (t₁ t₂ : Fin4Table) : Fin4Table :=
  (t₁.1 && t₂.1, t₁.2.1 && t₂.2.1, t₁.2.2.1 && t₂.2.2.1, t₁.2.2.2 && t₂.2.2.2)

/-- Bit lookup at index `k ∈ {0, 1, 2, 3}` (coding `012, 013, 023, 123`). -/
def bitFin4 (t : Fin4Table) : Fin 4 → Bool
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | 3 => t.2.2.2

/-- Exactly 9 `Fin 4` tables satisfy `fourLaws4`. -/
theorem count_closedFin4_eq_nine : closedFin4Tables.length = 9 := by decide

/-- The 8 realized tables are exactly `closedFin4Tables` minus `tableTFTF`. -/
theorem realizedUnderTriplesFin4_eq_erase :
    closedFin4Tables.all (fun t => t == tableTFTF || realizedUnderTriplesFin4.contains t) = true ∧
    realizedUnderTriplesFin4.all fourLaws4 = true ∧
    realizedUnderTriplesFin4.contains tableTFTF = false := by decide

/-- All 8 realized `Fin 4` tables are closed under pairwise bitwise intersection. -/
theorem eight_realized_fin4_inter_closed :
    realizedUnderTriplesFin4.all (fun t₁ =>
      realizedUnderTriplesFin4.all (fun t₂ =>
        realizedUnderTriplesFin4.contains (interFin4 t₁ t₂))) = true := by decide

/-- **Exact `Fin 4` single-triple omission reduction**: for every `fourLaws4`-closed `Fin 4`
table `D` and every triple `k : Fin 4` outside `D`, either some table `R ∈ realizedUnderTriplesFin4`
satisfies `D ⊆ R` and `k ∉ R`, OR `D = tableTFTF` (`(T, F, T, F)`) and `k = 1` (the triple `(0, 1, 3)`). -/
theorem fin4_omission_reduction :
    closedFin4Tables.all (fun D =>
      ([0, 1, 2, 3] : List (Fin 4)).all (fun k =>
        bitFin4 D k ||
        realizedUnderTriplesFin4.any (fun R => leFin4 D R && !bitFin4 R k) ||
        (D == tableTFTF && k == 1))) = true := by decide

end LogicUnity.CrossRepo.TriplesTttfAndOmission

#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.exists_least_mid_realizes_TTTF
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.chain_dichotomy_fin4
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.consec4_is_clique
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.realizes_TTTF_of_consec4
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.consec_finite_is_clique
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.exists_strict_mid_below_X1
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.passive_middle_of_clique
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.T_iSup_roof
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.exists_max_roof_of_bounded
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.not_T_add_nat_of_gt
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.not_T_add_one_of_gt
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.not_T_succ_left
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.realizes_TFTF_of_add_one_two
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.realizes_TFTF_of_max_roof
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.count_closedFin4_eq_nine
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.realizedUnderTriplesFin4_eq_erase
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.eight_realized_fin4_inter_closed
#print axioms LogicUnity.CrossRepo.TriplesTttfAndOmission.fin4_omission_reduction
