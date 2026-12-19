import LogicUnity.CrossRepo.JointPinsQFreeResetReduction
import LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
import R1Calculator.Correctness

/-!
# JOINTPINS (`E` side): All-Roof `covBy` / Finite-Step Top-Source Invariance,
# Equal-Roof Lowering, and Sharpened `ResidualQFreeResetKeepLe`

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS`, `E`-side: `S_E = C_E`, successor
`leastFailParam` / `StrictQFreeResetKeepLe` blocking lemma of A-R1619 and
`JointPinsQFreeResetReduction`).

All theorems are **unconditional in ZFC** over any `[LinearOrder Ω] [WellFoundedLT Ω]`
(no normal measure, no large-cardinal hypothesis, no `sorry`, no `native_decide`).

## Main results

1. **General ZFC `covBy` row-lowering laws at arbitrary roofs (`Section 1`):**
   - `not_E_zero_covBy_lt`: for `q ⋖ p` and any `E m u v`, `¬ (u 0 = p ∧ p < v 0)`.
   - `E_lower_equal_roof_covBy`: for `q ⋖ p`, `0 < m`, `E m u v` with `u m = v m = p` and
     `v (m - 1) < q`, `E m (Function.update u m q) (Function.update v m q)` holds unconditionally.
   - `E_lower_top_pair_covBy`: for `q ⋖ p`, `w ⋖ v m`, `0 < m`, `E m u v` with `u m = p < v m`,
     `u (m - 1) < q`, `v (m - 1) < w`, `E m (Function.update u m q) (Function.update v m w)` holds.
   - `E_lower_top_source_covBy_of_fixed_interior`: for `q ⋖ p`, `0 < m`, `E m u v` with
     `u m = p < v m`, `u (m - 1) < q`, and `∀ i < m, u i = v i`, lowering the top source from
     `p` to `q` preserves `E m` at **both limit and successor roofs** (via two-step self-composition
     `g ∘ f` of `E m u v`-responses).
   - `E_top_source_covBy_iff_of_fixed_interior` & `E1_top_source_covBy_iff`: exact equivalence
     `E m u v ↔ E m (Function.update u m q) v` (in particular, `E 1 (a, p) (a, b) ↔ E 1 (a, q) (a, b)`
     for all `a < q ⋖ p < b` at every roof `b`).

2. **Finite-step (`IterSucc`) invariance and equal-roof lowering (`Section 2`):**
   - `E_lower_equal_roof_iterSucc`: iterates `E_lower_equal_roof_covBy` across any `IterSucc k q p`.
   - `E_top_source_iterSucc_iff_of_fixed_interior`, `E1_top_source_iterSucc_iff`, and
     `E1_top_source_add_nat_iff_ordinal`: exact equivalence across any finite successor shift
     `IterSucc k q p` (on `Ordinal.{0}`: `E 1 (a, q + k) (a, b) ↔ E 1 (a, q) (a, b)` for all
     `a < q`, `k : ℕ`, `q + k < b`).

3. **Unconditional all-roof `reset_keep` discharge & sharpened `IsResidualQFreeHardRow` (`Section 3`):**
   - `reset_keep_top_source_of_fixed_interior` & `reset_keep_equal_roof_of_fixed_interior`:
     discharge every interior-fixed top-source row (at both limit and successor roofs) and every
     interior-fixed equal-roof row from `QFreeResetKeepLe` unconditionally in ZFC.
   - `IsResidualQFreeHardRow`, `ResidualQFreeResetKeepLe`, `strictQFreeResetKeepLe_of_residual`,
     `succInsertAnyLe_of_residualQFree_reset_keep`, `not_residualQFree_reset_keep_of_succ_leastFailParam`.
   - `residualQFreeHardRow_width_one_has_moving_zero`: **every interior-fixed width-1 row is
     completely eliminated** from `IsResidualQFreeHardRow` at all roofs in ZFC (any remaining
     width-1 hard row must have `u 0 < v 0`, i.e., a proper moving bottom coordinate).
   - `residualQFreeHardRow_fixed_interior_has_interior_p`: any remaining interior-fixed hard row
     must have width `m ≥ 2` and an interior fixed `p`-pin `0 < k < m` with `u k = v k = p < v m`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`) (`Section 4`).**

## Honest scope

This module does **not** prove `S_E = C_E`, does **not** prove `FixedParam S_E q → FixedParam S_E p`,
and does **not** discharge interior moving-pin rows (`∃ i < m, u i < v i`) or width `≥ 2`
interior `p`-fixed rows (`0 < k < m, u k = v k = p < v m`).
-/

namespace LogicUnity.CrossRepo.JointPinsCovByTopSourceInvariance

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction
open LogicUnity.CrossRepo.JointPinsQFreeResetReduction
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open Ordinal
open scoped Ordinal

private abbrev O := Ordinal.{0}

set_option linter.unusedSectionVars false

universe u

/-! ### Section 1: General ZFC `covBy` Row-Lowering Laws at Arbitrary Roofs -/

section CovByRowLowering

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **No strict moving bottom coordinate from a successor:**
for `q ⋖ p` and any width `m`, no `E m u v` row can have `u 0 = p < v 0`. -/
theorem not_E_zero_covBy_lt {q p : Ω} (hqp : q ⋖ p)
    {m : ℕ} {u v : ℕ → Ω} (hE : E m u v) :
    ¬ (u 0 = p ∧ p < v 0) := by
  rintro ⟨hu0, hlt⟩
  have hR : Reach p (v 0) :=
    (hE.restrict (m := 0) (φ := fun _ => 0)
      (fun _ _ hij hj => by omega) rfl (Nat.zero_le m)).congr
      (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact hu0)
      (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; rfl)
  exact not_reach_of_covBy_lt hqp hlt hR

/-- **General ZFC equal-roof `covBy` lowering:**
for `q ⋖ p`, `m ≥ 1`, `E m u v` with `u m = v m = p` and `v (m - 1) < q`,
lowering both top coordinates from `p` to `q` preserves `E m` unconditionally in ZFC. -/
theorem E_lower_equal_roof_covBy {q p : Ω} (hqp : q ⋖ p)
    {m : ℕ} (hm0 : 0 < m) {u v : ℕ → Ω} (hE : E m u v)
    (hum : u m = p) (hvm : v m = p) (hvprev : v (m - 1) < q) :
    E m (Function.update u m q) (Function.update v m q) := by
  classical
  have hu_ne : ∀ i < m, Function.update u m q i = u i := fun i hi =>
    Function.update_of_ne hi.ne _ _
  have hv_ne : ∀ i < m, Function.update v m q i = v i := fun i hi =>
    Function.update_of_ne hi.ne _ _
  have huprev : u (m - 1) < q := (hE.shape.le (m - 1) (by omega)).trans_lt hvprev
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F hlow => ?_⟩
  · intro i j hij hjm
    rw [hu_ne i (by omega)]
    rcases hjm.eq_or_lt with hjm_eq | hjlt
    · rw [hjm_eq, Function.update_self]
      rcases (show i ≤ m - 1 by omega).eq_or_lt with rfl | hilt
      · exact huprev
      · exact (hE.shape.left i (m - 1) hilt (by omega)).trans huprev
    · rw [hu_ne j hjlt]
      exact hE.shape.left i j hij hjm
  · intro i j hij hjm
    rw [hv_ne i (by omega)]
    rcases hjm.eq_or_lt with hjm_eq | hjlt
    · rw [hjm_eq, Function.update_self]
      rcases (show i ≤ m - 1 by omega).eq_or_lt with rfl | hilt
      · exact hvprev
      · exact (hE.shape.right i (m - 1) hilt (by omega)).trans hvprev
    · rw [hv_ne j hjlt]
      exact hE.shape.right i j hij hjm
  · intro i him
    rcases him.eq_or_lt with rfl | hilt
    · simp
    · rw [hu_ne i hilt, hv_ne i hilt]; exact hE.shape.le i him
  · rw [Function.update_self] at hlow
    let G : Finset Ω := insert q F
    have hFG : F ⊆ G := Finset.subset_insert q F
    have hqG : q ∈ G := Finset.mem_insert_self q F
    have hlowG : ∀ z ∈ G, z < v m := by
      intro z hz
      rw [hvm]
      rcases Finset.mem_insert.mp hz with rfl | hzF
      · exact hqp.lt
      · exact (hlow z hzF).trans hqp.lt
    obtain ⟨f, rf⟩ := hE.respond G hlowG
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun a ha b hb hab => rf.mono a (hFG ha) b (hFG hb) hab
    · intro z hz hzu0
      rw [hu_ne 0 hm0] at hzu0
      exact rf.fix z (hFG hz) hzu0
    · intro i hi hvi
      rcases hi.eq_or_lt with rfl | hilt
      · rw [Function.update_self] at hvi
        exact absurd (hlow _ hvi) (lt_irrefl _)
      · rw [hv_ne i hilt] at hvi
        rw [hu_ne i hilt, hv_ne i hilt]
        exact rf.pin i hi (hFG hvi)
    · intro z hz
      rw [Function.update_self]
      have hfq_le : f q ≤ q := hqp.le_of_lt (hum ▸ rf.bound q hqG)
      exact (rf.mono z (hFG hz) q hqG (hlow z hz)).trans_le hfq_le
    · exact fun k a b hrow hab =>
        rf.keep k a b hrow fun i hi => ⟨hFG (hab i hi).1, hFG (hab i hi).2⟩

/-- **General ZFC top-pair `covBy` lowering:**
for `q ⋖ p`, `w ⋖ v m`, `m ≥ 1`, `E m u v` with `u m = p < v m`, `u (m - 1) < q`, `v (m - 1) < w`,
lowering `(u m, v m)` simultaneously from `(p, v m)` to `(q, w)` preserves `E m` unconditionally. -/
theorem E_lower_top_pair_covBy {q p w : Ω} (hqp : q ⋖ p)
    {m : ℕ} (hm0 : 0 < m) {u v : ℕ → Ω} (hE : E m u v)
    (hum : u m = p) (hpv : p < v m) (hwv : w ⋖ v m)
    (huprev : u (m - 1) < q) (hvprev : v (m - 1) < w) :
    E m (Function.update u m q) (Function.update v m w) := by
  classical
  have hu_ne : ∀ i < m, Function.update u m q i = u i := fun i hi =>
    Function.update_of_ne hi.ne _ _
  have hv_ne : ∀ i < m, Function.update v m w i = v i := fun i hi =>
    Function.update_of_ne hi.ne _ _
  have hqw : q < w := hqp.lt.trans_le (hwv.le_of_lt hpv)
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F hlow => ?_⟩
  · intro i j hij hjm
    rw [hu_ne i (by omega)]
    rcases hjm.eq_or_lt with hjm_eq | hjlt
    · rw [hjm_eq, Function.update_self]
      rcases (show i ≤ m - 1 by omega).eq_or_lt with rfl | hilt
      · exact huprev
      · exact (hE.shape.left i (m - 1) hilt (by omega)).trans huprev
    · rw [hu_ne j hjlt]
      exact hE.shape.left i j hij hjm
  · intro i j hij hjm
    rw [hv_ne i (by omega)]
    rcases hjm.eq_or_lt with hjm_eq | hjlt
    · rw [hjm_eq, Function.update_self]
      rcases (show i ≤ m - 1 by omega).eq_or_lt with rfl | hilt
      · exact hvprev
      · exact (hE.shape.right i (m - 1) hilt (by omega)).trans hvprev
    · rw [hv_ne j hjlt]
      exact hE.shape.right i j hij hjm
  · intro i him
    rcases him.eq_or_lt with rfl | hilt
    · simp [hqw.le]
    · rw [hu_ne i hilt, hv_ne i hilt]; exact hE.shape.le i him
  · rw [Function.update_self] at hlow
    let G : Finset Ω := insert w F
    have hFG : F ⊆ G := Finset.subset_insert w F
    have hwG : w ∈ G := Finset.mem_insert_self w F
    have hlowG : ∀ z ∈ G, z < v m := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzF
      · exact hwv.lt
      · exact (hlow z hzF).trans hwv.lt
    obtain ⟨f, rf⟩ := hE.respond G hlowG
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun a ha b hb hab => rf.mono a (hFG ha) b (hFG hb) hab
    · intro z hz hzu0
      rw [hu_ne 0 hm0] at hzu0
      exact rf.fix z (hFG hz) hzu0
    · intro i hi hvi
      rcases hi.eq_or_lt with rfl | hilt
      · rw [Function.update_self] at hvi
        exact absurd (hlow _ hvi) (lt_irrefl _)
      · rw [hv_ne i hilt] at hvi
        rw [hu_ne i hilt, hv_ne i hilt]
        exact rf.pin i hi (hFG hvi)
    · intro z hz
      rw [Function.update_self]
      have hfw_le : f w ≤ q := hqp.le_of_lt (hum ▸ rf.bound w hwG)
      exact (rf.mono z (hFG hz) w hwG (hlow z hz)).trans_le hfw_le
    · exact fun k a b hrow hab =>
        rf.keep k a b hrow fun i hi => ⟨hFG (hab i hi).1, hFG (hab i hi).2⟩

/-- **General ZFC all-roof top-source `covBy` lowering for interior-fixed rows:**
for `q ⋖ p`, `m ≥ 1`, `E m u v` with `u m = p < v m`, `u (m - 1) < q`, and `∀ i < m, u i = v i`,
lowering the top source from `p` to `q` preserves `E m` at **both limit and successor roofs**
(by composing two responses of `E m u v`: `f` sends `F` into `≤ q < p < v m`, then `g` sends
`f '' F ∪ {p}` into `< p` with `g p ≤ q`, so `g (f z) < g p ≤ q`). -/
theorem E_lower_top_source_covBy_of_fixed_interior {q p : Ω} (hqp : q ⋖ p)
    {m : ℕ} (hm0 : 0 < m) {u v : ℕ → Ω} (hE : E m u v)
    (hum : u m = p) (hpv : p < v m) (hprev : u (m - 1) < q)
    (hfix : ∀ i < m, u i = v i) :
    E m (Function.update u m q) v := by
  classical
  have hu_ne : ∀ i < m, Function.update u m q i = u i := fun i hi =>
    Function.update_of_ne hi.ne _ _
  refine unfold_E.mpr ⟨⟨?_, hE.shape.right, ?_⟩, fun F hlow => ?_⟩
  · intro i j hij hjm
    rw [hu_ne i (by omega)]
    rcases hjm.eq_or_lt with hjm_eq | hjlt
    · rw [hjm_eq, Function.update_self]
      rcases (show i ≤ m - 1 by omega).eq_or_lt with rfl | hilt
      · exact hprev
      · exact (hE.shape.left i (m - 1) hilt (by omega)).trans hprev
    · rw [hu_ne j hjlt]
      exact hE.shape.left i j hij hjm
  · intro i him
    rcases him.eq_or_lt with rfl | hilt
    · rw [Function.update_self]; exact (hqp.lt.trans hpv).le
    · rw [hu_ne i hilt]; exact hE.shape.le i him
  · obtain ⟨f, rf⟩ := hE.respond F hlow
    let G : Finset Ω := insert p (F.image f)
    have hpG : p ∈ G := Finset.mem_insert_self p _
    have himgG : ∀ z ∈ F, f z ∈ G := fun z hz =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hz)
    have hlowG : ∀ y ∈ G, y < v m := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyimg
      · exact hpv
      · rcases Finset.mem_image.mp hyimg with ⟨z, hzF, rfl⟩
        exact (hum ▸ rf.bound z hzF).trans hpv
    obtain ⟨g, rg⟩ := hE.respond G hlowG
    refine ⟨g ∘ f, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      exact rg.mono (f a) (himgG a ha) (f b) (himgG b hb) (rf.mono a ha b hb hab)
    · intro z hz hzu0
      rw [hu_ne 0 hm0] at hzu0
      have hfz : f z = z := rf.fix z hz hzu0
      change g (f z) = z
      rw [hfz]
      exact rg.fix z (hfz ▸ himgG z hz) hzu0
    · intro i hi hvi
      rcases hi.eq_or_lt with rfl | hilt
      · exact absurd (hlow _ hvi) (lt_irrefl _)
      · rw [hu_ne i hilt]
        have hfvi : f (v i) = u i := rf.pin i hi hvi
        have hmem_vi : v i ∈ G := (hfix i hilt).symm ▸ hfvi ▸ himgG (v i) hvi
        change g (f (v i)) = u i
        exact (congrArg g (hfvi.trans (hfix i hilt))).trans (rg.pin i hi hmem_vi)
    · intro z hz
      rw [Function.update_self]
      change g (f z) < q
      have hfz_lt_p : f z < p := hum ▸ rf.bound z hz
      have hgp_le_q : g p ≤ q := hqp.le_of_lt (hum ▸ rg.bound p hpG)
      exact (rg.mono (f z) (himgG z hz) p hpG hfz_lt_p).trans_le hgp_le_q
    · intro k a b hrow hab
      have hf_row : E k (f ∘ a) (f ∘ b) := rf.keep k a b hrow hab
      have hgf_row : E k (g ∘ (f ∘ a)) (g ∘ (f ∘ b)) :=
        rg.keep k (f ∘ a) (f ∘ b) hf_row fun i hi =>
          ⟨himgG (a i) (hab i hi).1, himgG (b i) (hab i hi).2⟩
      exact hgf_row

/-- **Exact `covBy` top-source equivalence for interior-fixed rows at arbitrary roofs.** -/
theorem E_top_source_covBy_iff_of_fixed_interior {q p : Ω} (hqp : q ⋖ p)
    {m : ℕ} (hm0 : 0 < m) {u v : ℕ → Ω}
    (hum : u m = p) (hpv : p < v m) (hprev : u (m - 1) < q)
    (hfix : ∀ i < m, u i = v i) :
    E m u v ↔ E m (Function.update u m q) v := by
  constructor
  · intro hE
    exact E_lower_top_source_covBy_of_fixed_interior hqp hm0 hE hum hpv hprev hfix
  · intro hlow
    have hweak := E.weaken hlow
      (e := p) (c := v m)
      (by rw [Function.update_self]; exact hqp.le)
      hpv.le le_rfl
      (fun i hi => hlow.shape.right i m hi le_rfl)
      (Or.inl hm0)
    refine hweak.congr (fun i hi => ?_) (fun i hi => ?_)
    · rcases hi.eq_or_lt with rfl | hilt
      · simp [hum]
      · simp [Function.update_of_ne hilt.ne]
    · rcases hi.eq_or_lt with rfl | hilt
      · simp
      · simp [Function.update_of_ne hilt.ne]

/-- **Exact width-1 `covBy` top-source equivalence at arbitrary roofs:**
for any `a < q ⋖ p < b`, `E 1 (a, p) (a, b) ↔ E 1 (a, q) (a, b)` unconditionally in ZFC. -/
theorem E1_top_source_covBy_iff {a q p b : Ω} (haq : a < q) (hqp : q ⋖ p) (hpb : p < b) :
    E 1 (cons a (fun _ => p)) (cons a (fun _ => b)) ↔
    E 1 (cons a (fun _ => q)) (cons a (fun _ => b)) := by
  have hiff := E_top_source_covBy_iff_of_fixed_interior (m := 1) hqp (by omega)
    (u := cons a (fun _ => p)) (v := cons a (fun _ => b))
    rfl hpb haq (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; rfl)
  refine hiff.trans ⟨fun h => h.congr (fun i hi => ?_) (fun _ _ => rfl),
    fun h => h.congr (fun i hi => ?_) (fun _ _ => rfl)⟩
  · rcases hi.eq_or_lt with rfl | hilt
    · simp [cons]
    · obtain rfl : i = 0 := by omega
      simp [cons]
  · rcases hi.eq_or_lt with rfl | hilt
    · simp [cons]
    · obtain rfl : i = 0 := by omega
      simp [cons]

end CovByRowLowering

/-! ### Section 2: Finite-Step (`IterSucc`) Top-Source Invariance and Equal-Roof Lowering -/

section IterSuccInvariance

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **General ZFC finite-step equal-roof lowering:**
for any `IterSucc k q p`, `m ≥ 1`, `E m u v` with `u m = v m = p` and `v (m - 1) < q`,
lowering both top coordinates from `p` to `q` preserves `E m`. -/
theorem E_lower_equal_roof_iterSucc :
    ∀ {k : ℕ} {q p : Ω}, IterSucc k q p →
      ∀ {m : ℕ} (_hm0 : 0 < m) {u v : ℕ → Ω}, E m u v →
        u m = p → v m = p → v (m - 1) < q →
        E m (Function.update u m q) (Function.update v m q)
  | 0, q, p, h0, m, _hm0, u, v, hE, hum, hvm, _ => by
    obtain rfl : q = p := h0
    refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
    · rcases hi.eq_or_lt with rfl | hlt
      · simp [hum]
      · simp [Function.update_of_ne hlt.ne]
    · rcases hi.eq_or_lt with rfl | hlt
      · simp [hvm]
      · simp [Function.update_of_ne hlt.ne]
  | k + 1, q, p, ⟨r, hqr, hrp⟩, m, hm0, u, v, hE, hum, hvm, hvprev => by
    have hvprev_r : v (m - 1) < r := hvprev.trans_le (iterSucc_le hqr)
    have hstep : E m (Function.update u m r) (Function.update v m r) :=
      E_lower_equal_roof_covBy hrp hm0 hE hum hvm hvprev_r
    have hvprev_upd : Function.update v m r (m - 1) < q := by
      rw [Function.update_of_ne (by omega)]; exact hvprev
    have hrec := E_lower_equal_roof_iterSucc hqr hm0 hstep
      (Function.update_self m r u) (Function.update_self m r v) hvprev_upd
    refine hrec.congr (fun i hi => ?_) (fun i hi => ?_)
    · rcases hi.eq_or_lt with rfl | hlt
      · simp
      · simp [Function.update_of_ne hlt.ne]
    · rcases hi.eq_or_lt with rfl | hlt
      · simp
      · simp [Function.update_of_ne hlt.ne]

/-- **General ZFC finite-step top-source lowering for interior-fixed rows at arbitrary roofs.** -/
theorem E_lower_top_source_iterSucc_of_fixed_interior :
    ∀ {k : ℕ} {q p : Ω}, IterSucc k q p →
      ∀ {m : ℕ} (_hm0 : 0 < m) {u v : ℕ → Ω}, E m u v →
        u m = p → p < v m → u (m - 1) < q → (∀ i < m, u i = v i) →
        E m (Function.update u m q) v
  | 0, q, p, h0, m, _hm0, u, v, hE, hum, _, _, _ => by
    obtain rfl : q = p := h0
    refine hE.congr (fun i hi => ?_) (fun _ _ => rfl)
    rcases hi.eq_or_lt with rfl | hlt
    · simp [hum]
    · simp [Function.update_of_ne hlt.ne]
  | k + 1, q, p, ⟨r, hqr, hrp⟩, m, hm0, u, v, hE, hum, hpv, hprev, hfix => by
    have hprev_r : u (m - 1) < r := hprev.trans_le (iterSucc_le hqr)
    have hstep : E m (Function.update u m r) v :=
      E_lower_top_source_covBy_of_fixed_interior hrp hm0 hE hum hpv hprev_r hfix
    have hprev_upd : Function.update u m r (m - 1) < q := by
      rw [Function.update_of_ne (by omega)]; exact hprev
    have hfix_upd : ∀ i < m, Function.update u m r i = v i := by
      intro i hi; rw [Function.update_of_ne hi.ne]; exact hfix i hi
    have hrec := E_lower_top_source_iterSucc_of_fixed_interior hqr hm0 hstep
      (Function.update_self m r u) (hrp.lt.trans hpv) hprev_upd hfix_upd
    refine hrec.congr (fun i hi => ?_) (fun _ _ => rfl)
    rcases hi.eq_or_lt with rfl | hlt
    · simp
    · simp [Function.update_of_ne hlt.ne]

/-- **Exact finite-step (`IterSucc`) top-source equivalence for interior-fixed rows at all roofs.** -/
theorem E_top_source_iterSucc_iff_of_fixed_interior {k : ℕ} {q p : Ω} (hqp : IterSucc k q p)
    {m : ℕ} (hm0 : 0 < m) {u v : ℕ → Ω}
    (hum : u m = p) (hpv : p < v m) (hprev : u (m - 1) < q)
    (hfix : ∀ i < m, u i = v i) :
    E m u v ↔ E m (Function.update u m q) v := by
  constructor
  · intro hE
    exact E_lower_top_source_iterSucc_of_fixed_interior hqp hm0 hE hum hpv hprev hfix
  · intro hlow
    have hweak := E.weaken hlow
      (e := p) (c := v m)
      (by rw [Function.update_self]; exact iterSucc_le hqp)
      hpv.le le_rfl
      (fun i hi => hlow.shape.right i m hi le_rfl)
      (Or.inl hm0)
    refine hweak.congr (fun i hi => ?_) (fun i hi => ?_)
    · rcases hi.eq_or_lt with rfl | hilt
      · simp [hum]
      · simp [Function.update_of_ne hilt.ne]
    · rcases hi.eq_or_lt with rfl | hilt
      · simp
      · simp [Function.update_of_ne hilt.ne]

/-- **Exact width-1 finite-step top-source equivalence at all roofs:**
for any `a < q`, `IterSucc k q p`, `p < b`,
`E 1 (a, p) (a, b) ↔ E 1 (a, q) (a, b)` unconditionally in ZFC. -/
theorem E1_top_source_iterSucc_iff {k : ℕ} {a q p b : Ω}
    (haq : a < q) (hqp : IterSucc k q p) (hpb : p < b) :
    E 1 (cons a (fun _ => p)) (cons a (fun _ => b)) ↔
    E 1 (cons a (fun _ => q)) (cons a (fun _ => b)) := by
  have hiff := E_top_source_iterSucc_iff_of_fixed_interior (m := 1) hqp (by omega)
    (u := cons a (fun _ => p)) (v := cons a (fun _ => b))
    rfl hpb haq (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; rfl)
  refine hiff.trans ⟨fun h => h.congr (fun i hi => ?_) (fun _ _ => rfl),
    fun h => h.congr (fun i hi => ?_) (fun _ _ => rfl)⟩
  · rcases hi.eq_or_lt with rfl | hilt
    · simp [cons]
    · obtain rfl : i = 0 := by omega
      simp [cons]
  · rcases hi.eq_or_lt with rfl | hilt
    · simp [cons]
    · obtain rfl : i = 0 := by omega
      simp [cons]

/-- **Ordinal specialization of width-1 finite-step top-source invariance:**
for any ordinals `a < q`, `k : ℕ`, and `q + k < b`,
`E 1 (a, q + k) (a, b) ↔ E 1 (a, q) (a, b)` unconditionally in ZFC. -/
theorem E1_top_source_add_nat_iff_ordinal {a q b : O} (k : ℕ)
    (haq : a < q) (hkb : q + (k : O) < b) :
    E 1 (cons a (fun _ => q + (k : O))) (cons a (fun _ => b)) ↔
    E 1 (cons a (fun _ => q)) (cons a (fun _ => b)) :=
  E1_top_source_iterSucc_iff haq (iterSucc_ordinal_iff.mpr rfl) hkb

end IterSuccInvariance

/-! ### Section 3: Unconditional All-Roof `reset_keep` Discharge & `IsResidualQFreeHardRow` -/

section ResidualHardRowReduction

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Unconditional ZFC all-roof discharge of interior-fixed top-source rows in `QFreeResetKeepLe`:**
for `q ⋖ p`, `m ≥ 1`, `u m = p < v m`, `u (m - 1) < q`, and `∀ i < m, u i = v i`,
the point-reset `h'` preserves `E m u v` at **both limit and successor roofs** `v m`. -/
theorem reset_keep_top_source_of_fixed_interior {q p : Ω} (hqp : q ⋖ p)
    {n : ℕ} {x y : ℕ → Ω} {j : ℕ} (hjn : j ≤ n)
    (hxj : x j = q) (hyj : y j = q)
    {F : Finset Ω} {h : Ω → Ω}
    (hqF : q ∈ F) (hpF : p ∈ F)
    (rh : Response (n + 1) x y E E F h) (hmove : p < h p)
    {m : ℕ} (hm0 : 0 < m) {u v : ℕ → Ω} (hRow : E m u v)
    (huvF : ∀ i ≤ m, u i ∈ F ∧ v i ∈ F)
    (hum : u m = p) (hpv : p < v m) (hprev : u (m - 1) < q)
    (hfix : ∀ i < m, u i = v i) :
    E m ((fun z => if z = p then p else h z) ∘ u)
        ((fun z => if z = p then p else h z) ∘ v) := by
  have hhq : h q = q := by
    have := rh.pin j (by omega) (by rwa [hyj])
    rwa [hyj, hxj] at this
  have hlow : E m (Function.update u m q) v :=
    E_lower_top_source_covBy_of_fixed_interior hqp hm0 hRow hum hpv hprev hfix
  have hlowF : ∀ i ≤ m, Function.update u m q i ∈ F ∧ v i ∈ F := by
    intro i hi
    refine ⟨?_, (huvF i hi).2⟩
    rcases hi.eq_or_lt with rfl | hilt
    · simpa using hqF
    · rw [Function.update_of_ne hilt.ne]; exact (huvF i hi).1
  have himg : E m (h ∘ Function.update u m q) (h ∘ v) :=
    rh.keep m _ _ hlow hlowF
  have hp_lt_hvm : p < h (v m) :=
    hmove.trans (rh.mono p hpF (v m) (huvF m le_rfl).2 hpv)
  have hweak : E m (Function.update (h ∘ Function.update u m q) m p)
      (Function.update (h ∘ v) m (h (v m))) :=
    E.weaken himg
      (by simp [Function.comp_apply, hhq, hqp.le])
      (by simp [hp_lt_hvm.le])
      (by simp [Function.comp_apply])
      (fun i hi => by
        simpa [Function.comp_apply] using
          rh.mono (v i) (huvF i hi.le).2 (v m) (huvF m le_rfl).2 (hRow.shape.right i m hi le_rfl))
      (Or.inl hm0)
  refine hweak.congr (fun i hi => ?_) (fun i hi => ?_)
  · rcases hi.eq_or_lt with rfl | hilt
    · simp [Function.update_self, Function.comp_apply, hum]
    · have hu_lt : u i < p := hum ▸ hRow.shape.left i m hilt le_rfl
      simp [Function.update_of_ne hilt.ne, Function.comp_apply, ne_of_lt hu_lt]
  · rcases hi.eq_or_lt with rfl | hilt
    · simp [Function.update_self, Function.comp_apply, ne_of_gt hpv]
    · have hv_lt : v i < p := by
        rw [← hfix i hilt]; exact hum ▸ hRow.shape.left i m hilt le_rfl
      simp [Function.update_of_ne hilt.ne, Function.comp_apply, ne_of_lt hv_lt]

/-- **Unconditional ZFC discharge of interior-fixed equal-roof rows in `QFreeResetKeepLe`:**
whenever `u m = v m = p` and `∀ i < m, u i = v i`, the point-reset `h'` maps `u` and `v`
to the same strictly increasing sequence, so `E m (h' ∘ u) (h' ∘ v)` holds by `E.refl`. -/
theorem reset_keep_equal_roof_of_fixed_interior {q p : Ω} (hqp : q ⋖ p)
    {n : ℕ} {x y : ℕ → Ω} {j : ℕ} (hjn : j ≤ n)
    (hxj : x j = q) (hyj : y j = q)
    {F : Finset Ω} {h : Ω → Ω}
    (hqF : q ∈ F)
    (rh : Response (n + 1) x y E E F h)
    {m : ℕ} {u v : ℕ → Ω} (hRow : E m u v)
    (huvF : ∀ i ≤ m, u i ∈ F ∧ v i ∈ F)
    (hum : u m = p) (hvm : v m = p)
    (hfix : ∀ i < m, u i = v i) :
    E m ((fun z => if z = p then p else h z) ∘ u)
        ((fun z => if z = p then p else h z) ∘ v) := by
  have hhq : h q = q := by
    have := rh.pin j (by omega) (by rwa [hyj])
    rwa [hyj, hxj] at this
  have huv : ∀ i ≤ m, u i = v i := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hlt
    · exact hum.trans hvm.symm
    · exact hfix i hlt
  have hinc : ∀ a b, a < b → b ≤ m →
      ((fun z => if z = p then p else h z) ∘ u) a <
      ((fun z => if z = p then p else h z) ∘ u) b := by
    intro a b hab hb
    have huab : u a < u b := hRow.shape.left a b hab hb
    have ha_lt_p : u a < p := hum ▸ hRow.shape.left a m (hab.trans_le hb) le_rfl
    have hane : u a ≠ p := ne_of_lt ha_lt_p
    dsimp only [Function.comp_apply]
    rw [if_neg hane]
    rcases hb.eq_or_lt with rfl | hblt
    · rw [hum, if_pos rfl]
      have haq : u a ≤ q := hqp.le_of_lt ha_lt_p
      rcases haq.lt_or_eq with hlt | heq
      · exact ((rh.mono (u a) (huvF a (by omega)).1 q hqF hlt).trans_eq hhq).trans hqp.lt
      · rw [heq, hhq]; exact hqp.lt
    · have hb_lt_p : u b < p := hum ▸ hRow.shape.left b m hblt le_rfl
      rw [if_neg (ne_of_lt hb_lt_p)]
      exact rh.mono (u a) (huvF a (by omega)).1 (u b) (huvF b hb).1 huab
  exact (E.refl hinc).congr (fun _ _ => rfl) (fun i hi => by
    simp only [Function.comp_apply, huv i hi])

/-- **Further sharpened residual class `IsResidualQFreeHardRow`:**
refines `IsStrictQFreeHardRow` by additionally excluding:
1. all interior-fixed top-source rows (`u m = p < v m`, `u (m - 1) < q`, `∀ i < m, u i = v i`)
   at both limit and successor roofs (`reset_keep_top_source_of_fixed_interior`);
2. all interior-fixed equal-roof rows (`u m = v m = p`, `∀ i < m, u i = v i`)
   (`reset_keep_equal_roof_of_fixed_interior`);
3. all `u 0 = p < v 0` rows (vacuous in ZFC by `not_E_zero_covBy_lt`). -/
def IsResidualQFreeHardRow (q p : Ω) (m : ℕ) (u v : ℕ → Ω) : Prop :=
  IsStrictQFreeHardRow q p m u v ∧
  ¬ (u m = p ∧ p < v m ∧ u (m - 1) < q ∧ ∀ i < m, u i = v i) ∧
  ¬ (u m = p ∧ v m = p ∧ ∀ i < m, u i = v i) ∧
  ¬ (u 0 = p ∧ p < v 0)

/-- Point-reset preservation restricted to `IsResidualQFreeHardRow`. -/
def ResidualQFreeResetKeepLe (q p c : Ω) : Prop :=
  ∀ (n : ℕ) (x y : ℕ → Ω) (j : ℕ), j ≤ n → E (n + 1) x y → y (n + 1) ≤ c →
    x j = q → y j = q → p < x (j + 1) →
    ∀ (F : Finset Ω) (h : Ω → Ω),
      q ∈ F → p ∈ F → (∀ z ∈ F, z < y (n + 1)) →
      Response (n + 1) x y E E F h → p < h p →
      ∀ (m : ℕ) (u v : ℕ → Ω),
        IsResidualQFreeHardRow q p m u v →
        (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) →
        E m ((fun z => if z = p then p else h z) ∘ u)
            ((fun z => if z = p then p else h z) ∘ v)

/-- `ResidualQFreeResetKeepLe` implies `StrictQFreeResetKeepLe` unconditionally in ZFC. -/
theorem strictQFreeResetKeepLe_of_residual {q p c : Ω} (hqp : q ⋖ p)
    (hres : ResidualQFreeResetKeepLe q p c) : StrictQFreeResetKeepLe q p c := by
  intro n x y j hjn hE hyc hxj hyj hpx F h hqF hpF hlowF rh hmove m u v hstrict huvF
  have hRow : E m u v := hstrict.1.1
  have hm0 : 0 < m := hstrict.2.1
  by_cases htop : u m = p ∧ p < v m ∧ u (m - 1) < q ∧ ∀ i < m, u i = v i
  · exact reset_keep_top_source_of_fixed_interior hqp hjn hxj hyj hqF hpF rh hmove hm0
      hRow huvF htop.1 htop.2.1 htop.2.2.1 htop.2.2.2
  · by_cases heq : u m = p ∧ v m = p ∧ ∀ i < m, u i = v i
    · exact reset_keep_equal_roof_of_fixed_interior hqp hjn hxj hyj hqF rh
        hRow huvF heq.1 heq.2.1 heq.2.2
    · exact hres n x y j hjn hE hyc hxj hyj hpx F h hqF hpF hlowF rh hmove m u v
        ⟨hstrict, htop, heq, not_E_zero_covBy_lt hqp hRow⟩ huvF

/-- Sharpened well-founded roof-induction reduction: `ResidualQFreeResetKeepLe` suffices for
`SuccInsertAnyLe`. -/
theorem succInsertAnyLe_of_residualQFree_reset_keep {q p c : Ω} (hqp : q ⋖ p)
    (hres : ResidualQFreeResetKeepLe q p c) : SuccInsertAnyLe q p c :=
  succInsertAnyLe_of_strictQFree_reset_keep hqp (strictQFreeResetKeepLe_of_residual hqp hres)

/-- Sharpened obstruction for a successor `leastFailParam`:
if `S_E < C_E` and `q ⋖ leastFailParam`, then `ResidualQFreeResetKeepLe q p* C_E` must fail. -/
theorem not_residualQFree_reset_keep_of_succ_leastFailParam
    (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    {q : Ω} (hqp : q ⋖ leastFailParam hreg hgap) :
    ¬ ResidualQFreeResetKeepLe q (leastFailParam hreg hgap) (coreLimit hreg) :=
  fun hres =>
    not_strictQFree_reset_keep_of_succ_leastFailParam hreg hgap hqp
      (strictQFreeResetKeepLe_of_residual hqp hres)

/-- **Complete elimination of interior-fixed width-1 rows at all roofs in ZFC:**
every width-1 row in `IsResidualQFreeHardRow q p 1 u v` must have a proper moving bottom
coordinate `u 0 < v 0`. -/
theorem residualQFreeHardRow_width_one_has_moving_zero {q p : Ω} (hqp : q ⋖ p)
    {u v : ℕ → Ω} (h : IsResidualQFreeHardRow q p 1 u v) :
    u 0 < v 0 := by
  have hRow : E 1 u v := h.1.1.1
  have hle : u 0 ≤ v 0 := hRow.shape.le 0 (Nat.zero_le 1)
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hfix : ∀ i < 1, u i = v i := fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; exact heq
    have hqfree := h.1.1.2.1
    rcases h.1.1.2.2 with ⟨hpv, hdisj⟩ | ⟨_, hum, hvm, _⟩
    · rcases hdisj with ⟨k, hk0, hk1, _⟩ | ⟨k, hk1, huk, hvk⟩ | ⟨k, hk1, huk, hvk⟩
      · omega
      · obtain rfl : k = 0 := by omega
        exact ne_of_lt huk (heq.trans hvk)
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact h.2.2.2 ⟨huk, hvk⟩
        · obtain rfl : k = 1 := by omega
          have hu0_lt_p : u 0 < p := huk ▸ hRow.shape.left 0 1 (by omega) le_rfl
          have hu0_ne_q : u 0 ≠ q := fun hu0q =>
            hqfree ⟨0, Nat.zero_le 1, hu0q, heq.symm.trans hu0q⟩
          have hu0_lt_q : u 0 < q := lt_of_le_of_ne (hqp.le_of_lt hu0_lt_p) hu0_ne_q
          exact h.2.1 ⟨huk, hvk, hu0_lt_q, hfix⟩
    · exact h.2.2.1 ⟨hum, hvm, hfix⟩

/-- **Complete classification of interior-fixed rows in `IsResidualQFreeHardRow`:**
any residual hard row with `∀ i < m, u i = v i` must have width `m ≥ 2` and an interior
fixed `p`-pin `0 < k < m` with `u k = p`, `v k = p`, and `p < v m`. -/
theorem residualQFreeHardRow_fixed_interior_has_interior_p {q p : Ω} (hqp : q ⋖ p)
    {m : ℕ} {u v : ℕ → Ω} (h : IsResidualQFreeHardRow q p m u v)
    (hfix : ∀ i < m, u i = v i) :
    2 ≤ m ∧ ∃ k, 0 < k ∧ k < m ∧ u k = p ∧ v k = p ∧ p < v m := by
  have hRow : E m u v := h.1.1.1
  have hm0 : 0 < m := h.1.2.1
  have hqfree := h.1.1.2.1
  rcases h.1.1.2.2 with ⟨hpv, hdisj⟩ | ⟨_, hum, hvm, _⟩
  · rcases hdisj with ⟨k, hk0, hkm, huk, hvk⟩ | ⟨k, hkm, huk, hvk⟩ | ⟨k, hkm, huk, hvk⟩
    · exact ⟨by omega, k, hk0, hkm, huk, hvk, hpv⟩
    · exfalso; exact ne_of_lt huk ((hfix k hkm).trans hvk)
    · exfalso
      rcases hkm.eq_or_lt with hkm_eq | hklt
      · subst hkm_eq
        have huprev_lt_p : u (k - 1) < p :=
          huk ▸ hRow.shape.left (k - 1) k (by omega) le_rfl
        have huprev_ne_q : u (k - 1) ≠ q := fun huq =>
          hqfree ⟨k - 1, by omega, huq, (hfix (k - 1) (by omega)).symm.trans huq⟩
        have huprev_lt_q : u (k - 1) < q :=
          lt_of_le_of_ne (hqp.le_of_lt huprev_lt_p) huprev_ne_q
        exact h.2.1 ⟨huk, hvk, huprev_lt_q, hfix⟩
      · exact ne_of_lt (huk ▸ hvk) (hfix k hklt)
  · exfalso; exact h.2.2.1 ⟨hum, hvm, hfix⟩

end ResidualHardRowReduction

/-! ### Section 4: `R1Calculator` `< ε₀` Verification (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd oZero 1 oZero
private def oTwo : ONote := ONote.oadd oZero 2 oZero
private def oThree : ONote := ONote.oadd oZero 3 oZero
private def oW2 : ONote := ONote.oadd oTwo 1 oZero
private def oW2p1 : ONote := ONote.oadd oTwo 1 oOne
private def oW2p2 : ONote := ONote.oadd oTwo 1 oTwo
private def oW3 : ONote := ONote.oadd oThree 1 oZero
private def oW3p1 : ONote := ONote.oadd oThree 1 oOne
private def oW3p2 : ONote := ONote.oadd oThree 1 oTwo
private def oW3p3 : ONote := ONote.oadd oThree 1 oThree

/-- Concrete `< ε₀` `R1Calculator` checks illustrating `E1_top_source_add_nat_iff_ordinal`
and `not_E_zero_covBy_lt`:
- At `ω²`: `endpoint (ω²) = ω² + 2`, `intervalCheck (ω²) (ω² + 2) = true`, while
  `endpoint (ω² + 1) = ω² + 1` and `intervalCheck (ω² + 1) (ω² + 2) = false` (yet
  `E 1 (0, ω² + 1) (0, ω² + 2) ↔ E 1 (0, ω²) (0, ω² + 2)` both hold).
- At `ω³`: `endpoint (ω³) = ω³ + 3`, `intervalCheck (ω³) (ω³ + 3) = true`, while
  `intervalCheck (ω³ + 1) (ω³ + 3) = false` and `intervalCheck (ω³ + 2) (ω³ + 3) = false`
  (illustrating `k = 2` in `E1_top_source_add_nat_iff_ordinal`). -/
theorem r1calc_covBy_top_source_checks :
    endpoint oW2 = oW2p2 ∧
    endpoint oW2p1 = oW2p1 ∧
    intervalCheck ⟨oW2, by decide⟩ ⟨oW2p2, by decide⟩ = true ∧
    intervalCheck ⟨oW2p1, by decide⟩ ⟨oW2p2, by decide⟩ = false ∧
    endpoint oW3 = oW3p3 ∧
    endpoint oW3p1 = oW3p1 ∧
    endpoint oW3p2 = oW3p2 ∧
    intervalCheck ⟨oW3, by decide⟩ ⟨oW3p3, by decide⟩ = true ∧
    intervalCheck ⟨oW3p1, by decide⟩ ⟨oW3p3, by decide⟩ = false ∧
    intervalCheck ⟨oW3p2, by decide⟩ ⟨oW3p3, by decide⟩ = false := by
  decide

end R1CalculatorChecks

/-! ### Section 5: Axiom Audit -/

#print axioms not_E_zero_covBy_lt
#print axioms E_lower_equal_roof_covBy
#print axioms E_lower_top_pair_covBy
#print axioms E_lower_top_source_covBy_of_fixed_interior
#print axioms E_top_source_covBy_iff_of_fixed_interior
#print axioms E1_top_source_covBy_iff
#print axioms E_lower_equal_roof_iterSucc
#print axioms E_lower_top_source_iterSucc_of_fixed_interior
#print axioms E_top_source_iterSucc_iff_of_fixed_interior
#print axioms E1_top_source_iterSucc_iff
#print axioms E1_top_source_add_nat_iff_ordinal
#print axioms reset_keep_top_source_of_fixed_interior
#print axioms reset_keep_equal_roof_of_fixed_interior
#print axioms strictQFreeResetKeepLe_of_residual
#print axioms succInsertAnyLe_of_residualQFree_reset_keep
#print axioms not_residualQFree_reset_keep_of_succ_leastFailParam
#print axioms residualQFreeHardRow_width_one_has_moving_zero
#print axioms residualQFreeHardRow_fixed_interior_has_interior_p
#print axioms r1calc_covBy_top_source_checks

end LogicUnity.CrossRepo.JointPinsCovByTopSourceInvariance
