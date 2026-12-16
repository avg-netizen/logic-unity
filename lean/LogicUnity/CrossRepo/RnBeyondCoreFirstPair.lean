import LogicUnity.CrossRepo.RnBeyondCore
import LogicUnity.CrossRepo.RnCodedMinima

/-!
# RnBeyondCoreFirstPair: Least Proper `<₂`-Target of `coreBound * ω` and Pure-`R₃` Transfer (II-7)

Establishes unconditionally from `presents (· ≤ 2) false rows` the least proper `<₂`-target
for the specified source `coreBound * ω`, namely

  `coreBound * ω <₂ coreBound * (ω + 1)`

and transfers this structure to every pure-`R₃` presentation `presents (· ≤ 3) false R`
(Lineages II-7, advancing past `coreBound` in A-R1088 and `coreBound * ω` in `RnBeyondCore`):

1. **Global `≤₁`-reach of `coreBound * ω` (`υ₁ · ω <₁ ∞`) and no incoming `<₂`-edges at
   `coreBound * n`:**
   * `coreBound_mul_nat_noIn`: for all `n ≥ 1` and `u < coreBound * n`,
     `¬ rows 2 u (coreBound * n)`.
   * `coreBound_mul_omega_rowOne_all`: for all `y ≥ coreBound * ω`,
     `rows 1 (coreBound * ω) y`.

2. **No short `<₂`-target above `coreBound * ω` (`noShort_coreBound`):**
   * `CoverAbove` is an `RnDepthTwo.Ex` predicate for every pattern code `c : ℕ`.
   * Lifting `CoverAbove` through any hypothetical `rows 2 (coreBound * ω) d` with
     `coreBound * ω < d < coreBound * (ω + 1)` via `RnDepthTwo.Ex.lift` and pulling back
     by `RnNu.shift` contradicts `RnCodedMinima.codeValue_valueIs`.
   * Hence `∀ b, coreBound * ω < b → b < coreBound * (ω + 1) → ¬ rows 2 (coreBound * ω) b`.

3. **Exact `<₂`-pair `coreBound * ω <₂ coreBound * (ω + 1)`:**
   * `coreBound_mul_omega_rowTwo_succ`: `rows 2 (coreBound * ω) (coreBound * (ω + 1))`
     via `R2_of_finiteExtensionReflection` and signed finite-copy folding/unfolding across
     the block `[coreBound * ω, coreBound * (ω + 1))`.
   * `isLeast_rowTwo_target_coreBound_mul_omega`: `coreBound * (ω + 1)` is the least
     proper `<₂`-target of `coreBound * ω`.
   * `unique_rowTwo_pred_coreBound_mul_omega_succ`: `coreBound * ω` is the unique
     proper `<₂`-predecessor of `coreBound * (ω + 1)`.

4. **Pure-`R₃` transfer past `coreBound * (ω + 1)` (II-7):**
   * `coreBound_mul_omega_succ_lt_of_cofinal_rowTwo`: every `y > 0` with cofinal
     `<₂`-predecessors in canonical pure `R₂` satisfies `coreBound * (ω + 1) < y`.
   * `coreBound_mul_omega_succ_lt_third_source`: in every `presents (· ≤ 3) false R`,
     every proper `<₃`-source `a` satisfies `coreBound * (ω + 1) < a`.
   * `agreement_through_coreBound_mul_omega_succ`: rows 0, 1, 2 of every pure-`R₃`
     presentation agree with canonical pure `R₂` at every target `≤ Order.succ (coreBound * (ω + 1))`.
   * `coreBound_mul_omega_rowTwo_succ_in_R3`: `R 2 (coreBound * ω) (coreBound * (ω + 1))`
     holds in every pure-`R₃` presentation `R`.
-/

namespace LogicUnity.CrossRepo.RnBeyondCoreFirstPair

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open Alexander313.Wilken.PureRelations (R1_iff_finiteReflection PreservesPattern
  R2_of_finiteExtensionReflection)
open LogicUnity.CrossRepo.R3FirstReduct
open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents third_source_ge_of_pureR2)
open LogicUnity.CrossRepo.R3CoreAgreement (coreBound_min1 coreBound_lt_of_cofinal_rowTwo)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 rows1_congr mem_canonicalRange_iff
  canonicalRange_two_eq)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows_refl rows2_rows1
  hardWall_zero shift_row)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between)
open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedMaxima unmarkedMaxima_cofinal_coreBound
  add_lt_coreBound_of_hardWall)
open LogicUnity.CrossRepo.RnNu (Match Clean preserve shift two_between clean_of base_atoms put)
open scoped Ordinal

variable {rows : Rows}

open LogicUnity.CrossRepo.RnBeyondCore

theorem lt_add_pos (a : Ord) {b : Ord} (hb : 0 < b) : a < a + b := by
  simpa using (add_lt_add_iff_left a).2 hb

theorem sub_lt_of_lt_add' {a b c : Ord} (hab : a ≤ b) (hbc : b < a + c) : b - a < c := by
  rwa [← add_lt_add_iff_left a, Ordinal.add_sub_cancel_of_le hab]

private theorem one_lt_coreBound : (1 : Ord) < coreBound := by
  have h1e : (1 : Ord) < ε_ (ω ^ ω) :=
    (by simp : (1 : Ord) < ω).trans (omega0_lt_epsilon (ω ^ ω))
  have hec : ε_ (ω ^ ω) < coreBound :=
    ((RnSigmaOmegaOmega.epsilon_omega_omega_le_sigma S2_presents).trans_lt
      (RnSigmaOmegaBound.iterationSup_lt_sOmegaValue S2_presents)).trans
      (RnKappaIndex.canonical_lt_coreBound
        ⟨RnSigmaOmegaBound.sOmegaValue,
          ⟨RnSigmaOmegaBound.sOmegaCode, RnSigmaOmegaBound.sOmegaCode_pattern, rfl⟩⟩)
  exact h1e.trans hec

private theorem hardWall_mem_add_one {H : Ord} (hHmem : H ∈ unmarkedMaxima) :
    H + 1 ∈ unmarkedMaxima := by
  rw [← canonicalRange_two_eq] at hHmem ⊢
  have hH_wall : HardWall S2 H := ((mem_canonicalRange_iff S2_presents).1 hHmem).2
  refine (mem_canonicalRange_iff S2_presents).2 ⟨?_, hardWall_add_one S2_presents hH_wall⟩
  rw [canonicalRange_two_eq] at hHmem
  exact add_lt_coreBound_of_hardWall hHmem one_lt_coreBound

private theorem one_mem_unmarkedMaxima : (1 : Ord) ∈ unmarkedMaxima := by
  have h0 : (0 : Ord) ∈ unmarkedMaxima := by
    rw [RnCanonicalOrderTypeLaws.unmarkedMaxima_eq_canonicalRange]
    exact RnCanonicalOrderTypeLaws.zero_mem_canonicalRange
  simpa using hardWall_mem_add_one h0

/-! ### 1. No incoming `<₂`-edges at `coreBound * n` and `coreBound * ω <₁ ∞` -/

private noncomputable def pt (k : ℕ) : Ord := coreBound * ((k + 1 : ℕ) : Ord)

private theorem pt_step (k : ℕ) : pt k + coreBound = pt (k + 1) := by
  unfold pt
  rw [Nat.cast_succ (k + 1), mul_add_one]

private theorem pt_step' (k : ℕ) : coreBound + pt k = pt (k + 1) := by
  rw [← pt_step]
  unfold pt
  conv_lhs => lhs; rw [← mul_one coreBound]
  rw [← mul_add, ← mul_add_one, ← Nat.cast_one (R := Ord), ← Nat.cast_add, ← Nat.cast_add,
    Nat.add_comm 1]

private theorem pt_lt_mul_omega (k : ℕ) : pt k < coreBound * ω :=
  (mul_lt_mul_iff_of_pos_left coreBound_pos).2 (natCast_lt_omega0 (k + 1))

private theorem pt_above {x : Ord} (hx : x < coreBound * ω) : ∃ k : ℕ, x < pt k := by
  obtain ⟨k, -, hxk⟩ := exists_nat_block_of_lt_mul_omega hx
  exact ⟨k, hxk⟩

private theorem choose_pt (F : Finset Ord) : ∃ k : ℕ, ∀ x ∈ F, x < coreBound * ω → x < pt k := by
  let G := F.filter (· < coreBound * ω)
  have hc : G.sup id < coreBound * ω :=
    (Finset.sup_lt_iff (mul_pos coreBound_pos omega0_pos : (⊥ : Ord) < coreBound * ω)).2
      (fun _ h => (Finset.mem_filter.1 h).2)
  obtain ⟨k, hk⟩ := pt_above hc
  exact ⟨k, fun x hx h =>
    (Finset.le_sup (s := G) (f := id) (Finset.mem_filter.2 ⟨hx, h⟩)).trans_lt hk⟩

/-- No positive finite multiple `coreBound * n` (`n ≥ 1`) has a proper `<₂`-predecessor. -/
theorem coreBound_mul_nat_noIn (hR : presents (· ≤ 2) false rows) :
    ∀ (k : ℕ) {u : Ord}, u < pt k → ¬ rows 2 u (pt k)
  | 0, u, hu => by
    simp only [pt, zero_add, Nat.cast_one, mul_one] at hu ⊢
    exact fun h2 => coreBound_min1_of hR u hu (rows2_rows1 hR h2)
  | k + 1, u, hu => by
    have hlt : coreBound < pt (k + 1) := by
      rw [← pt_step']
      exact lt_add_pos coreBound (mul_pos coreBound_pos (by positivity))
    rcases lt_trichotomy u coreBound with h | rfl | h
    · exact fun h2 => coreBound_min1_of hR u h
        (rows1_between hR h.le hlt.le (rows2_rows1 hR h2))
    · exact not_rowTwo_from_coreBound hR hlt
    · rw [← pt_step'] at hu ⊢
      have ha_pos : 0 < u - coreBound := by
        rw [← add_lt_add_iff_left coreBound, add_zero, Ordinal.add_sub_cancel_of_le h.le]; exact h
      have ha_lt : u - coreBound < pt k := sub_lt_of_lt_add' h.le hu
      intro h2
      have h2' : rows 2 (coreBound + (u - coreBound)) (coreBound + pt k) := by
        rwa [Ordinal.add_sub_cancel_of_le h.le]
      exact coreBound_mul_nat_noIn hR k ha_lt ((coreBound_shift hR ha_pos ha_lt.le).2.1 h2')

private theorem cross_pt (hR : presents (· ≤ 2) false rows) {k : ℕ} {u z : Ord}
    (hu : u < pt k) (hl : pt k ≤ z) (hr : rows 1 (pt k) z) :
    (rows 1 u z ↔ rows 1 u (pt k)) ∧ ¬ rows 2 u z :=
  ⟨⟨rows1_between hR hu.le hl, fun q => RnKappaIndex.rows1_trans hR q hr⟩,
    fun p => coreBound_mul_nat_noIn hR k hu (two_between hR hu.le hl hr p)⟩

/-- **`coreBound * ω <₁ ∞`:** in every pure-`R₂` presentation, `coreBound * ω` reaches every
ordinal `y ≥ coreBound * ω` in row one. -/
theorem coreBound_mul_omega_rowOne_all (hR : presents (· ≤ 2) false rows) {y : Ord}
    (hy : coreBound * ω ≤ y) : rows 1 (coreBound * ω) y := by
  rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection]
  refine ⟨hy, fun F _ => ?_⟩
  let Fhi := F.filter (fun x => coreBound * ω ≤ x)
  obtain ⟨k, hk⟩ := choose_pt F
  obtain ⟨g, hg_lt, hg_match⟩ := finset_copy_in_core hR Fhi
  have h1wall : HardWall rows 1 := by simpa using hardWall_add_one hR (hardWall_zero hR)
  have h1lt : ∀ x ∈ Fhi, 1 + g x < coreBound := fun x hx =>
    add_lt_coreBound_of_hardWall one_mem_unmarkedMaxima (hg_lt x hx)
  let f : Ord → Ord := fun x =>
    if x < coreBound * ω then x else pt k + (1 + g x)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxc : x < coreBound * ω
    · simp only [f, if_pos hxc]; exact hxc
    · simp only [f, if_neg hxc]
      have hxhi : x ∈ Fhi := Finset.mem_filter.2 ⟨hx, not_lt.1 hxc⟩
      exact ((add_lt_add_iff_left (pt k)).2 (h1lt x hxhi)).trans
        ((pt_step k).trans_lt (pt_lt_mul_omega (k + 1)))
  · intro x _ hxc
    simp only [f, if_pos hxc]
  · apply preserve hR
    intro a ha b hb hab
    by_cases hac : a < coreBound * ω <;> by_cases hbc : b < coreBound * ω
    · simp only [f, if_pos hac, if_pos hbc]
      exact ⟨hab, Iff.rfl, Iff.rfl⟩
    · simp only [f, if_pos hac, if_neg hbc]
      have hapt : a < pt k := hk a ha hac
      have hbge : pt k ≤ b := (pt_lt_mul_omega k).le.trans (not_lt.1 hbc)
      have hfbge : pt k ≤ pt k + (1 + g b) := le_self_add
      have hr1_b : rows 1 (pt k) b := coreBound_mul_nat_rowOne_all hR (Nat.succ_pos k) hbge
      have hr1_fb : rows 1 (pt k) (pt k + (1 + g b)) :=
        coreBound_mul_nat_rowOne_all hR (Nat.succ_pos k) hfbge
      have u := cross_pt hR hapt hbge hr1_b
      have v := cross_pt hR hapt hfbge hr1_fb
      exact ⟨hapt.trans_le hfbge, v.1.trans u.1.symm, iff_of_false v.2 u.2⟩
    · exact absurd (hab.trans hbc) hac
    · simp only [f, if_neg hac, if_neg hbc]
      have hahi : a ∈ Fhi := Finset.mem_filter.2 ⟨ha, not_lt.1 hac⟩
      have hbhi : b ∈ Fhi := Finset.mem_filter.2 ⟨hb, not_lt.1 hbc⟩
      have hm := hg_match a hahi b hbhi hab
      have hpos : (0 : Ord) < 1 + g a := zero_lt_one.trans_le le_self_add
      have hle : 1 + g a ≤ 1 + g b := (add_le_add_iff_left 1).2 hm.1.le
      have hsh := coreBound_shift_nat hR (k + 1) hpos hle
      refine ⟨(add_lt_add_iff_left (pt k)).2 ((add_lt_add_iff_left 1).2 hm.1), ?_, ?_⟩
      · exact hsh.1.trans ((shift_row hR h1wall (Or.inl rfl) hm.1.le).trans hm.2.1)
      · exact hsh.2.trans ((shift_row hR h1wall (Or.inr rfl) hm.1.le).trans hm.2.2)

/-! ### 2. No short `<₂`-target above `coreBound * ω` (`noShort_coreBound`) -/

private def conjList : List Matrix → Matrix
  | [] => .eqn 0 0
  | p :: ps => .conj p (conjList ps)

private theorem conjList_scope {n : ℕ} (hn : 0 < n) :
    ∀ L : List Matrix, (∀ p ∈ L, p.inScope n) → (conjList L).inScope n
  | [], _ => ⟨hn, hn⟩
  | p :: ps, h =>
    ⟨h p (List.mem_cons_self ..),
      conjList_scope hn ps (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

private theorem conjList_eval {v : ℕ → Ord} :
    ∀ L : List Matrix,
      (conjList L).eval rows (· ≤ 2) false v ↔ ∀ p ∈ L, p.eval rows (· ≤ 2) false v
  | [] => by simp [conjList, Matrix.eval]
  | p :: ps => by
    simp only [conjList, Matrix.eval, conjList_eval ps, List.forall_mem_cons]

/-- `CoverAbove rows c u y` asserts that pattern code `c` has a 2-cover in `(u, y]`. -/
private def CoverAbove (rows : Rows) (c : ℕ) (u y : Ord) : Prop :=
  ∃ f : Fin (size c) → Ord, (∀ i, u < f i ∧ f i ≤ y) ∧ covers rows 2 c f

private theorem coverAbove_ex (c : ℕ) : RnDepthTwo.Ex rows (CoverAbove rows c) := by
  let m := size c
  let L1 : List Matrix := (List.finRange m).map (fun i => .neg (.le i.val (m + 1)))
  let L2 : List Matrix :=
    (List.finRange m).flatMap fun i =>
      (List.finRange m).filterMap fun j =>
        if i < j then some (.neg (.le j.val i.val)) else none
  let L3 : List Matrix :=
    ([0, 1, 2] : List ℕ).flatMap fun k =>
      (List.finRange m).flatMap fun i =>
        (List.finRange m).filterMap fun j =>
          if rel c k i.val j.val then some (.row k i.val j.val) else none
  let L : List Matrix := L1 ++ L2 ++ L3
  refine ⟨m, conjList L, conjList_scope (by omega) L ?_, fun u y => ?_⟩
  · intro p hp
    simp only [L, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · rcases List.mem_map.1 hp with ⟨i, -, rfl⟩
      exact ⟨by omega, by omega⟩
    · rcases List.mem_flatMap.1 hp with ⟨i, -, hp⟩
      rcases List.mem_filterMap.1 hp with ⟨j, -, hj⟩
      split_ifs at hj with hij
      cases hj
      exact ⟨by omega, by omega⟩
    · rcases List.mem_flatMap.1 hp with ⟨k, -, hp⟩
      rcases List.mem_flatMap.1 hp with ⟨i, -, hp⟩
      rcases List.mem_filterMap.1 hp with ⟨j, -, hj⟩
      split_ifs at hj with hrel
      cases hj
      exact ⟨by omega, by omega⟩
  · constructor
    · rintro ⟨f, hfb, hfmono, hfrel⟩
      let v : ℕ → Ord := fun i =>
        if hi : i < m then f ⟨i, hi⟩ else if i = m then y else u
      refine ⟨v, fun i hi => by simp only [v, dif_pos hi]; exact (hfb ⟨i, hi⟩).2,
        by simp [v], by simp [v], ?_⟩
      rw [conjList_eval]
      intro p hp
      simp only [L, List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · rcases List.mem_map.1 hp with ⟨i, -, rfl⟩
        simp only [Matrix.eval, v, dif_pos i.isLt, show ¬(m + 1 < m) by omega,
          show m + 1 ≠ m by omega, ↓reduceDIte, ↓reduceIte, not_le]
        exact (hfb i).1
      · rcases List.mem_flatMap.1 hp with ⟨i, -, hp⟩
        rcases List.mem_filterMap.1 hp with ⟨j, -, hj⟩
        split_ifs at hj with hij
        cases hj
        simp only [Matrix.eval, v, dif_pos i.isLt, dif_pos j.isLt, not_le]
        exact hfmono hij
      · rcases List.mem_flatMap.1 hp with ⟨k, hk, hp⟩
        rcases List.mem_flatMap.1 hp with ⟨i, -, hp⟩
        rcases List.mem_filterMap.1 hp with ⟨j, -, hj⟩
        split_ifs at hj with hrel
        cases hj
        have hk2 : k ≤ 2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          omega
        simp only [Matrix.eval, v, dif_pos i.isLt, dif_pos j.isLt]
        exact ⟨hk2, hfrel k hk2 i j hrel⟩
    · rintro ⟨v, hvle, hvy, hvu, hev⟩
      rw [conjList_eval] at hev
      let f : Fin m → Ord := fun i => v i.val
      refine ⟨f, fun i => ⟨?_, hvle i.val i.isLt⟩, ?_, ?_⟩
      · have hmem : OriginalProblems.Patterns.Matrix.neg (.le i.val (m + 1)) ∈ L := by
          simp only [L, List.mem_append]
          left; left
          exact List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
        have h := hev _ hmem
        simp only [Matrix.eval, hvu, not_le] at h
        exact h
      · intro i j hij
        have hmem : OriginalProblems.Patterns.Matrix.neg (.le j.val i.val) ∈ L := by
          simp only [L, List.mem_append]
          left; right
          exact List.mem_flatMap.2 ⟨i, List.mem_finRange i,
            List.mem_filterMap.2 ⟨j, List.mem_finRange j, by simp [hij]⟩⟩
        have h := hev _ hmem
        simp only [Matrix.eval, not_le] at h
        exact h
      · intro k hk i j hrel
        have hkL : k ∈ ([0, 1, 2] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        have hmem : OriginalProblems.Patterns.Matrix.row k i.val j.val ∈ L := by
          simp only [L, List.mem_append]
          right
          exact List.mem_flatMap.2 ⟨k, hkL,
            List.mem_flatMap.2 ⟨i, List.mem_finRange i,
              List.mem_filterMap.2 ⟨j, List.mem_finRange j, by simp [hrel]⟩⟩⟩
        exact (hev _ hmem).2

/-- Every pattern code `c` with `pattern 2 c` is covered cofinally below `coreBound * ω`. -/
private theorem coverAbove_cofinal (hR : presents (· ≤ 2) false rows) {c : ℕ} (hc : pattern 2 c) :
    ∀ u < coreBound * ω, ∃ y < coreBound * ω, CoverAbove rows c u y := by
  have hval : valueIs rows 2 c (canonicalValue 2 c) := by
    rw [← RnCodedMinima.codeValue_eq_canonical hR hc]
    exact RnCodedMinima.codeValue_valueIs hR hc
  obtain ⟨f₀, hf₀cov, hf₀max⟩ := hval.1
  have hcan_lt : canonicalValue 2 c < coreBound :=
    RnKappaIndex.canonical_lt_coreBound ⟨canonicalValue 2 c, ⟨c, hc, rfl⟩⟩
  have h1can_lt : 1 + canonicalValue 2 c < coreBound :=
    add_lt_coreBound_of_hardWall one_mem_unmarkedMaxima hcan_lt
  have h1wall : HardWall rows 1 := by simpa using hardWall_add_one hR (hardWall_zero hR)
  intro u hu
  obtain ⟨k, hk⟩ := pt_above hu
  let g : Fin (size c) → Ord := fun i => pt k + (1 + f₀ i)
  refine ⟨pt k + (1 + canonicalValue 2 c),
    ((add_lt_add_iff_left (pt k)).2 h1can_lt).trans ((pt_step k).trans_lt (pt_lt_mul_omega (k + 1))),
    g, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact hk.trans_le le_self_add
  · exact (add_le_add_iff_left (pt k)).2 ((add_le_add_iff_left 1).2 (hf₀max.2 ⟨i, rfl⟩))
  · intro i j hij
    exact (add_lt_add_iff_left (pt k)).2 ((add_lt_add_iff_left 1).2 (hf₀cov.1 hij))
  · intro r hr i j hij
    have hr0 := hf₀cov.2 r hr i j hij
    have hle : f₀ i ≤ f₀ j := rows_le hR hr hr0
    have hpos : (0 : Ord) < 1 + f₀ i := zero_lt_one.trans_le le_self_add
    have h1le : 1 + f₀ i ≤ 1 + f₀ j := (add_le_add_iff_left 1).2 hle
    have hsh := coreBound_shift_nat hR (k + 1) hpos h1le
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · rw [hR.1]; exact (add_le_add_iff_left (pt k)).2 h1le
    · simpa [g, pt, shift_row hR h1wall (Or.inl rfl) hle] using hsh.1.2
        ((shift_row hR h1wall (Or.inl rfl) hle).2 hr0)
    · simpa [g, pt, shift_row hR h1wall (Or.inr rfl) hle] using hsh.2.2
        ((shift_row hR h1wall (Or.inr rfl) hle).2 hr0)

/-- **No short `<₂`-target above `coreBound * ω`:** any proper `<₂`-target of `coreBound * ω`
must be at least `coreBound * (ω + 1) = coreBound * ω + coreBound`. -/
theorem noShort_coreBound (hR : presents (· ≤ 2) false rows) {b : Ord}
    (hb : coreBound * ω < b) (ht : b < coreBound * (ω + 1)) :
    ¬ rows 2 (coreBound * ω) b := by
  intro p
  let C := coreBound * ω
  let T := coreBound * (ω + 1)
  have hT_eq : T = C + coreBound := mul_add_one coreBound ω
  let D : Set Ord := {d | C < d ∧ rows 2 C d}
  have ne : D.Nonempty := ⟨b, hb, p⟩
  let d := sInf D
  have hd : C < d ∧ rows 2 C d := csInf_mem ne
  have hnear : d < C + coreBound := by
    rw [← hT_eq]
    exact (csInf_le' (s := D) ⟨hb, p⟩).trans_lt ht
  have hclean : Clean rows C d :=
    clean_of hR (fun _ hu => not_rowTwo_coreBound_mul_omega hR hu) fun z hz hz' =>
      ⟨rows1_between hR hz.le hz'.le (rows2_rows1 hR hd.2),
        fun q => hz'.not_ge (csInf_le' (s := D) ⟨hz, q⟩)⟩
  have hoff_lt : d - C < coreBound := sub_lt_of_lt_add' hd.1.le hnear
  obtain ⟨H, hHmem, hleH⟩ := unmarkedMaxima_cofinal_coreBound hoff_lt
  have hH1_mem : H + 1 ∈ canonicalRange 2 := by
    rw [canonicalRange_two_eq]
    exact hardWall_mem_add_one hHmem
  rcases hH1_mem with ⟨c, hc, hce⟩
  obtain ⟨y, hyd, g, hgb, hgcov⟩ :=
    (coverAbove_ex (rows := rows) c).lift hR hd.2 (coverAbove_cofinal hR hc) C hd.1
  let h : Fin (size c) → Ord := fun i => g i - C
  have hpos : ∀ i, 0 < h i := fun i => by
    rw [← add_lt_add_iff_left C, add_zero, Ordinal.add_sub_cancel_of_le (hgb i).1.le]
    exact (hgb i).1
  have hlt : ∀ i, h i < canonicalValue 2 c := fun i => by
    have hgi_lt : g i < d := (hgb i).2.trans_lt hyd
    have hhi_lt : h i < d - C := by
      rw [← add_lt_add_iff_left C, Ordinal.add_sub_cancel_of_le (hgb i).1.le,
        Ordinal.add_sub_cancel_of_le hd.1.le]
      exact hgi_lt
    rw [hce]
    exact hhi_lt.trans (hleH.trans_lt (lt_add_one H))
  have hcov : covers rows 2 c h := by
    refine ⟨fun i j hij => ?_, fun r hr i j hij => ?_⟩
    · rw [← add_lt_add_iff_left C, Ordinal.add_sub_cancel_of_le (hgb i).1.le,
        Ordinal.add_sub_cancel_of_le (hgb j).1.le]
      exact hgcov.1 hij
    · have hr0 := hgcov.2 r hr i j hij
      have hgle : g i ≤ g j := rows_le hR hr hr0
      have hhle : h i ≤ h j := by
        rw [← add_le_add_iff_left C, Ordinal.add_sub_cancel_of_le (hgb i).1.le,
          Ordinal.add_sub_cancel_of_le (hgb j).1.le]
        exact hgle
      have hgj_le : C + h j ≤ d := by
        rw [Ordinal.add_sub_cancel_of_le (hgb j).1.le]
        exact (hgb j).2.trans hyd.le
      have hsh := shift hR hclean (hpos i) hhle hgj_le
      rw [Ordinal.add_sub_cancel_of_le (hgb i).1.le,
        Ordinal.add_sub_cancel_of_le (hgb j).1.le] at hsh
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr_cases with rfl | rfl | rfl
      · rw [hR.1]; exact hhle
      · exact hsh.1.1 hr0
      · exact hsh.2.1 hr0
  have hval : valueIs rows 2 c (canonicalValue 2 c) := by
    rw [← RnCodedMinima.codeValue_eq_canonical hR hc]
    exact RnCodedMinima.codeValue_valueIs hR hc
  let top : Fin (size c) := ⟨size c - 1, Nat.sub_lt hc.1 Nat.one_pos⟩
  have hmax : IsGreatest (Set.range h) (h top) := by
    refine ⟨⟨top, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hcov.1.monotone (by show i.val ≤ size c - 1; omega)
  exact (hlt top).not_ge (hval.2 ⟨h, hcov, hmax⟩)

/-! ### 3. Exact `<₂`-pair `coreBound * ω <₂ coreBound * (ω + 1)` -/

private theorem combine_pt (hR : presents (· ≤ 2) false rows) {F : Finset Ord} {a : Ord}
    {f : Ord → Ord} {k : ℕ}
    (low : ∀ x ∈ F, x < a → x < pt k)
    (hi : ∀ x ∈ F, a ≤ x → pt k ≤ x ∧ rows 1 (pt k) x ∧ pt k ≤ f x ∧ rows 1 (pt k) (f x))
    (tail : ∀ x ∈ F, ∀ y ∈ F, a ≤ x → x < y → Match rows x y (f x) (f y)) :
    PreservesPattern F (put a f) := by
  apply preserve hR
  intro x hx y hy hxy
  by_cases l : x < a
  · rw [put, if_pos l, put]
    split_ifs with z
    · exact ⟨hxy, Iff.rfl, Iff.rfl⟩
    obtain ⟨p, q, p', q'⟩ := hi y hy (not_lt.1 z)
    have b := low x hx l
    have u := cross_pt hR b p q
    have v := cross_pt hR b p' q'
    exact ⟨b.trans_le p', v.1.trans u.1.symm, iff_of_false v.2 u.2⟩
  · have b := not_lt.1 l
    rw [put, if_neg l, put, if_neg (b.trans hxy.le).not_gt]
    exact tail x hx y hy b hxy

private theorem cleanPt_coreBound (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    Clean rows (pt k) (coreBound * ω + 1) :=
  clean_of hR (fun _ l => coreBound_mul_nat_noIn hR k l) fun _ l _ =>
    ⟨coreBound_mul_nat_rowOne_all hR (Nat.succ_pos k) l.le,
      coreBound_mul_nat_not_rowTwo hR (Nat.succ_pos k) l⟩

theorem cleanC_coreBound (hR : presents (· ≤ 2) false rows) :
    Clean rows (coreBound * ω) (coreBound * (ω + 1)) :=
  clean_of hR (fun _ l => not_rowTwo_coreBound_mul_omega hR l) fun _ l e =>
    ⟨coreBound_mul_omega_rowOne_all hR l.le, noShort_coreBound hR l e⟩

private theorem fold_lt_coreBound (k : ℕ) {x : Ord}
    (hl : coreBound * ω ≤ x) (he : x < coreBound * (ω + 1)) :
    pt k + (x - coreBound * ω) < coreBound * ω := by
  have he' : x < coreBound * ω + coreBound := by rwa [← mul_add_one]
  exact ((add_lt_add_iff_left _).2 (sub_lt_of_lt_add' hl he')).trans
    ((pt_step k).trans_lt (pt_lt_mul_omega (k + 1)))

private theorem fold_bound_coreBound (k : ℕ) {x : Ord} (he : x < coreBound * (ω + 1)) :
    put (coreBound * ω) (fun z => pt k + (z - coreBound * ω)) x < coreBound * ω := by
  unfold put
  split_ifs with h
  · exact h
  exact fold_lt_coreBound k (not_lt.1 h) he

private theorem fold_coreBound (hR : presents (· ≤ 2) false rows)
    {F : Finset Ord} (hF : ∀ x ∈ F, x < coreBound * (ω + 1))
    {k : ℕ} (hk : ∀ x ∈ F, x < coreBound * ω → x < pt k) :
    PreservesPattern F (put (coreBound * ω) (fun x => pt k + (x - coreBound * ω))) := by
  apply combine_pt hR hk
  · intro x hx l
    have hptle : pt k ≤ x := (pt_lt_mul_omega k).le.trans l
    exact ⟨hptle, coreBound_mul_nat_rowOne_all hR (Nat.succ_pos k) hptle, le_self_add,
      coreBound_mul_nat_rowOne_all hR (Nat.succ_pos k) le_self_add⟩
  · intro x hx y hy l t
    have s := RnAnFamily.sub_lt_sub_of_le l t
    have e := hF y hy
    have a := base_atoms hR (cleanC_coreBound hR) s
      ((Ordinal.add_sub_cancel_of_le (l.trans t.le)).trans_lt e)
    rw [Ordinal.add_sub_cancel_of_le l, Ordinal.add_sub_cancel_of_le (l.trans t.le)] at a
    have b := base_atoms hR (cleanPt_coreBound hR k) s
      ((fold_lt_coreBound k (l.trans t.le) e).trans_le le_self_add)
    exact ⟨(add_lt_add_iff_left _).2 s, b.1.trans a.1.symm, b.2.trans a.2.symm⟩

private theorem unfold_copy_coreBound (hR : presents (· ≤ 2) false rows) (k : ℕ)
    {F : Finset Ord} (hF : ∀ x ∈ F, x < coreBound * (ω + 1))
    (hk : ∀ x ∈ F, x < coreBound * ω → x < pt k)
    (G : Finset Ord) (g : ∀ x ∈ G, x < coreBound * ω)
    (inc : ∀ x ∈ F, put (coreBound * ω) (fun u => pt k + (u - coreBound * ω)) x ∈ G) :
    ∃ f, (∀ x ∈ G, f x < coreBound * (ω + 1)) ∧
      (∀ x ∈ F, f (put (coreBound * ω) (fun u => pt k + (u - coreBound * ω)) x) = x) ∧
      PreservesPattern G f := by
  let D := insert 0 (G.image (fun x => x - pt k))
  have dz : (0 : Ord) ∈ D := Finset.mem_insert_self _ _
  have dm : ∀ x ∈ G, x - pt k ∈ D :=
    fun x hx => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
  have hD : ∀ x ∈ D, x < coreBound * ω := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | l
    · exact mul_pos coreBound_pos omega0_pos
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 l
    exact (Ordinal.sub_le.2 le_add_self).trans_lt (g z hz)
  have h1w : (1 : Ord) < ω := by simp
  have hcw : coreBound ≤ coreBound * ω := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left h1w.le (zero_le : (0 : Ord) ≤ coreBound)
  have r : rows 1 coreBound (coreBound * ω) := coreBound_rowOne_all hR hcw
  rw [(RnWilken313.agree hR).1, R1_iff_finiteReflection] at r
  obtain ⟨p, low, fix, q⟩ := r.2 D hD
  have p0 := fix _ dz coreBound_pos
  let f := fun x => coreBound * ω + p (x - pt k)
  have fl : ∀ x ∈ G, f x < coreBound * (ω + 1) := fun x hx => by
    rw [mul_add_one]
    exact (add_lt_add_iff_left _).2 (low _ (dm x hx))
  refine ⟨put (pt k) f, ?_, ?_, ?_⟩
  · intro x hx
    unfold put
    split_ifs
    · exact (g x hx).trans_le (mul_le_mul_of_nonneg_left le_self_add zero_le)
    exact fl _ hx
  · intro x hx
    by_cases h : x < coreBound * ω
    · simp only [put, if_pos h, if_pos (hk _ hx h)]
    have xl := not_lt.1 h
    have a := inc x hx
    simp only [put, if_neg h] at a ⊢
    have m := dm _ a
    rw [Ordinal.add_sub_cancel] at m
    rw [if_neg (not_lt.2 le_self_add)]
    unfold f
    have hsub_lt : x - coreBound * ω < coreBound :=
      sub_lt_of_lt_add' xl (by simpa [mul_add_one] using hF _ hx)
    rw [Ordinal.add_sub_cancel, fix _ m hsub_lt, Ordinal.add_sub_cancel_of_le xl]
  apply combine_pt hR (k := k) (fun _ _ h => h)
  · intro x hx l
    have hpt_fl : pt k ≤ f x := (pt_lt_mul_omega k).le.trans le_self_add
    exact ⟨l, coreBound_mul_nat_rowOne_all hR (Nat.succ_pos k) l,
      hpt_fl, coreBound_mul_nat_rowOne_all hR (Nat.succ_pos k) hpt_fl⟩
  intro x hx y hy l t
  have s := RnAnFamily.sub_lt_sub_of_le l t
  have m := dm _ hx
  have n := dm _ hy
  have sl := (q.2.1 _ m _ n).2 s
  have a := base_atoms hR (cleanPt_coreBound hR k) s
    (((Ordinal.add_sub_cancel_of_le (l.trans t.le)).trans_lt (g y hy)).trans_le le_self_add)
  rw [Ordinal.add_sub_cancel_of_le l, Ordinal.add_sub_cancel_of_le (l.trans t.le)] at a
  have b := base_atoms hR (cleanC_coreBound hR) sl (fl y hy)
  have z : p (x - pt k) = 0 ↔ x - pt k = 0 := by
    simpa only [p0] using q.1 _ m _ dz
  rw [z, (RnWilken313.agree hR).1, (RnWilken313.agree hR).2,
      q.2.2.1 _ m _ n, q.2.2.2 _ m _ n] at b
  rw [(RnWilken313.agree hR).1, (RnWilken313.agree hR).2] at a
  unfold Match
  rw [(RnWilken313.agree hR).1, (RnWilken313.agree hR).2]
  exact ⟨(add_lt_add_iff_left _).2 sl, b.1.trans a.1.symm, b.2.trans a.2.symm⟩

/-- **Exact `<₂`-pair at `coreBound * ω`:** in every pure-`R₂` presentation,
`coreBound * ω <₂ coreBound * (ω + 1)`. -/
theorem coreBound_mul_omega_rowTwo_succ (hR : presents (· ≤ 2) false rows) :
    rows 2 (coreBound * ω) (coreBound * (ω + 1)) := by
  rw [(RnWilken313.agree hR).2]
  apply R2_of_finiteExtensionReflection _ _ (mul_le_mul_of_nonneg_left le_self_add zero_le)
  intro F hF
  obtain ⟨k, hk⟩ := choose_pt F
  exact ⟨_, fun x hx => fold_bound_coreBound k (hF x hx), fun _ _ h => if_pos h,
    fold_coreBound hR hF hk, unfold_copy_coreBound hR k hF hk⟩

/-- **`coreBound * (ω + 1)` is the least proper `<₂`-target of `coreBound * ω`.** -/
theorem isLeast_rowTwo_target_coreBound_mul_omega (hR : presents (· ≤ 2) false rows) :
    IsLeast {y : Ord | coreBound * ω < y ∧ rows 2 (coreBound * ω) y} (coreBound * (ω + 1)) := by
  refine ⟨⟨?_, coreBound_mul_omega_rowTwo_succ hR⟩, ?_⟩
  · rw [mul_add_one]; exact lt_add_pos _ coreBound_pos
  · rintro y ⟨hy, h2⟩
    by_contra hlt
    exact noShort_coreBound hR hy (not_le.1 hlt) h2

/-- **`coreBound * ω` is the unique proper `<₂`-predecessor of `coreBound * (ω + 1)`.** -/
theorem unique_rowTwo_pred_coreBound_mul_omega_succ (hR : presents (· ≤ 2) false rows)
    {x : Ord} (hx : x < coreBound * (ω + 1)) :
    rows 2 x (coreBound * (ω + 1)) ↔ x = coreBound * ω := by
  constructor
  · intro h2
    rcases lt_trichotomy x (coreBound * ω) with hlt | rfl | hgt
    · exact absurd h2 (no_rowTwo_crossing_coreBound_mul_omega hR hlt
        (mul_le_mul_of_nonneg_left le_self_add zero_le))
    · rfl
    · let a := x - coreBound * ω
      have hxa : coreBound * ω + a = x := Ordinal.add_sub_cancel_of_le hgt.le
      have hapos : 0 < a := by
        rw [← add_lt_add_iff_left (coreBound * ω), add_zero, hxa]; exact hgt
      have hac : a < coreBound := sub_lt_of_lt_add' hgt.le (by rwa [← mul_add_one])
      have hsh := shift hR (cleanC_coreBound hR) hapos hac.le (mul_add_one coreBound ω).symm.le
      rw [hxa, ← mul_add_one] at hsh
      exact absurd (rows2_rows1 hR (hsh.2.1 h2)) (coreBound_min1_of hR a hac)
  · rintro rfl
    exact coreBound_mul_omega_rowTwo_succ hR

/-! ### 4. Pure-`R₃` transfer past `coreBound * (ω + 1)` (II-7) -/

/-- **Pure-`R₂` bound past `coreBound * (ω + 1)`:** every `y > 0` with cofinal
`<₂`-predecessors in canonical pure `R₂` satisfies `coreBound * (ω + 1) < y`. -/
theorem coreBound_mul_omega_succ_lt_of_cofinal_rowTwo {y : Ord} (hy0 : 0 < y)
    (hcof : ∀ q < y, ∃ x, q < x ∧ x < y ∧ S2 2 x y) :
    coreBound * (ω + 1) < y := by
  have hgt : coreBound * ω < y := coreBound_mul_omega_lt_of_cofinal_rowTwo hy0 hcof
  by_contra hle
  rcases (not_lt.1 hle).eq_or_lt with rfl | hlt
  · obtain ⟨x, hxgt, hxlt, hx2⟩ := hcof (coreBound * ω) hgt
    have heq := (unique_rowTwo_pred_coreBound_mul_omega_succ S2_presents hxlt).1 hx2
    exact hxgt.ne' heq
  · let b := y - coreBound * ω
    have hyb : coreBound * ω + b = y := Ordinal.add_sub_cancel_of_le hgt.le
    have hb0 : 0 < b := by
      rw [← add_lt_add_iff_left (coreBound * ω), add_zero, hyb]; exact hgt
    have hbc : b < coreBound := sub_lt_of_lt_add' hgt.le (by rwa [← mul_add_one])
    have hbcof : ∀ q < b, ∃ a, q < a ∧ a < b ∧ S2 2 a b := by
      intro q hqb
      have hqlt : coreBound * ω + q < y := by
        rw [← hyb]; exact (add_lt_add_iff_left _).2 hqb
      obtain ⟨x, hxgt, hxlt, hx2⟩ := hcof (coreBound * ω + q) hqlt
      let a := x - coreBound * ω
      have hxa : coreBound * ω + a = x :=
        Ordinal.add_sub_cancel_of_le (le_self_add.trans hxgt.le)
      have hqa : q < a := by
        rw [← add_lt_add_iff_left (coreBound * ω), hxa]; exact hxgt
      have hab : a < b := by
        rw [← add_lt_add_iff_left (coreBound * ω), hxa, hyb]; exact hxlt
      have hapos : 0 < a := lt_of_le_of_lt zero_le hqa
      have hsh := shift S2_presents (cleanC_coreBound S2_presents) hapos hab.le
        (hyb.le.trans hlt.le)
      rw [hxa, hyb] at hsh
      exact ⟨a, hqa, hab, hsh.2.1 hx2⟩
    exact (coreBound_lt_of_cofinal_rowTwo hb0 hbcof).not_gt hbc

/-- **Pure-`R₃` `<₃`-source bound past `coreBound * (ω + 1)` (II-7):**
in every pure-`R₃` presentation `R`, every proper `<₃`-source `a` satisfies
`coreBound * (ω + 1) < a`. -/
theorem coreBound_mul_omega_succ_lt_third_source {R : Rows} (hR : presents (· ≤ 3) false R)
    {a c : Ord} (hac : a < c) (h : R 3 a c) :
    coreBound * (ω + 1) < a := by
  have hge : Order.succ (coreBound * (ω + 1)) ≤ a := by
    apply third_source_ge_of_pureR2 hR _ hac h
    intro b hblim hb
    obtain ⟨y, hy0, hyb, hycof⟩ := hb 0 hblim.bot_lt
    exact Order.succ_le_of_lt
      ((coreBound_mul_omega_succ_lt_of_cofinal_rowTwo hy0 hycof).trans hyb)
  exact Order.succ_le_iff.1 hge

/-- No `<₃`-target lies at or below `Order.succ (coreBound * (ω + 1))`. -/
theorem rowTargets3_above_coreBound_mul_omega_succ {R : Rows} (hR : presents (· ≤ 3) false R) :
    RowTargetsAbove R 3 (Order.succ (coreBound * (ω + 1))) := fun _ _ hac h =>
  Order.succ_le_of_lt ((coreBound_mul_omega_succ_lt_third_source hR hac h).trans hac)

/-- **Pure-`R₃` / pure-`R₂` agreement through `Order.succ (coreBound * (ω + 1))` (II-7):**
in every pure-`R₃` presentation `R`, rows `0, 1, 2` agree with canonical pure `R₂` at every
target `b ≤ Order.succ (coreBound * (ω + 1))`. -/
theorem agreement_through_coreBound_mul_omega_succ {R : Rows} (hR : presents (· ≤ 3) false R) :
    ∀ b, b ≤ Order.succ (coreBound * (ω + 1)) → ∀ k, k ≤ 2 → ∀ a, (R k a b ↔ S2 k a b) :=
  lower_two_agreement_of_rowTargets hR (rowTargets3_above_coreBound_mul_omega_succ hR)

/-- **Exact beyond-core `<₂`-pair in pure `R₃` (II-7):**
in every pure-`R₃` presentation `R`, `R 2 (coreBound * ω) (coreBound * (ω + 1))` holds. -/
theorem coreBound_mul_omega_rowTwo_succ_in_R3 {R : Rows} (hR : presents (· ≤ 3) false R) :
    R 2 (coreBound * ω) (coreBound * (ω + 1)) :=
  (agreement_through_coreBound_mul_omega_succ hR _ (Order.le_succ _) 2 le_rfl (coreBound * ω)).2
    (coreBound_mul_omega_rowTwo_succ S2_presents)

end LogicUnity.CrossRepo.RnBeyondCoreFirstPair

#print axioms LogicUnity.CrossRepo.RnBeyondCoreFirstPair.coreBound_mul_nat_noIn
#print axioms LogicUnity.CrossRepo.RnBeyondCoreFirstPair.coreBound_mul_omega_rowOne_all
#print axioms LogicUnity.CrossRepo.RnBeyondCoreFirstPair.noShort_coreBound
#print axioms LogicUnity.CrossRepo.RnBeyondCoreFirstPair.coreBound_mul_omega_rowTwo_succ
#print axioms LogicUnity.CrossRepo.RnBeyondCoreFirstPair.isLeast_rowTwo_target_coreBound_mul_omega
#print axioms LogicUnity.CrossRepo.RnBeyondCoreFirstPair.unique_rowTwo_pred_coreBound_mul_omega_succ
#print axioms LogicUnity.CrossRepo.RnBeyondCoreFirstPair.coreBound_mul_omega_succ_lt_of_cofinal_rowTwo
#print axioms LogicUnity.CrossRepo.RnBeyondCoreFirstPair.coreBound_mul_omega_succ_lt_third_source
#print axioms LogicUnity.CrossRepo.RnBeyondCoreFirstPair.agreement_through_coreBound_mul_omega_succ
#print axioms LogicUnity.CrossRepo.RnBeyondCoreFirstPair.coreBound_mul_omega_rowTwo_succ_in_R3
