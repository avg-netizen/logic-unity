import LogicUnity.CrossRepo.ImageCoreStages
import R1Calculator.Correctness

/-! # `ImageCore` (`I`-Side) Exact `< ω²` & `ω²`-Boundary `SubtleOmega.Fact` Classification, Parity Divergence from `PureR1.R1`, and Unconditional ZFC `Covers (ω²) S_I`

Addresses Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `I`-side) in `ROADMAP.md`
unconditionally in ZFC (no normal measure, no large-cardinal hypotheses):

1. **Limit-head law for nontrivial `SubtleOmega.Fact`s (`fact_head_isSuccLimit_of_nontrivial`):**
   Every nontrivial `Fact zs l` (`l + 2 ≤ zs.length`) on `Ordinal.{0}` has `Order.IsSuccLimit zs[0]`
   (hence `ω ≤ zs[0]`).

2. **Exact classification of all nontrivial `SubtleOmega.Fact`s starting below `ω²`:**
   By simultaneous induction on `k : ℕ`:
   - `Fact [ω * (k + 1), ω * (k + 1) + 1, ω * (k + 1) + 2] 1` holds for every `k : ℕ`
     (`fact_omega_mul_succ_triple`).
   - No nontrivial `Fact zs l` crosses `ω * (k + 1)` (`noCrossing_omega_mul_succ`) or `ω²`
     (`noCrossing_omega_sq`).
   - Every nontrivial `Fact zs l` with `zs[0] < ω²` has `l = 1` and
     `zs = [ω * (k + 1), ω * (k + 1) + 1, ω * (k + 1) + 2]` for a unique `k : ℕ`
     (`nontrivial_fact_lt_omega_sq_eq`). In particular, no nontrivial `Fact` with step `l ≥ 2`
     starts below `ω²`.

3. **Exact `ω²`-boundary classification and 2-spaced parity divergence from Carlson's `PureR1.R1`:**
   - `Fact [ω², ω² + 1, ω² + 2] 1` holds (`fact_omega_sq_triple_1`).
   - `¬ Fact [ω², ω² + 2, ω² + 3] 1` (`not_fact_omega_sq_triple_2`), even though
     `R1Calculator.intervalCheck (ω²) (ω² + 2) = true` (`PureR1.R1 (ω²) (ω² + 2)` holds).
   - `Fact [ω², ω² + 3, ω² + 4] 1` holds (`fact_omega_sq_triple_3`), even though
     `R1Calculator.intervalCheck (ω²) (ω² + 3) = false` (`R1Calculator.endpoint (ω²) = ω² + 2`).
   - `Fact [ω², ω² + 1, ω² + 3, ω² + 4] 2` holds (`fact_omega_sq_step2`), showing that step `l = 2`
     nontrivial facts first appear at top `ω² + 4`.
   - `¬ Fact [ω², b, c] 1` for all `b ≥ ω² + 4` (`not_fact_omega_sq_ge_four`).

4. **General No-Crossing + Pinning `Covers` Transfer Theorem and unconditional ZFC `Covers (ω²) S_I`:**
   - `covers_stageOneI_of_noCrossing_cofinal_pinned`: if `α ≤ S_I` has `NoCrossing α` and cofinally
     many `γ < α` with `NoCrossing γ` and `LowerPinnedI γ α`, then `Covers α S_I`.
   - `omega_sq_add_four_lt_stageOneI`: `ω² + 4 < S_I` unconditionally in ZFC.
   - `covers_omega_sq_stageOneI` and `next_eq_stageOneI_of_lt_omega_sq`: `Covers (ω²) S_I` and
     `∀ p < ω², ImageCore.next p = S_I` unconditionally in ZFC.
   - `stageOneI_lt_leastCoreI_exists_omega_sq_le_threshold`: if `S_I < C_I`, then the least failing
     successor-threshold `q` satisfies `ω² ≤ q < S_I`, `Covers q S_I`, and `¬ Covers (q + 1) S_I`.

5. **`R1Calculator` kernel checks (`by decide`)** corroborating the `ω` and `ω²` pure-`R₁`
   endpoints and the parity divergence at `ω² + 2` vs `ω² + 3`.
-/

namespace LogicUnity.CrossRepo.ImageCoreOmegaSqCovers

open Ordinal Order
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ImageCore

set_option linter.unusedSectionVars false

private abbrev O := Ordinal.{0}

/-! ### 1. Basic `SubtleOmega.Fact` helpers and the limit-head law -/

section BasicFact

/-- Every strictly increasing list of length `l + 1` (`0 < l`) is vacuously a `SubtleOmega.Fact`. -/
theorem fact_of_len_eq_succ {zs : List O} {l : ℕ}
    (hinc : zs.Pairwise (· < ·)) (hl : 0 < l) (hlen : zs.length = l + 1) :
    SubtleOmega.Fact zs l := by
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  let c := zs.getLast hne
  have hc : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
  refine fact_of_basic hc ⟨⟨hinc, hl, by omega⟩, ?_, ?_⟩ ?_
  · intro F _
    refine ⟨id, fun _ _ _ _ h => h, fun _ _ _ => rfl, ?_, fun ys m h _ => by simpa using h⟩
    intro i a b _ hb _
    have hbi := (List.getElem?_eq_some_iff.mp hb).1
    simp [hlen] at hbi
  · intro hl3 hlen6
    omega
  · rintro ⟨hsuit, hl2⟩
    omega

/-- In any nontrivial `Fact zs l` (`l + 2 ≤ zs.length`), `zs[0]` is a limit ordinal
(`Order.IsSuccLimit zs[0]`), hence `ω ≤ zs[0]`. -/
theorem fact_head_isSuccLimit_of_nontrivial {zs : List O} {l : ℕ}
    (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length) :
    Order.IsSuccLimit (zs[0]'(by omega)) := by
  classical
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  let c := zs.getLast hne
  have hc : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
  have hrefl := (fact_unfold hc hf).1.2.1
  have h0_lt : 0 < zs.length := by omega
  have hl_lt : l < zs.length := by omega
  have hlast_idx : zs.length - 1 < zs.length := by omega
  have hc_eq : zs[zs.length - 1]'hlast_idx = c := (List.getLast_eq_getElem hne).symm
  have hz0_lt_zl : zs[0]'h0_lt < zs[l]'hl_lt :=
    List.pairwise_iff_getElem.mp hsh.1 0 l h0_lt hl_lt hsh.2.1
  have hzl_lt_c : zs[l]'hl_lt < c := by
    rw [← hc_eq]
    exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) hl_lt hlast_idx (by omega)
  have hz0_lt_c : zs[0]'h0_lt < c := hz0_lt_zl.trans hzl_lt_c
  have hdrop0 : zs.dropLast[0]? = some (zs[0]'h0_lt) := by
    rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem h0_lt]
  have hdropl : zs.dropLast[0 + l]? = some (zs[l]'hl_lt) := by
    rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem hl_lt]
  have hpos : 0 < zs[0]'h0_lt := by
    let F : Finset O := {zs[0]'h0_lt, zs[l]'hl_lt}
    have hlow : ∀ y ∈ F, y < c := by
      intro y hy
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hz0_lt_c
      · exact hzl_lt_c
    obtain ⟨h, hmono, _, hpin, _⟩ := hrefl F hlow
    have h1 : h (zs[l]'hl_lt) = zs[0]'h0_lt :=
      hpin 0 (zs[0]'h0_lt) (zs[l]'hl_lt) hdrop0 hdropl (by simp [F])
    have h2 : h (zs[0]'h0_lt) < zs[0]'h0_lt :=
      calc h (zs[0]'h0_lt) < h (zs[l]'hl_lt) := hmono _ (by simp [F]) _ (by simp [F]) hz0_lt_zl
        _ = zs[0]'h0_lt := h1
    exact lt_of_le_of_lt zero_le h2
  have hnotmin : ¬ IsMin (zs[0]'h0_lt) := by
    intro hmin
    exact (not_lt_of_ge (hmin zero_le)) hpos
  refine ⟨hnotmin, ?_⟩
  intro p hp
  have hp_lt_c : p < c := hp.lt.trans hz0_lt_c
  let F : Finset O := {p, zs[0]'h0_lt, zs[l]'hl_lt}
  have hlow : ∀ y ∈ F, y < c := by
    intro y hy
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hp_lt_c
    · exact hz0_lt_c
    · exact hzl_lt_c
  obtain ⟨h, hmono, hfix, hpin, _⟩ := hrefl F hlow
  have hp_lt_all : ∀ z ∈ zs.dropLast, p < z := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    rw [List.getElem_dropLast]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hp.lt
    · exact hp.lt.trans (List.pairwise_iff_getElem.mp hsh.1 0 j h0_lt (by simp at hj; omega) hjpos)
  have hfp : h p = p := hfix p (by simp [F]) hp_lt_all
  have hfl : h (zs[l]'hl_lt) = zs[0]'h0_lt :=
    hpin 0 (zs[0]'h0_lt) (zs[l]'hl_lt) hdrop0 hdropl (by simp [F])
  have hlt1 : p < h (zs[0]'h0_lt) :=
    calc p = h p := hfp.symm
      _ < h (zs[0]'h0_lt) := hmono p (by simp [F]) (zs[0]'h0_lt) (by simp [F]) hp.lt
  have hlt2 : h (zs[0]'h0_lt) < zs[0]'h0_lt :=
    calc h (zs[0]'h0_lt) < h (zs[l]'hl_lt) := hmono (zs[0]'h0_lt) (by simp [F]) (zs[l]'hl_lt) (by simp [F]) hz0_lt_zl
      _ = zs[0]'h0_lt := hfl
  exact hp.2 hlt1 hlt2

private theorem omega0_le_of_isSuccLimit {x : O} (hlim : Order.IsSuccLimit x) : (ω : O) ≤ x := by
  have hnat : ∀ n : ℕ, (n : O) < x := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero]
      by_contra h
      have hx0 : x = 0 := le_antisymm (not_lt.mp h) zero_le
      exact hlim.1 (fun y _ => hx0 ▸ zero_le)
    | succ n ih =>
      rw [Nat.cast_succ, ← Order.succ_eq_add_one]
      exact hlim.succ_lt ih
  rw [Ordinal.omega0_le]
  exact fun n => (hnat n).le

theorem fact_omega_le_of_nontrivial {zs : List O} {l : ℕ}
    (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length) :
    ∀ z ∈ zs, (ω : O) ≤ z := by
  have hsh := fact_shape hf
  have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
  have hw0 : (ω : O) ≤ zs[0]'(by omega) := omega0_le_of_isSuccLimit hlim
  intro z hz
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact hw0
  · exact hw0.trans (List.pairwise_iff_getElem.mp hsh.1 0 j (by omega) hj hjpos).le

end BasicFact

/-! ### 2. Ordinal arithmetic helpers below `ω²` -/

section BelowOmegaSqArith

private theorem omega_sq_eq : (ω : O) ^ (2 : O) = ω * ω := by
  rw [show (2 : O) = ((2 : ℕ) : O) by norm_num, Ordinal.opow_natCast, sq]

private theorem omega_mul_lt_omega_sq (k : ℕ) : (ω : O) * (k : O) < ω ^ (2 : O) := by
  rw [omega_sq_eq]
  exact (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (Ordinal.natCast_lt_omega0 k)

private theorem omega_mul_add_nat_lt_succ (k n : ℕ) :
    (ω : O) * (k : O) + (n : O) < ω * ((k + 1 : ℕ) : O) := by
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  exact (Ordinal.isNormal_add_right _).strictMono (Ordinal.natCast_lt_omega0 n)

private theorem lt_omega_mul_succ_decomp {k : ℕ} {x : O} (hx : x < (ω : O) * ((k + 1 : ℕ) : O)) :
    x < (ω : O) * (k : O) ∨ ∃ n : ℕ, x = (ω : O) * (k : O) + (n : O) := by
  by_cases h : x < (ω : O) * (k : O)
  · exact Or.inl h
  · right
    have hge : (ω : O) * (k : O) ≤ x := not_lt.mp h
    have hsub : x - (ω : O) * (k : O) < ω := by
      have h1 : (ω : O) * (k : O) + (x - (ω : O) * (k : O)) = x := Ordinal.add_sub_cancel_of_le hge
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hx
      rw [← h1] at hx
      exact (add_lt_add_iff_left _).mp hx
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hsub
    exact ⟨n, by rw [← hn, Ordinal.add_sub_cancel_of_le hge]⟩

private theorem no_isSuccLimit_between_omega_mul (k : ℕ) {x : O}
    (h1 : (ω : O) * (k : O) < x) (h2 : x < (ω : O) * ((k + 1 : ℕ) : O)) :
    ¬ Order.IsSuccLimit x := by
  intro hlim
  rcases lt_omega_mul_succ_decomp h2 with hlt | ⟨n, rfl⟩
  · exact lt_asymm h1 hlt
  · cases n with
    | zero =>
      simp only [Nat.cast_zero, add_zero] at h1
      exact lt_irrefl _ h1
    | succ m =>
      have hsucc : Order.succ ((ω : O) * (k : O) + (m : O)) = (ω : O) * (k : O) + ((m + 1 : ℕ) : O) := by
        rw [Order.succ_eq_add_one, Nat.cast_succ, add_assoc]
      exact hlim.2 _ (hsucc ▸ Order.covBy_succ _)

private theorem exists_omega_mul_succ_of_isSuccLimit_lt_omega_sq {x : O}
    (hx : x < (ω : O) ^ (2 : O)) (hlim : Order.IsSuccLimit x) :
    ∃ k : ℕ, x = (ω : O) * ((k + 1 : ℕ) : O) := by
  have hdiv_lt : x / ω < ω := by
    rw [← Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero]
    rwa [← omega_sq_eq]
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hdiv_lt
  have hmod_lt : x % ω < ω := Ordinal.mod_lt x Ordinal.omega0_ne_zero
  obtain ⟨r, hr⟩ := Ordinal.lt_omega0.mp hmod_lt
  have hdecomp : x = ω * (m : O) + (r : O) := by
    rw [← hm, ← hr, Ordinal.div_add_mod]
  cases r with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hdecomp
    cases m with
    | zero =>
      simp only [Nat.cast_zero, mul_zero] at hdecomp
      exact absurd hdecomp (ne_of_gt (Ordinal.omega0_pos.trans_le (omega0_le_of_isSuccLimit hlim)))
    | succ k =>
      exact ⟨k, hdecomp⟩
  | succ r' =>
    exfalso
    have hsucc : Order.succ (ω * (m : O) + (r' : O)) = x := by
      rw [hdecomp, Order.succ_eq_add_one, Nat.cast_succ, add_assoc]
    exact hlim.2 _ (hsucc ▸ Order.covBy_succ _)

end BelowOmegaSqArith

/-! ### 3. Exact classification of all nontrivial `SubtleOmega.Fact`s starting below `ω²` -/

section BelowOmegaSqFacts

/-- Key obstruction lemma: if `[ω * (j + 1), ω * (j + 1) + 1, ω * (j + 1) + 2]` is a `Fact`,
then NO nontrivial `Fact ys l` can have `ys[0] = ω * (j + 1)` and top `≥ ω * (j + 1) + 3`. -/
private theorem no_nontrivial_fact_at_omega_mul_succ_ge_three {j : ℕ}
    (htriple : SubtleOmega.Fact [(ω : O) * ((j + 1 : ℕ) : O),
      (ω : O) * ((j + 1 : ℕ) : O) + 1, (ω : O) * ((j + 1 : ℕ) : O) + 2] 1)
    {ys : List O} {l : ℕ} (hf : SubtleOmega.Fact ys l) (hlen : l + 2 ≤ ys.length)
    (hhead : ys[0]'(by omega) = (ω : O) * ((j + 1 : ℕ) : O))
    (hlast : (ω : O) * ((j + 1 : ℕ) : O) + 3 ≤ ys.getLast (by intro h; simp [h] at hlen)) :
    False := by
  classical
  have hsh := fact_shape hf
  have hne : ys ≠ [] := by intro h; simp [h] at hlen
  let a : O := (ω : O) * ((j + 1 : ℕ) : O)
  let c : O := ys.getLast hne
  have hc : ys.getLast? = some c := List.getLast?_eq_some_getLast hne
  have hrefl := (fact_unfold hc hf).1.2.1
  have h0_lt : 0 < ys.length := by omega
  have hl_lt : l < ys.length := by omega
  have hlast_idx : ys.length - 1 < ys.length := by omega
  have hc_eq : ys[ys.length - 1]'hlast_idx = c := (List.getLast_eq_getElem hne).symm
  have ha_lt_yl : a < ys[l]'hl_lt := by
    show (ω : O) * ((j + 1 : ℕ) : O) < ys[l]'hl_lt
    rw [← hhead]
    exact List.pairwise_iff_getElem.mp hsh.1 0 l h0_lt hl_lt hsh.2.1
  have hyl_lt_c : ys[l]'hl_lt < c := by
    rw [← hc_eq]
    exact List.pairwise_iff_getElem.mp hsh.1 l (ys.length - 1) hl_lt hlast_idx (by omega)
  have hbase_lt : (ω : O) * (j : O) < a := by
    simp [a]
  have ha1 : a < a + 1 := lt_add_one a
  have ha2 : a + 1 < a + 2 := (add_lt_add_iff_left a).mpr (by norm_num : (1 : O) < 2)
  have ha3 : a + 2 < a + 3 := (add_lt_add_iff_left a).mpr (by norm_num : (2 : O) < 3)
  have ha2_lt_c : a + 2 < c := ha3.trans_le hlast
  let F : Finset O := {(ω : O) * (j : O), a, a + 1, a + 2, ys[l]'hl_lt}
  have hlow : ∀ y ∈ F, y < c := by
    intro y hy
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact hbase_lt.trans (ha1.trans (ha2.trans ha2_lt_c))
    · exact ha1.trans (ha2.trans ha2_lt_c)
    · exact ha2.trans ha2_lt_c
    · exact ha2_lt_c
    · exact hyl_lt_c
  obtain ⟨h, hmono, hfix, hpin, hkeep⟩ := hrefl F hlow
  have hbase_lt_all : ∀ z ∈ ys.dropLast, (ω : O) * (j : O) < z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    rw [List.getElem_dropLast]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [hhead]; exact hbase_lt
    · exact hbase_lt.trans (by
        show (ω : O) * ((j + 1 : ℕ) : O) < ys[i]'(by simp at hi; omega)
        rw [← hhead]
        exact List.pairwise_iff_getElem.mp hsh.1 0 i h0_lt (by simp at hi; omega) hipos)
  have hfix_base : h ((ω : O) * (j : O)) = (ω : O) * (j : O) :=
    hfix _ (by simp [F]) hbase_lt_all
  have hdrop0 : ys.dropLast[0]? = some a := by
    rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem h0_lt, hhead]
  have hdropl : ys.dropLast[0 + l]? = some (ys[l]'hl_lt) := by
    rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem hl_lt]
  have hpin_l : h (ys[l]'hl_lt) = a := hpin 0 a (ys[l]'hl_lt) hdrop0 hdropl (by simp [F])
  have hgt : (ω : O) * (j : O) < h a := by
    rw [← hfix_base]
    exact hmono _ (by simp [F]) a (by simp [F]) hbase_lt
  have hlt : h a < a :=
    calc h a < h (ys[l]'hl_lt) := hmono a (by simp [F]) (ys[l]'hl_lt) (by simp [F]) ha_lt_yl
      _ = a := hpin_l
  have hbelow : BelowR SubtleOmega.Fact c [a, a + 1, a + 2] 1 :=
    ⟨htriple, fun d hd => by simp at hd; subst hd; exact ha2_lt_c⟩
  have hmapped : SubtleOmega.Fact ([a, a + 1, a + 2].map h) 1 :=
    (hkeep [a, a + 1, a + 2] 1 hbelow (fun y hy => by simp [F] at hy ⊢; tauto)).1
  have hlim : Order.IsSuccLimit (h a) := by
    have := fact_head_isSuccLimit_of_nontrivial hmapped (by simp)
    simpa using this
  exact no_isSuccLimit_between_omega_mul j hgt hlt hlim

/-- **Exact triple at every finite multiple of `ω`:**
`SubtleOmega.Fact [ω * (k + 1), ω * (k + 1) + 1, ω * (k + 1) + 2] 1` holds for every `k : ℕ`
unconditionally in ZFC. -/
theorem fact_omega_mul_succ_triple :
    ∀ k : ℕ, SubtleOmega.Fact [(ω : O) * ((k + 1 : ℕ) : O),
      (ω : O) * ((k + 1 : ℕ) : O) + 1, (ω : O) * ((k + 1 : ℕ) : O) + 2] 1 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    classical
    let a : O := (ω : O) * ((k + 1 : ℕ) : O)
    have hlt01 : a < a + 1 := lt_add_one a
    have hlt12 : a + 1 < a + 2 := (add_lt_add_iff_left a).mpr (by norm_num : (1 : O) < 2)
    have hlt02 : a < a + 2 := hlt01.trans hlt12
    -- First, no nontrivial Fact has head < a and last ≥ a
    have hno_cross : ∀ ys m, SubtleOmega.Fact ys m → (hlen : m + 2 ≤ ys.length) →
        ys[0]'(by omega) < a → ys.getLast (by intro h; simp [h] at hlen) < a := by
      intro ys m hf hlen hy0
      by_contra hge
      have hge' : a ≤ ys.getLast (by intro h; simp [h] at hlen) := not_lt.mp hge
      have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
      have hy0_sq : ys[0]'(by omega) < ω ^ (2 : O) := hy0.trans (omega_mul_lt_omega_sq (k + 1))
      obtain ⟨j, hj⟩ := exists_omega_mul_succ_of_isSuccLimit_lt_omega_sq hy0_sq hlim
      have hjlt : j < k := by
        have : (ω : O) * ((j + 1 : ℕ) : O) < (ω : O) * ((k + 1 : ℕ) : O) := hj ▸ hy0
        have h1 : ((j + 1 : ℕ) : O) < ((k + 1 : ℕ) : O) :=
          (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono.lt_iff_lt.mp this
        have h2 : j + 1 < k + 1 := by exact_mod_cast h1
        omega
      have hge3 : (ω : O) * ((j + 1 : ℕ) : O) + 3 ≤ ys.getLast (by intro h; simp [h] at hlen) := by
        have h1 : (ω : O) * ((j + 1 : ℕ) : O) + (3 : ℕ) < (ω : O) * ((j + 1 + 1 : ℕ) : O) :=
          omega_mul_add_nat_lt_succ (j + 1) 3
        have h2 : (ω : O) * ((j + 1 + 1 : ℕ) : O) ≤ a := by
          exact (Ordinal.isNormal_mul_right Ordinal.omega0_pos).monotone
            (Nat.cast_le.mpr (by omega))
        exact ((show (ω : O) * ((j + 1 : ℕ) : O) + 3 =
          (ω : O) * ((j + 1 : ℕ) : O) + ((3 : ℕ) : O) by norm_num) ▸ h1.le).trans (h2.trans hge')
      exact no_nontrivial_fact_at_omega_mul_succ_ge_three (ih j hjlt) hf hlen hj hge3
    refine fact_of_basic (c := a + 2) (by rfl)
      ⟨⟨by simp, by omega, by simp⟩, ?_, by omega⟩ (by rintro ⟨_, h⟩; omega)
    intro F low
    have hcases : ∀ y ∈ F, y < a ∨ y = a ∨ y = a + 1 := by
      intro y hy
      have hylt : y < a + 2 := low y hy
      have hyle : y ≤ a + 1 := by
        have hsucc : Order.succ (a + 1) = a + 2 := by
          rw [Order.succ_eq_add_one, add_assoc]; norm_num
        exact Order.le_of_lt_succ (hsucc.symm ▸ hylt)
      rcases lt_or_ge y a with h1 | h2
      · exact Or.inl h1
      · rcases h2.eq_or_lt with rfl | hgt
        · exact Or.inr (Or.inl rfl)
        · have hge1 : a + 1 ≤ y := by
            rw [← Order.succ_eq_add_one]
            exact Order.succ_le_of_lt hgt
          exact Or.inr (Or.inr (le_antisymm hyle hge1))
    -- Pick M : ℕ above all offsets in F ∩ [ω * k, a)
    let Fmid := F.filter (fun y => (ω : O) * (k : O) ≤ y ∧ y < a)
    have hmid : ∀ y ∈ Fmid, ∃ n : ℕ, y = (ω : O) * (k : O) + (n : O) := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨_, hge, hlt⟩
      rcases lt_omega_mul_succ_decomp hlt with hlt' | hex
      · exact absurd hlt' (not_lt.mpr hge)
      · exact hex
    choose fN hfN using hmid
    let M : ℕ := Fmid.attach.sup (fun p => fN p.1 p.2 + 1)
    let wM : O := (ω : O) * (k : O) + (M : O)
    have hwM_lt_a : wM < a := omega_mul_add_nat_lt_succ k M
    have hlt_wM : ∀ y ∈ F, y < a → y < wM := by
      intro y hy hya
      by_cases hyk : y < (ω : O) * (k : O)
      · exact hyk.trans_le le_self_add
      · have hymid : y ∈ Fmid := Finset.mem_filter.mpr ⟨hy, not_lt.mp hyk, hya⟩
        rw [hfN y hymid]
        have hle : fN y hymid + 1 ≤ M :=
          Finset.le_sup (f := fun q : {x // x ∈ Fmid} => fN q.1 q.2 + 1)
            (Finset.mem_attach _ ⟨y, hymid⟩)
        exact (Ordinal.isNormal_add_right _).strictMono (by exact_mod_cast (by omega : fN y hymid < M))
    let h : O → O := fun y => if y < a then y else if y = a then wM else a
    have hmono : ∀ y ∈ F, ∀ z ∈ F, y < z → h y < h z := by
      intro y hy z hz yz
      rcases hcases y hy with hya | rfl | rfl <;> rcases hcases z hz with hza | rfl | rfl
      · simp only [h, if_pos hya, if_pos hza]; exact yz
      · simp only [h, if_pos hya, if_neg (lt_irrefl a), if_true]; exact hlt_wM y hy hya
      · simp only [h, if_pos hya, if_neg (not_lt.mpr hlt01.le), if_neg hlt01.ne']; exact hya
      · exact absurd (yz.trans hza) (lt_irrefl _)
      · exact absurd yz (lt_irrefl _)
      · simp only [h, if_neg (lt_irrefl a), if_true,
          if_neg (not_lt.mpr hlt01.le), if_neg hlt01.ne']; exact hwM_lt_a
      · exact absurd (hlt01.trans (yz.trans hza)) (lt_irrefl _)
      · exact absurd (hlt01.trans yz) (lt_irrefl _)
      · exact absurd yz (lt_irrefl _)
    have hbound : ∀ y ∈ F, h y < a + 2 := by
      intro y hy
      rcases hcases y hy with hya | rfl | rfl
      · simp only [h, if_pos hya]; exact hya.trans hlt02
      · simp only [h, if_neg (lt_irrefl a), if_true]; exact hwM_lt_a.trans hlt02
      · simp only [h, if_neg (not_lt.mpr hlt01.le), if_neg hlt01.ne']; exact hlt02
    refine ⟨h, hmono, ?_, ?_, ?_⟩
    · intro y _ hlt
      have hya : y < a := hlt a (by simp [a])
      simp only [h, if_pos hya]
    · intro i x y hx hy _
      have hi : i = 0 := by
        have hlen := (List.getElem?_eq_some_iff.mp hy).1
        simp at hlen; omega
      subst hi
      change some a = some x at hx
      change some (a + 1) = some y at hy
      injection hx with hx'; injection hy with hy'
      subst hx'; subst hy'
      simp only [h, if_neg (not_lt.mpr hlt01.le), if_neg hlt01.ne']
    · intro ys m ⟨hf, _⟩ inF
      have hsh := fact_shape hf
      by_cases hnt : m + 2 ≤ ys.length
      · have hy0_lt : ys[0]'(by omega) < a := by
          by_contra hge
          have hge' : a ≤ ys[0]'(by omega) := not_lt.mp hge
          have hmpos := hsh.2.1
          have h0 : 0 < ys.length := by omega
          have h1 : 1 < ys.length := by omega
          have h2 : 2 < ys.length := by omega
          have h01 := List.pairwise_iff_getElem.mp hsh.1 0 1 h0 h1 (by omega)
          have h12 := List.pairwise_iff_getElem.mp hsh.1 1 2 h1 h2 (by omega)
          rcases hcases (ys[2]'h2) (inF _ (List.getElem_mem h2)) with h2a | h2eq | h2eq1
          · exact (not_lt_of_ge hge') (h01.trans (h12.trans h2a))
          · exact (not_lt_of_ge hge') (h2eq ▸ h01.trans h12)
          · have hge1 : Order.succ a ≤ ys[1]'h1 := Order.succ_le_of_lt (hge'.trans_lt h01)
            rw [Order.succ_eq_add_one] at hge1
            exact (not_lt_of_ge hge1) (h2eq1 ▸ h12)
        have hlast_lt : ys.getLast (by intro h; simp [h] at hnt) < a :=
          hno_cross ys m hf hnt hy0_lt
        have hall_lt : ∀ y ∈ ys, y < a := by
          intro y hy
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
          have hne' : ys ≠ [] := by intro h; simp [h] at hnt
          have hlast_eq : ys[ys.length - 1]'(by omega) = ys.getLast hne' :=
            (List.getLast_eq_getElem hne').symm
          rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hilt | hieq
          · exact (List.pairwise_iff_getElem.mp hsh.1 i (ys.length - 1) hi (by omega) hilt).trans
              (hlast_eq.symm ▸ hlast_lt)
          · have : ys[i]'hi = ys[ys.length - 1]'(by omega) := by congr 1
            rw [this, hlast_eq]
            exact hlast_lt
        have hmap : ys.map h = ys := by
          calc ys.map h = ys.map id := List.map_congr_left fun y hy => by simp [h, if_pos (hall_lt y hy)]
            _ = ys := List.map_id _
        rw [hmap]
        exact ⟨hf, fun d hd => (hall_lt d (List.mem_of_getLast? hd)).trans hlt02⟩
      · have hlen_eq : ys.length = m + 1 := by have := hsh.2.2; omega
        have hinc_map : (ys.map h).Pairwise (· < ·) := by
          rw [List.pairwise_map]
          exact hsh.1.imp_of_mem fun {x y} hx hy xy => hmono x (inF x hx) y (inF y hy) xy
        refine ⟨fact_of_len_eq_succ hinc_map hsh.2.1 (by simp [hlen_eq]), fun d hd => ?_⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
        exact hbound y (inF y hy)

/-- **Exact classification of all nontrivial `SubtleOmega.Fact`s starting below `ω²`:**
If `Fact ys l` is nontrivial (`l + 2 ≤ ys.length`) and `ys[0] < ω²`, then `l = 1` and
`ys = [ω * (k + 1), ω * (k + 1) + 1, ω * (k + 1) + 2]` for some `k : ℕ`. -/
theorem nontrivial_fact_lt_omega_sq_eq {ys : List O} {l : ℕ}
    (hf : SubtleOmega.Fact ys l) (hlen : l + 2 ≤ ys.length)
    (hy0 : ys[0]'(by omega) < (ω : O) ^ (2 : O)) :
    ∃ k : ℕ, l = 1 ∧
      ys = [(ω : O) * ((k + 1 : ℕ) : O),
        (ω : O) * ((k + 1 : ℕ) : O) + 1, (ω : O) * ((k + 1 : ℕ) : O) + 2] := by
  have hsh := fact_shape hf
  have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
  obtain ⟨k, hk⟩ := exists_omega_mul_succ_of_isSuccLimit_lt_omega_sq hy0 hlim
  let a : O := (ω : O) * ((k + 1 : ℕ) : O)
  have hne : ys ≠ [] := by intro h; simp [h] at hlen
  have hlast_lt3 : ys.getLast hne < a + 3 := by
    by_contra hge
    exact no_nontrivial_fact_at_omega_mul_succ_ge_three (fact_omega_mul_succ_triple k)
      hf hlen hk (not_lt.mp hge)
  have hlast_le2 : ys.getLast hne ≤ a + 2 := by
    have hsucc : Order.succ (a + 2) = a + 3 := by
      rw [Order.succ_eq_add_one, add_assoc]; norm_num
    exact Order.le_of_lt_succ (hsucc.symm ▸ hlast_lt3)
  have hge_idx : ∀ i (hi : i < ys.length), a + (i : O) ≤ ys[i]'hi := by
    intro i
    induction i with
    | zero =>
      intro hi
      simp only [Nat.cast_zero, add_zero]
      exact hk.symm.le
    | succ i ih =>
      intro hi
      have h1 : a + (i : O) < ys[i + 1]'hi :=
        (ih (by omega)).trans_lt (List.pairwise_iff_getElem.mp hsh.1 i (i + 1) (by omega) hi (by omega))
      have hsucc : Order.succ (a + (i : O)) = a + ((i + 1 : ℕ) : O) := by
        rw [Order.succ_eq_add_one, Nat.cast_succ, add_assoc]
      exact hsucc ▸ Order.succ_le_of_lt h1
  have hlen_le3 : ys.length ≤ 3 := by
    by_contra hgt
    have h3 : 3 < ys.length := by omega
    have hge3 : a + (3 : O) ≤ ys[3]'h3 := by
      simpa using hge_idx 3 h3
    have h3_le_last : ys[3]'h3 ≤ ys.getLast hne := by
      rw [List.getLast_eq_getElem hne]
      rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt h3) with hilt | hieq
      · exact (List.pairwise_iff_getElem.mp hsh.1 3 (ys.length - 1) h3 (by omega) hilt).le
      · have : ys[3]'h3 = ys[ys.length - 1]'(by omega) := by congr 1
        exact this.le
    exact (not_lt_of_ge (hge3.trans h3_le_last)) hlast_lt3
  have hl1 : l = 1 := by have := hsh.2.1; omega
  have hlen3 : ys.length = 3 := by omega
  have h2_eq : ys[2]'(by omega) = a + 2 := by
    have hle : ys[2]'(by omega) ≤ a + 2 := by
      have : ys[2]'(by omega) = ys.getLast hne := by
        rw [List.getLast_eq_getElem hne]; congr 1; omega
      exact this ▸ hlast_le2
    have hge : a + 2 ≤ ys[2]'(by omega) := by simpa using hge_idx 2 (by omega)
    exact le_antisymm hle hge
  have h1_eq : ys[1]'(by omega) = a + 1 := by
    have hge : Order.succ a ≤ ys[1]'(by omega) := Order.succ_le_of_lt (by
      show (ω : O) * ((k + 1 : ℕ) : O) < ys[1]'(by omega)
      rw [← hk]
      exact List.pairwise_iff_getElem.mp hsh.1 0 1 (by omega) (by omega) (by omega))
    rw [Order.succ_eq_add_one] at hge
    have hlt2 : ys[1]'(by omega) < a + 2 := by
      rw [← h2_eq]
      exact List.pairwise_iff_getElem.mp hsh.1 1 2 (by omega) (by omega) (by omega)
    have hle : ys[1]'(by omega) ≤ a + 1 := by
      have hsucc : Order.succ (a + 1) = a + 2 := by
        rw [Order.succ_eq_add_one, add_assoc]; norm_num
      exact Order.le_of_lt_succ (hsucc.symm ▸ hlt2)
    exact le_antisymm hle hge
  refine ⟨k, hl1, ?_⟩
  rcases ys with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩
  · simp at hlen3
  · simp at hlen3
  · simp at hlen3
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hk h1_eq h2_eq
    simp [hk, h1_eq, h2_eq, a]
  · simp at hlen3

/-- `NoCrossing α`: no nontrivial `SubtleOmega.Fact` has an element `< α` and an element `≥ α`. -/
def NoCrossing (α : O) : Prop :=
  ∀ ys l, SubtleOmega.Fact ys l → l + 2 ≤ ys.length →
    (∀ y ∈ ys, y < α) ∨ (∀ y ∈ ys, α ≤ y)

/-- No nontrivial `SubtleOmega.Fact` crosses `ω * (k + 1)`. -/
theorem noCrossing_omega_mul_succ (k : ℕ) : NoCrossing ((ω : O) * ((k + 1 : ℕ) : O)) := by
  intro ys l hf hlen
  have hsh := fact_shape hf
  by_cases hy0 : ys[0]'(by omega) < (ω : O) * ((k + 1 : ℕ) : O)
  · left
    obtain ⟨j, _, hys⟩ := nontrivial_fact_lt_omega_sq_eq hf hlen
      (hy0.trans (omega_mul_lt_omega_sq (k + 1)))
    have hy0' : (ω : O) * ((j + 1 : ℕ) : O) < (ω : O) * ((k + 1 : ℕ) : O) := by
      have h0eq : ys[0]'(by omega) = (ω : O) * ((j + 1 : ℕ) : O) := by simp [hys]
      rwa [← h0eq]
    have hjlt : j < k := by
      have h1 : ((j + 1 : ℕ) : O) < ((k + 1 : ℕ) : O) :=
        (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono.lt_iff_lt.mp hy0'
      have h2 : j + 1 < k + 1 := by exact_mod_cast h1
      omega
    have hj_le : j + 1 ≤ k := by omega
    have hle_k : (ω : O) * ((j + 1 : ℕ) : O) ≤ (ω : O) * (k : O) :=
      (Ordinal.isNormal_mul_right Ordinal.omega0_pos).monotone (Nat.cast_le.mpr hj_le)
    have h2lt : (ω : O) * ((j + 1 : ℕ) : O) + 2 < (ω : O) * ((k + 1 : ℕ) : O) := by
      have h0 : (ω : O) * (k : O) + ((2 : ℕ) : O) < (ω : O) * ((k + 1 : ℕ) : O) :=
        omega_mul_add_nat_lt_succ k 2
      have hle2 : (ω : O) * ((j + 1 : ℕ) : O) + 2 ≤ (ω : O) * (k : O) + 2 :=
        add_le_add hle_k le_rfl
      exact hle2.trans_lt (by simpa using h0)
    intro y hy
    rw [hys] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact hy0'
    · exact ((add_lt_add_iff_left _).mpr (by norm_num : (1 : O) < 2)).trans h2lt
    · exact h2lt
  · right
    have hge0 : (ω : O) * ((k + 1 : ℕ) : O) ≤ ys[0]'(by omega) := not_lt.mp hy0
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact hge0
    · exact hge0.trans (List.pairwise_iff_getElem.mp hsh.1 0 i (by omega) hi hipos).le

/-- No nontrivial `SubtleOmega.Fact` crosses `ω²`. -/
theorem noCrossing_omega_sq : NoCrossing ((ω : O) ^ (2 : O)) := by
  intro ys l hf hlen
  have hsh := fact_shape hf
  by_cases hy0 : ys[0]'(by omega) < (ω : O) ^ (2 : O)
  · left
    obtain ⟨k, _, rfl⟩ := nontrivial_fact_lt_omega_sq_eq hf hlen hy0
    have h2lt : (ω : O) * ((k + 1 : ℕ) : O) + 2 < (ω : O) ^ (2 : O) := by
      have h1 : (ω : O) * ((k + 1 : ℕ) : O) + ((2 : ℕ) : O) < (ω : O) * ((k + 1 + 1 : ℕ) : O) :=
        omega_mul_add_nat_lt_succ (k + 1) 2
      exact (by simpa using h1 : (ω : O) * ((k + 1 : ℕ) : O) + 2 <
        (ω : O) * ((k + 1 + 1 : ℕ) : O)).trans (omega_mul_lt_omega_sq (k + 1 + 1))
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact omega_mul_lt_omega_sq (k + 1)
    · exact ((add_lt_add_iff_left _).mpr (by norm_num : (1 : O) < 2)).trans h2lt
    · exact h2lt
  · right
    have hge0 : (ω : O) ^ (2 : O) ≤ ys[0]'(by omega) := not_lt.mp hy0
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact hge0
    · exact hge0.trans (List.pairwise_iff_getElem.mp hsh.1 0 i (by omega) hi hipos).le

end BelowOmegaSqFacts

/-! ### 4. Exact `ω²`-boundary classification and 2-spaced parity divergence from `PureR1.R1` -/

section OmegaSqBoundary

private theorem lt_omega_sq_exists_mul {x : O} (hx : x < (ω : O) ^ (2 : O)) :
    ∃ k : ℕ, x < (ω : O) * (k : O) := by
  have hdiv_lt : x / ω < ω := by
    rw [← Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero]
    rwa [← omega_sq_eq]
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hdiv_lt
  refine ⟨m + 1, ?_⟩
  have hmod_lt : x % ω < ω := Ordinal.mod_lt x Ordinal.omega0_ne_zero
  obtain ⟨r, hr⟩ := Ordinal.lt_omega0.mp hmod_lt
  have hdecomp : x = ω * (m : O) + (r : O) := by rw [← hm, ← hr, Ordinal.div_add_mod]
  rw [hdecomp]
  exact omega_mul_add_nat_lt_succ m r

/-- First `ω²` triple: `Fact [ω², ω² + 1, ω² + 2] 1` holds in ZFC. -/
theorem fact_omega_sq_triple_1 :
    SubtleOmega.Fact [(ω : O) ^ (2 : O), (ω : O) ^ (2 : O) + 1, (ω : O) ^ (2 : O) + 2] 1 := by
  classical
  let a : O := (ω : O) ^ (2 : O)
  have hlt01 : a < a + 1 := lt_add_one a
  have hlt12 : a + 1 < a + 2 := (add_lt_add_iff_left a).mpr (by norm_num : (1 : O) < 2)
  have hlt02 : a < a + 2 := hlt01.trans hlt12
  refine fact_of_basic (c := a + 2) (by rfl)
    ⟨⟨by simp, by omega, by simp⟩, ?_, by omega⟩ (by rintro ⟨_, h⟩; omega)
  intro F low
  have hcases : ∀ y ∈ F, y < a ∨ y = a ∨ y = a + 1 := by
    intro y hy
    have hylt : y < a + 2 := low y hy
    have hyle : y ≤ a + 1 := by
      have hsucc : Order.succ (a + 1) = a + 2 := by rw [Order.succ_eq_add_one, add_assoc]; norm_num
      exact Order.le_of_lt_succ (hsucc.symm ▸ hylt)
    rcases lt_or_ge y a with h1 | h2
    · exact Or.inl h1
    · rcases h2.eq_or_lt with rfl | hgt
      · exact Or.inr (Or.inl rfl)
      · have hge1 : a + 1 ≤ y := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hgt
        exact Or.inr (Or.inr (le_antisymm hyle hge1))
  let Flo := F.filter (· < a)
  have hmul : ∀ y ∈ Flo, ∃ k : ℕ, y < (ω : O) * (k : O) := fun y hy =>
    lt_omega_sq_exists_mul (Finset.mem_filter.mp hy).2
  choose fK hfK using hmul
  let K : ℕ := Flo.attach.sup (fun p => fK p.1 p.2)
  let wK : O := (ω : O) * (K : O)
  have hwK_lt : wK < a := omega_mul_lt_omega_sq K
  have hlt_wK : ∀ y ∈ F, y < a → y < wK := by
    intro y hy hya
    have hyf : y ∈ Flo := Finset.mem_filter.mpr ⟨hy, hya⟩
    have hle : fK y hyf ≤ K := Finset.le_sup (f := fun q : {x // x ∈ Flo} => fK q.1 q.2)
      (Finset.mem_attach _ ⟨y, hyf⟩)
    exact (hfK y hyf).trans_le ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).monotone
      (Nat.cast_le.mpr hle))
  let h : O → O := fun y => if y < a then y else if y = a then wK else a
  have hmono : ∀ y ∈ F, ∀ z ∈ F, y < z → h y < h z := by
    intro y hy z hz yz
    rcases hcases y hy with hya | rfl | rfl <;> rcases hcases z hz with hza | rfl | rfl
    · simp only [h, if_pos hya, if_pos hza]; exact yz
    · simp only [h, if_pos hya, if_neg (lt_irrefl a), if_true]; exact hlt_wK y hy hya
    · simp only [h, if_pos hya, if_neg (not_lt.mpr hlt01.le), if_neg hlt01.ne']; exact hya
    · exact absurd (yz.trans hza) (lt_irrefl _)
    · exact absurd yz (lt_irrefl _)
    · simp only [h, if_neg (lt_irrefl a), if_true,
        if_neg (not_lt.mpr hlt01.le), if_neg hlt01.ne']; exact hwK_lt
    · exact absurd (hlt01.trans (yz.trans hza)) (lt_irrefl _)
    · exact absurd (hlt01.trans yz) (lt_irrefl _)
    · exact absurd yz (lt_irrefl _)
  have hbound : ∀ y ∈ F, h y < a + 2 := by
    intro y hy
    rcases hcases y hy with hya | rfl | rfl
    · simp only [h, if_pos hya]; exact hya.trans hlt02
    · simp only [h, if_neg (lt_irrefl a), if_true]; exact hwK_lt.trans hlt02
    · simp only [h, if_neg (not_lt.mpr hlt01.le), if_neg hlt01.ne']; exact hlt02
  refine ⟨h, hmono, ?_, ?_, ?_⟩
  · intro y _ hlt; exact if_pos (hlt a (by simp [a]))
  · intro i x y hx hy _
    have hi : i = 0 := by
      have hlen := (List.getElem?_eq_some_iff.mp hy).1; simp at hlen; omega
    subst hi
    change some a = some x at hx
    change some (a + 1) = some y at hy
    injection hx with hx'; injection hy with hy'
    subst hx'; subst hy'
    simp only [h, if_neg (not_lt.mpr hlt01.le), if_neg hlt01.ne']
  · intro ys m ⟨hf, _⟩ inF
    have hsh := fact_shape hf
    by_cases hnt : m + 2 ≤ ys.length
    · rcases noCrossing_omega_sq ys m hf hnt with hall_lt | hall_ge
      · have hmap : ys.map h = ys := by
          calc ys.map h = ys.map id := List.map_congr_left fun y hy => by
                have hy' : y < a := hall_lt y hy; simp [h, hy']
            _ = ys := List.map_id _
        rw [hmap]
        exact ⟨hf, fun d hd => (hall_lt d (List.mem_of_getLast? hd)).trans hlt02⟩
      · exfalso
        have hmpos := hsh.2.1
        have h0 : 0 < ys.length := by omega
        have h1 : 1 < ys.length := by omega
        have h2 : 2 < ys.length := by omega
        have hge0 : a ≤ ys[0]'h0 := hall_ge _ (List.getElem_mem h0)
        have h01 := List.pairwise_iff_getElem.mp hsh.1 0 1 h0 h1 (by omega)
        have h12 := List.pairwise_iff_getElem.mp hsh.1 1 2 h1 h2 (by omega)
        rcases hcases (ys[2]'h2) (inF _ (List.getElem_mem h2)) with h2a | h2eq | h2eq1
        · exact (not_lt_of_ge hge0) (h01.trans (h12.trans h2a))
        · exact (not_lt_of_ge hge0) (h2eq ▸ h01.trans h12)
        · have hge1 : Order.succ a ≤ ys[1]'h1 := Order.succ_le_of_lt (hge0.trans_lt h01)
          rw [Order.succ_eq_add_one] at hge1
          exact (not_lt_of_ge hge1) (h2eq1 ▸ h12)
    · have hlen_eq : ys.length = m + 1 := by have := hsh.2.2; omega
      have hinc_map : (ys.map h).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact hsh.1.imp_of_mem fun {x y} hx hy xy => hmono x (inF x hx) y (inF y hy) xy
      refine ⟨fact_of_len_eq_succ hinc_map hsh.2.1 (by simp [hlen_eq]), fun d hd => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
      exact hbound y (inF y hy)

/-- **Parity obstruction at `ω² + 2` (diverging from `PureR1.R1 (ω²) (ω² + 2)`):**
No nontrivial `SubtleOmega.Fact ys l` has `ys[0] = ω²`, `ys[l] ∈ {ω² + 1, ω² + 2}`, and
`ω² + 3 ≤ ys.getLast`. -/
theorem not_nontrivial_fact_omega_sq_pin_one_or_two {ys : List O} {l : ℕ}
    (hf : SubtleOmega.Fact ys l) (hlen : l + 2 ≤ ys.length)
    (hhead : ys[0]'(by omega) = (ω : O) ^ (2 : O))
    (hpin_le : ys[l]'(by omega) ≤ (ω : O) ^ (2 : O) + 2)
    (hlast : (ω : O) ^ (2 : O) + 3 ≤ ys.getLast (by intro h; simp [h] at hlen)) :
    False := by
  classical
  have hsh := fact_shape hf
  have hne : ys ≠ [] := by intro h; simp [h] at hlen
  let a : O := (ω : O) ^ (2 : O)
  let c : O := ys.getLast hne
  have hc : ys.getLast? = some c := List.getLast?_eq_some_getLast hne
  have hrefl := (fact_unfold hc hf).1.2.1
  have h0_lt : 0 < ys.length := by omega
  have hl_lt : l < ys.length := by omega
  have ha1 : a < a + 1 := lt_add_one a
  have ha2 : a + 1 < a + 2 := (add_lt_add_iff_left a).mpr (by norm_num : (1 : O) < 2)
  have ha3 : a + 2 < a + 3 := (add_lt_add_iff_left a).mpr (by norm_num : (2 : O) < 3)
  have ha2_lt_c : a + 2 < c := ha3.trans_le hlast
  let F : Finset O := {a, a + 1, a + 2}
  have hlow : ∀ y ∈ F, y < c := by
    intro y hy
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ha1.trans (ha2.trans ha2_lt_c)
    · exact ha2.trans ha2_lt_c
    · exact ha2_lt_c
  obtain ⟨h, hmono, _, hpin, hkeep⟩ := hrefl F hlow
  have ha_lt_yl : a < ys[l]'hl_lt := by
    show (ω : O) ^ (2 : O) < ys[l]'hl_lt
    rw [← hhead]
    exact List.pairwise_iff_getElem.mp hsh.1 0 l h0_lt hl_lt hsh.2.1
  have hyl_mem : ys[l]'hl_lt ∈ F := by
    have hge1 : a + 1 ≤ ys[l]'hl_lt := by
      simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt ha_lt_yl
    rcases hge1.eq_or_lt with h1 | hgt1
    · simp [F, ← h1]
    · have hge2 : a + 2 ≤ ys[l]'hl_lt := by
        have hsucc : Order.succ (a + 1) = a + 2 := by rw [Order.succ_eq_add_one, add_assoc]; norm_num
        exact hsucc ▸ Order.succ_le_of_lt hgt1
      have h2 : ys[l]'hl_lt = a + 2 := le_antisymm hpin_le hge2
      simp [F, h2]
  have hdrop0 : ys.dropLast[0]? = some a := by
    rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem h0_lt, hhead]
  have hdropl : ys.dropLast[0 + l]? = some (ys[l]'hl_lt) := by
    rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem hl_lt]
  have hpin_eq : h (ys[l]'hl_lt) = a := hpin 0 a (ys[l]'hl_lt) hdrop0 hdropl hyl_mem
  have hha_lt : h a < a :=
    calc h a < h (ys[l]'hl_lt) := hmono a (by simp [F]) (ys[l]'hl_lt) hyl_mem ha_lt_yl
      _ = a := hpin_eq
  have hha2_ge : a ≤ h (a + 2) := by
    rcases hpin_le.eq_or_lt with heq | hlt
    · rw [← heq, hpin_eq]
    · exact calc a = h (ys[l]'hl_lt) := hpin_eq.symm
        _ ≤ h (a + 2) := (hmono (ys[l]'hl_lt) hyl_mem (a + 2) (by simp [F]) hlt).le
  have hbelow : BelowR SubtleOmega.Fact c [a, a + 1, a + 2] 1 :=
    ⟨fact_omega_sq_triple_1, fun d hd => by simp at hd; subst hd; exact ha2_lt_c⟩
  have hmapped : SubtleOmega.Fact ([a, a + 1, a + 2].map h) 1 :=
    (hkeep [a, a + 1, a + 2] 1 hbelow (fun y hy => by simp [F] at hy ⊢; exact hy)).1
  rcases noCrossing_omega_sq _ 1 hmapped (by simp) with hall_lt | hall_ge
  · exact (not_lt_of_ge hha2_ge) (hall_lt (h (a + 2)) (by simp))
  · exact (not_lt_of_ge (hall_ge (h a) (by simp))) hha_lt

/-- `¬ Fact [ω², ω² + 2, ω² + 3] 1`, diverging from `PureR1.R1 (ω²) (ω² + 2) = true`. -/
theorem not_fact_omega_sq_triple_2 :
    ¬ SubtleOmega.Fact [(ω : O) ^ (2 : O), (ω : O) ^ (2 : O) + 2, (ω : O) ^ (2 : O) + 3] 1 :=
  fun hf => not_nontrivial_fact_omega_sq_pin_one_or_two hf (by simp) rfl le_rfl (by simp)

/-- `¬ Fact [ω², ω² + 1, ω² + 3] 1`. -/
theorem not_fact_omega_sq_triple_1_gap :
    ¬ SubtleOmega.Fact [(ω : O) ^ (2 : O), (ω : O) ^ (2 : O) + 1, (ω : O) ^ (2 : O) + 3] 1 :=
  fun hf => not_nontrivial_fact_omega_sq_pin_one_or_two hf (by simp) rfl
    ((add_le_add_iff_left _).mpr (by norm_num : (1 : O) ≤ 2)) (by simp)

/-- Unique nontrivial `Fact` inside `[ω², ω² + 3]`: any nontrivial `Fact ys m` with
`∀ y ∈ ys, ω² ≤ y ∧ y < ω² + 4` must be `[ω², ω² + 1, ω² + 2]` with `m = 1`. -/
private theorem nontrivial_fact_in_omega_sq_add_four_eq {ys : List O} {m : ℕ}
    (hf : SubtleOmega.Fact ys m) (hlen : m + 2 ≤ ys.length)
    (hge : ∀ y ∈ ys, (ω : O) ^ (2 : O) ≤ y)
    (hlt : ∀ y ∈ ys, y < (ω : O) ^ (2 : O) + 4) :
    m = 1 ∧ ys = [(ω : O) ^ (2 : O), (ω : O) ^ (2 : O) + 1, (ω : O) ^ (2 : O) + 2] := by
  let a : O := (ω : O) ^ (2 : O)
  have hsh := fact_shape hf
  have hne : ys ≠ [] := by intro h; simp [h] at hlen
  have hle3 : ∀ y ∈ ys, y ≤ a + 3 := fun y hy => by
    have hsucc : Order.succ (a + 3) = a + 4 := by rw [Order.succ_eq_add_one, add_assoc]; norm_num
    exact Order.le_of_lt_succ (hsucc.symm ▸ hlt y hy)
  have hy0_eq : ys[0]'(by omega) = a := by
    have hge0 : a ≤ ys[0]'(by omega) := hge _ (List.getElem_mem _)
    have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
    rcases hge0.eq_or_lt with h0 | hgt0
    · exact h0.symm
    · exfalso
      have hle_y0 : ys[0]'(by omega) ≤ a + 3 := hle3 _ (List.getElem_mem _)
      have hsub : ys[0]'(by omega) - a ≤ 3 := by
        have h1 : a + (ys[0]'(by omega) - a) = ys[0]'(by omega) := Ordinal.add_sub_cancel_of_le hge0
        rw [← h1] at hle_y0
        exact (add_le_add_iff_left a).mp hle_y0
      have hlt_w : ys[0]'(by omega) - a < ω :=
        hsub.trans_lt (by exact_mod_cast (by omega : 3 < 4) |> fun _ =>
          (show (3 : O) = ((3 : ℕ) : O) by norm_num) ▸ Ordinal.natCast_lt_omega0 3)
      obtain ⟨r, hr⟩ := Ordinal.lt_omega0.mp hlt_w
      have hdecomp : ys[0]'(by omega) = a + (r : O) := by
        rw [← hr, Ordinal.add_sub_cancel_of_le hge0]
      cases r with
      | zero => simp only [Nat.cast_zero, add_zero] at hdecomp; exact hgt0.ne' hdecomp
      | succ r' =>
        have hsucc : Order.succ (a + (r' : O)) = ys[0]'(by omega) := by
          rw [hdecomp, Order.succ_eq_add_one, Nat.cast_succ, add_assoc]
        exact hlim.2 _ (hsucc ▸ Order.covBy_succ _)
  have hlast_le3 : ys.getLast hne ≤ a + 3 := hle3 _ (List.getLast_mem hne)
  have hlast_lt3 : ys.getLast hne < a + 3 := by
    by_contra hge3
    have hlast_eq3 : ys.getLast hne = a + 3 := le_antisymm hlast_le3 (not_lt.mp hge3)
    have hyl_lt3 : ys[m]'(by omega) < a + 3 := by
      rw [← hlast_eq3, List.getLast_eq_getElem hne]
      exact List.pairwise_iff_getElem.mp hsh.1 m (ys.length - 1) (by omega) (by omega) (by omega)
    have hyl_le2 : ys[m]'(by omega) ≤ a + 2 := by
      have hsucc : Order.succ (a + 2) = a + 3 := by rw [Order.succ_eq_add_one, add_assoc]; norm_num
      exact Order.le_of_lt_succ (hsucc.symm ▸ hyl_lt3)
    exact not_nontrivial_fact_omega_sq_pin_one_or_two hf hlen hy0_eq hyl_le2 hlast_eq3.symm.le
  have hlast_le2 : ys.getLast hne ≤ a + 2 := by
    have hsucc : Order.succ (a + 2) = a + 3 := by rw [Order.succ_eq_add_one, add_assoc]; norm_num
    exact Order.le_of_lt_succ (hsucc.symm ▸ hlast_lt3)
  have hge_idx : ∀ i (hi : i < ys.length), a + (i : O) ≤ ys[i]'hi := by
    intro i
    induction i with
    | zero => intro hi; simp only [Nat.cast_zero, add_zero]; exact hy0_eq.symm.le
    | succ i ih =>
      intro hi
      have h1 : a + (i : O) < ys[i + 1]'hi :=
        (ih (by omega)).trans_lt (List.pairwise_iff_getElem.mp hsh.1 i (i + 1) (by omega) hi (by omega))
      have hsucc : Order.succ (a + (i : O)) = a + ((i + 1 : ℕ) : O) := by
        rw [Order.succ_eq_add_one, Nat.cast_succ, add_assoc]
      exact hsucc ▸ Order.succ_le_of_lt h1
  have hlen_le3 : ys.length ≤ 3 := by
    by_contra hgt
    have h3 : 3 < ys.length := by omega
    have hge3 : a + (3 : O) ≤ ys[3]'h3 := by simpa using hge_idx 3 h3
    have h3_le : ys[3]'h3 ≤ ys.getLast hne := by
      rw [List.getLast_eq_getElem hne]
      rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt h3) with hilt | hieq
      · exact (List.pairwise_iff_getElem.mp hsh.1 3 (ys.length - 1) h3 (by omega) hilt).le
      · have : ys[3]'h3 = ys[ys.length - 1]'(by omega) := by congr 1
        exact this.le
    exact (not_lt_of_ge (hge3.trans h3_le)) hlast_lt3
  have hm1 : m = 1 := by have := hsh.2.1; omega
  have hlen3 : ys.length = 3 := by omega
  have h2_eq : ys[2]'(by omega) = a + 2 := by
    have hle : ys[2]'(by omega) ≤ a + 2 := by
      have : ys[2]'(by omega) = ys.getLast hne := by rw [List.getLast_eq_getElem hne]; congr 1; omega
      exact this ▸ hlast_le2
    exact le_antisymm hle (by simpa using hge_idx 2 (by omega))
  have h1_eq : ys[1]'(by omega) = a + 1 := by
    have hlt2 : ys[1]'(by omega) < a + 2 := by
      rw [← h2_eq]; exact List.pairwise_iff_getElem.mp hsh.1 1 2 (by omega) (by omega) (by omega)
    have hle : ys[1]'(by omega) ≤ a + 1 := by
      have hsucc : Order.succ (a + 1) = a + 2 := by rw [Order.succ_eq_add_one, add_assoc]; norm_num
      exact Order.le_of_lt_succ (hsucc.symm ▸ hlt2)
    have hge : Order.succ a ≤ ys[1]'(by omega) := Order.succ_le_of_lt (by
      rw [← hy0_eq]
      exact List.pairwise_iff_getElem.mp hsh.1 0 1 (by omega) (by omega) (by omega))
    rw [Order.succ_eq_add_one] at hge
    exact le_antisymm hle hge
  refine ⟨hm1, ?_⟩
  rcases ys with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩
  · simp at hlen3
  · simp at hlen3
  · simp at hlen3
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hy0_eq h1_eq h2_eq
    simp [hy0_eq, h1_eq, h2_eq, a]
  · simp at hlen3

/-- Shared `Refl` witness for `ω² + 3 ↦ ω²` below `ω² + 4`: works for any `xs` with head `ω²`
and `xs[l] = ω² + 3` (`xs.length = l + 1`), powering both `l = 1` and `l = 2`! -/
private theorem refl_omega_sq_pin_three {xs : List O} {l : ℕ}
    (hlen : xs.length = l + 1)
    (hhead : xs[0]'(by omega) = (ω : O) ^ (2 : O))
    (hlast : xs[l]'(by omega) = (ω : O) ^ (2 : O) + 3) :
    SubtleReflection.Refl (BelowR SubtleOmega.Fact ((ω : O) ^ (2 : O) + 4)) xs
      ((ω : O) ^ (2 : O) + 4) l := by
  classical
  let a : O := (ω : O) ^ (2 : O)
  have hlt01 : a < a + 1 := lt_add_one a
  have hlt12 : a + 1 < a + 2 := (add_lt_add_iff_left a).mpr (by norm_num : (1 : O) < 2)
  have hlt23 : a + 2 < a + 3 := (add_lt_add_iff_left a).mpr (by norm_num : (2 : O) < 3)
  have hlt34 : a + 3 < a + 4 := (add_lt_add_iff_left a).mpr (by norm_num : (3 : O) < 4)
  intro F low
  have hcases : ∀ y ∈ F, y < a ∨ y = a ∨ y = a + 1 ∨ y = a + 2 ∨ y = a + 3 := by
    intro y hy
    have hylt : y < a + 4 := low y hy
    have hyle3 : y ≤ a + 3 := by
      have hsucc : Order.succ (a + 3) = a + 4 := by rw [Order.succ_eq_add_one, add_assoc]; norm_num
      exact Order.le_of_lt_succ (hsucc.symm ▸ hylt)
    rcases lt_or_ge y a with h0 | hge0
    · exact Or.inl h0
    · rcases hge0.eq_or_lt with rfl | hgt0
      · exact Or.inr (Or.inl rfl)
      · have hge1 : a + 1 ≤ y := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hgt0
        rcases hge1.eq_or_lt with rfl | hgt1
        · exact Or.inr (Or.inr (Or.inl rfl))
        · have hge2 : a + 2 ≤ y := by
            have hsucc : Order.succ (a + 1) = a + 2 := by rw [Order.succ_eq_add_one, add_assoc]; norm_num
            exact hsucc ▸ Order.succ_le_of_lt hgt1
          rcases hge2.eq_or_lt with rfl | hgt2
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · have hge3 : a + 3 ≤ y := by
              have hsucc : Order.succ (a + 2) = a + 3 := by rw [Order.succ_eq_add_one, add_assoc]; norm_num
              exact hsucc ▸ Order.succ_le_of_lt hgt2
            exact Or.inr (Or.inr (Or.inr (Or.inr (le_antisymm hyle3 hge3))))
  let Flo := F.filter (· < a)
  have hmul : ∀ y ∈ Flo, ∃ k : ℕ, y < (ω : O) * (k : O) := fun y hy =>
    lt_omega_sq_exists_mul (Finset.mem_filter.mp hy).2
  choose fK hfK using hmul
  let K : ℕ := Flo.attach.sup (fun p => fK p.1 p.2)
  let wK : O := (ω : O) * ((K + 1 : ℕ) : O)
  have hwK_lt : wK + 2 < a := by
    have h1 : wK + ((2 : ℕ) : O) < (ω : O) * ((K + 1 + 1 : ℕ) : O) :=
      omega_mul_add_nat_lt_succ (K + 1) 2
    exact (by simpa [wK] using h1 : wK + 2 < (ω : O) * ((K + 1 + 1 : ℕ) : O)).trans
      (omega_mul_lt_omega_sq (K + 1 + 1))
  have hwK01 : wK < wK + 1 := lt_add_one wK
  have hwK12 : wK + 1 < wK + 2 := (add_lt_add_iff_left wK).mpr (by norm_num : (1 : O) < 2)
  have hlt_wK : ∀ y ∈ F, y < a → y < wK := by
    intro y hy hya
    have hyf : y ∈ Flo := Finset.mem_filter.mpr ⟨hy, hya⟩
    have hle : fK y hyf ≤ K + 1 :=
      (Finset.le_sup (f := fun q : {x // x ∈ Flo} => fK q.1 q.2)
        (Finset.mem_attach _ ⟨y, hyf⟩)).trans (Nat.le_succ K)
    exact (hfK y hyf).trans_le ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).monotone
      (Nat.cast_le.mpr hle))
  let h : O → O := fun y =>
    if y < a then y
    else if y = a then wK
    else if y = a + 1 then wK + 1
    else if y = a + 2 then wK + 2
    else a
  have ha_eq : h a = wK := by simp [h]
  have ha1_eq : h (a + 1) = wK + 1 := by
    simp [h, not_lt.mpr hlt01.le, hlt01.ne']
  have ha2_eq : h (a + 2) = wK + 2 := by
    simp [h, not_lt.mpr (hlt01.trans hlt12).le, (hlt01.trans hlt12).ne', hlt12.ne']
  have ha3_eq : h (a + 3) = a := by
    simp [h, not_lt.mpr (hlt01.trans (hlt12.trans hlt23)).le,
      (hlt01.trans (hlt12.trans hlt23)).ne', (hlt12.trans hlt23).ne', hlt23.ne']
  have hmono : ∀ y ∈ F, ∀ z ∈ F, y < z → h y < h z := by
    intro y hy z hz yz
    rcases hcases y hy with hya | rfl | rfl | rfl | rfl <;>
    rcases hcases z hz with hza | rfl | rfl | rfl | rfl
    · simp only [h, if_pos hya, if_pos hza]; exact yz
    · rw [show h y = y from if_pos hya, ha_eq]; exact hlt_wK y hy hya
    · rw [show h y = y from if_pos hya, ha1_eq]; exact (hlt_wK y hy hya).trans hwK01
    · rw [show h y = y from if_pos hya, ha2_eq]; exact (hlt_wK y hy hya).trans (hwK01.trans hwK12)
    · rw [show h y = y from if_pos hya, ha3_eq]; exact hya
    · exact absurd (yz.trans hza) (lt_irrefl _)
    · exact absurd yz (lt_irrefl _)
    · rw [ha_eq, ha1_eq]; exact hwK01
    · rw [ha_eq, ha2_eq]; exact hwK01.trans hwK12
    · rw [ha_eq, ha3_eq]; exact hwK01.trans (hwK12.trans hwK_lt)
    · exact absurd (hlt01.trans (yz.trans hza)) (lt_irrefl _)
    · exact absurd (hlt01.trans yz) (lt_irrefl _)
    · exact absurd yz (lt_irrefl _)
    · rw [ha1_eq, ha2_eq]; exact hwK12
    · rw [ha1_eq, ha3_eq]; exact hwK12.trans hwK_lt
    · exact absurd ((hlt01.trans hlt12).trans (yz.trans hza)) (lt_irrefl _)
    · exact absurd ((hlt01.trans hlt12).trans yz) (lt_irrefl _)
    · exact absurd (hlt12.trans yz) (lt_irrefl _)
    · exact absurd yz (lt_irrefl _)
    · rw [ha2_eq, ha3_eq]; exact hwK_lt
    · exact absurd ((hlt01.trans (hlt12.trans hlt23)).trans (yz.trans hza)) (lt_irrefl _)
    · exact absurd ((hlt01.trans (hlt12.trans hlt23)).trans yz) (lt_irrefl _)
    · exact absurd ((hlt12.trans hlt23).trans yz) (lt_irrefl _)
    · exact absurd (hlt23.trans yz) (lt_irrefl _)
    · exact absurd yz (lt_irrefl _)
  have hbound : ∀ y ∈ F, h y < a + 4 := by
    intro y hy
    have ha_lt4 : a < a + 4 := hlt01.trans (hlt12.trans (hlt23.trans hlt34))
    rcases hcases y hy with hya | rfl | rfl | rfl | rfl
    · rw [show h y = y from if_pos hya]; exact hya.trans ha_lt4
    · rw [ha_eq]; exact (hwK01.trans (hwK12.trans hwK_lt)).trans ha_lt4
    · rw [ha1_eq]; exact (hwK12.trans hwK_lt).trans ha_lt4
    · rw [ha2_eq]; exact hwK_lt.trans ha_lt4
    · rw [ha3_eq]; exact ha_lt4
  refine ⟨h, hmono, ?_, ?_, ?_⟩
  · intro y _ hlt
    have ha_mem : a ∈ xs := by
      rw [show a = xs[0]'(by omega) from hhead.symm]
      exact List.getElem_mem (by omega)
    have hya : y < a := hlt a ha_mem
    exact if_pos hya
  · intro i x y hx hy _
    have hi : i = 0 := by
      have hbi := (List.getElem?_eq_some_iff.mp hy).1; omega
    subst hi
    rw [List.getElem?_eq_getElem (by omega), hhead] at hx
    rw [Nat.zero_add, List.getElem?_eq_getElem (by omega), hlast] at hy
    injection hx with hx'; injection hy with hy'
    subst hx'; subst hy'
    exact ha3_eq
  · intro ys m ⟨hf, _⟩ inF
    have hsh := fact_shape hf
    by_cases hnt : m + 2 ≤ ys.length
    · rcases noCrossing_omega_sq ys m hf hnt with hall_lt | hall_ge
      · have hmap : ys.map h = ys := by
          calc ys.map h = ys.map id := List.map_congr_left fun y hy => by
                have hy' : y < a := hall_lt y hy; simp [h, hy']
            _ = ys := List.map_id _
        rw [hmap]
        exact ⟨hf, fun d hd => (hall_lt d (List.mem_of_getLast? hd)).trans
          (hlt01.trans (hlt12.trans (hlt23.trans hlt34)))⟩
      · obtain ⟨rfl, rfl⟩ := nontrivial_fact_in_omega_sq_add_four_eq hf hnt hall_ge
          (fun y hy => low y (inF y hy))
        have hmap : [a, a + 1, a + 2].map h = [wK, wK + 1, wK + 2] := by
          simp [ha_eq, ha1_eq, ha2_eq]
        rw [hmap]
        exact ⟨fact_omega_mul_succ_triple K, fun d hd => by
          simp at hd; subst hd
          exact hwK_lt.trans (hlt01.trans (hlt12.trans (hlt23.trans hlt34)))⟩
    · have hlen_eq : ys.length = m + 1 := by have := hsh.2.2; omega
      have hinc_map : (ys.map h).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact hsh.1.imp_of_mem fun {x y} hx hy xy => hmono x (inF x hx) y (inF y hy) xy
      refine ⟨fact_of_len_eq_succ hinc_map hsh.2.1 (by simp [hlen_eq]), fun d hd => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
      exact hbound y (inF y hy)

/-- **Second `ω²` triple (diverging from `PureR1.R1 (ω²) (ω² + 3) = false`):**
`SubtleOmega.Fact [ω², ω² + 3, ω² + 4] 1` holds unconditionally in ZFC! -/
theorem fact_omega_sq_triple_3 :
    SubtleOmega.Fact [(ω : O) ^ (2 : O), (ω : O) ^ (2 : O) + 3, (ω : O) ^ (2 : O) + 4] 1 := by
  let a : O := (ω : O) ^ (2 : O)
  refine fact_of_basic (c := a + 4) (by rfl)
    ⟨⟨by simp; norm_num, by omega, by simp⟩,
      refl_omega_sq_pin_three (xs := [a, a + 3]) (l := 1) rfl rfl rfl,
      by omega⟩
    (by rintro ⟨_, h⟩; omega)

/-- **First nontrivial step-2 `Fact` (`l = 2`) at `ω² + 4`:**
`SubtleOmega.Fact [ω², ω² + 1, ω² + 3, ω² + 4] 2` holds unconditionally in ZFC. -/
theorem fact_omega_sq_step2 :
    SubtleOmega.Fact [(ω : O) ^ (2 : O), (ω : O) ^ (2 : O) + 1,
      (ω : O) ^ (2 : O) + 3, (ω : O) ^ (2 : O) + 4] 2 := by
  let a : O := (ω : O) ^ (2 : O)
  refine fact_of_basic (c := a + 4) (by rfl)
    ⟨⟨by simp; norm_num, by omega, by simp⟩,
      refl_omega_sq_pin_three (xs := [a, a + 1, a + 3]) (l := 2) rfl rfl rfl,
      by omega⟩
    (by rintro ⟨hsuit, _⟩; simp at hsuit)

/-- **Sharp `ω²` horizon:** no `b ≥ ω² + 4` satisfies `SubtleOmega.Fact [ω², b, c] 1`. -/
theorem not_fact_omega_sq_ge_four {b c : O} (hb : (ω : O) ^ (2 : O) + 4 ≤ b) :
    ¬ SubtleOmega.Fact [(ω : O) ^ (2 : O), b, c] 1 := by
  classical
  intro hf
  let a : O := (ω : O) ^ (2 : O)
  have hsh := fact_shape hf
  have hbc : b < c := List.pairwise_iff_getElem.mp hsh.1 1 2 (by simp) (by simp) (by omega)
  have hrefl := (fact_unfold (c := c) (by rfl) hf).1.2.1
  have hlt01 : a < a + 1 := lt_add_one a
  have hlt12 : a + 1 < a + 2 := (add_lt_add_iff_left a).mpr (by norm_num : (1 : O) < 2)
  have hlt23 : a + 2 < a + 3 := (add_lt_add_iff_left a).mpr (by norm_num : (2 : O) < 3)
  have hlt34 : a + 3 < a + 4 := (add_lt_add_iff_left a).mpr (by norm_num : (3 : O) < 4)
  have ha4_lt_c : a + 4 < c := hb.trans_lt hbc
  rcases hb.eq_or_lt with rfl | hgt4
  · -- Case `b = a + 4`: `[a, a + 3, a + 4]` maps to `[h a, h (a + 3), a]`, crossing `ω²`.
    let F : Finset O := {a, a + 3, a + 4}
    have hlow : ∀ y ∈ F, y < c := by
      intro y hy
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact (hlt01.trans (hlt12.trans (hlt23.trans hlt34))).trans hbc
      · exact hlt34.trans hbc
      · exact hbc
    obtain ⟨h, hmono, _, hpin, hkeep⟩ := hrefl F hlow
    have hpin4 : h (a + 4) = a := hpin 0 a (a + 4) (by rfl) (by rfl) (by simp [F])
    have hha_lt : h a < a :=
      calc h a < h (a + 4) := hmono a (by simp [F]) (a + 4) (by simp [F])
              (hlt01.trans (hlt12.trans (hlt23.trans hlt34)))
        _ = a := hpin4
    have hbelow : BelowR SubtleOmega.Fact c [a, a + 3, a + 4] 1 :=
      ⟨fact_omega_sq_triple_3, fun d hd => by simp at hd; subst hd; exact hbc⟩
    have hmapped : SubtleOmega.Fact ([a, a + 3, a + 4].map h) 1 :=
      (hkeep [a, a + 3, a + 4] 1 hbelow (fun y hy => by simp [F] at hy ⊢; exact hy)).1
    rcases noCrossing_omega_sq _ 1 hmapped (by simp) with hall_lt | hall_ge
    · have h4lt : h (a + 4) < a := hall_lt (h (a + 4)) (by simp)
      rw [hpin4] at h4lt
      exact lt_irrefl a h4lt
    · exact (not_lt_of_ge (hall_ge (h a) (by simp))) hha_lt
  · -- Case `a + 4 < b`: both `[a, a + 1, a + 2]` and `[a, a + 3, a + 4]` map below `ω²`
    -- with the SAME head `h a < ω²` and DISTINCT middle entries `h (a + 1) < h (a + 3)`.
    let F : Finset O := {a, a + 1, a + 2, a + 3, a + 4, b}
    have hlow : ∀ y ∈ F, y < c := by
      intro y hy
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hlt01.trans (hlt12.trans (hlt23.trans hlt34))).trans ha4_lt_c
      · exact (hlt12.trans (hlt23.trans hlt34)).trans ha4_lt_c
      · exact (hlt23.trans hlt34).trans ha4_lt_c
      · exact hlt34.trans ha4_lt_c
      · exact ha4_lt_c
      · exact hbc
    obtain ⟨h, hmono, _, hpin, hkeep⟩ := hrefl F hlow
    have hpinb : h b = a := hpin 0 a b (by rfl) (by rfl) (by simp [F])
    have hha_lt : h a < a :=
      calc h a < h b := hmono a (by simp [F]) b (by simp [F])
              ((hlt01.trans (hlt12.trans (hlt23.trans hlt34))).trans hgt4)
        _ = a := hpinb
    have hbelow1 : BelowR SubtleOmega.Fact c [a, a + 1, a + 2] 1 :=
      ⟨fact_omega_sq_triple_1, fun d hd => by
        simp at hd; subst hd; exact (hlt23.trans hlt34).trans ha4_lt_c⟩
    have hbelow3 : BelowR SubtleOmega.Fact c [a, a + 3, a + 4] 1 :=
      ⟨fact_omega_sq_triple_3, fun d hd => by simp at hd; subst hd; exact ha4_lt_c⟩
    have hm1 : SubtleOmega.Fact [h a, h (a + 1), h (a + 2)] 1 :=
      (hkeep [a, a + 1, a + 2] 1 hbelow1 (fun y hy => by simp [F] at hy ⊢; tauto)).1
    have hm3 : SubtleOmega.Fact [h a, h (a + 3), h (a + 4)] 1 :=
      (hkeep [a, a + 3, a + 4] 1 hbelow3 (fun y hy => by simp [F] at hy ⊢; tauto)).1
    obtain ⟨k1, _, heq1⟩ := nontrivial_fact_lt_omega_sq_eq hm1 (by simp) (by simpa using hha_lt)
    obtain ⟨k3, _, heq3⟩ := nontrivial_fact_lt_omega_sq_eq hm3 (by simp) (by simpa using hha_lt)
    injection heq1 with h1_0 htl1
    injection htl1 with h1_1 _
    injection heq3 with h3_0 htl3
    injection htl3 with h3_1 _
    have hk_eq : (ω : O) * ((k1 + 1 : ℕ) : O) = (ω : O) * ((k3 + 1 : ℕ) : O) := h1_0.symm.trans h3_0
    have hm_eq : h (a + 1) = h (a + 3) := by rw [h1_1, h3_1, hk_eq]
    exact (hmono (a + 1) (by simp [F]) (a + 3) (by simp [F]) (hlt12.trans hlt23)).ne hm_eq

end OmegaSqBoundary

/-! ### 5. General No-Crossing + Pinning `Covers` Transfer Theorem and Unconditional ZFC `Covers (ω²) S_I` -/

section CoversTransfer

/-- `γ` is lower-pinned inside `α` if some finite witness set `W ⊂ α` containing `γ` forces
`γ ≤ h γ` for every unparameterized signed `Copy 0 W h`. -/
def LowerPinnedI (γ α : O) : Prop :=
  ∃ W : Finset O, (∀ p ∈ W, p < α) ∧ γ ∈ W ∧ ∀ h : O → O, Copy 0 W h → γ ≤ h γ

/-- **General No-Crossing + Pinning `Covers` Transfer Theorem at `S_I = ImageCore.next 0`:**
If `α ≤ S_I` has `NoCrossing α` and cofinally many `γ < α` with `NoCrossing γ` and
`LowerPinnedI γ α`, then `Covers α S_I` holds unconditionally in ZFC. -/
theorem covers_stageOneI_of_noCrossing_cofinal_pinned {α : O}
    (hle : α ≤ ImageCore.next (0 : O))
    (hnc : NoCrossing α)
    (hcof : ∀ β < α, ∃ γ, β < γ ∧ γ < α ∧ NoCrossing γ ∧ LowerPinnedI γ α) :
    Covers α (ImageCore.next (0 : O)) := by
  classical
  have hc0 : (Set.Iio (0 : O)).Countable := by
    have : Set.Iio (0 : O) = ∅ := by ext x; simp
    rw [this]; exact Set.countable_empty
  have hcov0 : Covers (0 : O) (ImageCore.next (0 : O)) := (next_spec reg_ordinal hc0).2.1
  intro F
  let Flo := F.filter (· < α)
  by_cases hα0 : α = 0
  · subst hα0; exact hcov0 F
  · have hαpos : (0 : O) < α := lt_of_le_of_ne zero_le (Ne.symm hα0)
    have hbound' : ∃ γ < α, (∀ p ∈ Flo, p < γ) ∧ NoCrossing γ ∧ LowerPinnedI γ α := by
      rcases Flo.eq_empty_or_nonempty with hemp | hne
      · obtain ⟨γ, _, hγα, hncγ, hpinγ⟩ := hcof 0 hαpos
        exact ⟨γ, hγα, by simp [hemp], hncγ, hpinγ⟩
      · let m := Flo.max' hne
        have hm_lt : m < α := (Finset.mem_filter.mp (Finset.max'_mem Flo hne)).2
        obtain ⟨γ, hmγ, hγα, hncγ, hpinγ⟩ := hcof m hm_lt
        exact ⟨γ, hγα, fun p hp => (Finset.le_max' Flo p hp).trans_lt hmγ, hncγ, hpinγ⟩
    obtain ⟨γ, hγα, hFlo_lt, hncγ, W, hW_lt, hγW, hpinγ⟩ := hbound'
    let G : Finset O := F ∪ W
    obtain ⟨g, cg, hglt⟩ := hcov0 G
    have cgW : Copy 0 W g :=
      ⟨fun p hp q hq pq => cg.1 p (Finset.mem_union_right _ hp) q (Finset.mem_union_right _ hq) pq,
       fun p _ hp0 => absurd hp0 (not_lt_of_ge zero_le),
       fun ys l sub => cg.2.2 ys l fun y hy => Finset.mem_union_right _ (sub y hy)⟩
    have hγ_le_g : γ ≤ g γ := hpinγ g cgW
    let h : O → O := fun p => if p < α then p else g p
    have hmono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q := by
      intro p hp q hq pq
      by_cases hpα : p < α <;> by_cases hqα : q < α
      · simp only [h, if_pos hpα, if_pos hqα]; exact pq
      · simp only [h, if_pos hpα, if_neg hqα]
        have hpγ : p < γ := hFlo_lt p (Finset.mem_filter.mpr ⟨hp, hpα⟩)
        have hγq : γ < q := hγα.trans_le (not_lt.mp hqα)
        have hgγq : g γ < g q :=
          cg.1 γ (Finset.mem_union_right _ hγW) q (Finset.mem_union_left _ hq) hγq
        exact (hpγ.trans_le hγ_le_g).trans hgγq
      · exact absurd (pq.trans hqα) hpα
      · simp only [h, if_neg hpα, if_neg hqα]
        exact cg.1 p (Finset.mem_union_left _ hp) q (Finset.mem_union_left _ hq) pq
    refine ⟨h, ⟨hmono, fun p _ hpα => by simp [h, if_pos hpα], ?_⟩, ?_⟩
    · intro ys l inF
      by_cases hall_ge : ∀ y ∈ ys, α ≤ y
      · have hmap : ys.map h = ys.map g := List.map_congr_left fun y hy => by
          simp [h, if_neg (not_lt.mpr (hall_ge y hy))]
        rw [hmap]
        exact cg.2.2 ys l fun y hy => Finset.mem_union_left _ (inF y hy)
      · by_cases hall_lt : ∀ y ∈ ys, y < α
        · have hmap : ys.map h = ys := by
            calc ys.map h = ys.map id := List.map_congr_left fun y hy => by simp [h, if_pos (hall_lt y hy)]
              _ = ys := List.map_id _
          rw [hmap]
        · -- Mixed list straddling α!
          push Not at hall_ge hall_lt
          obtain ⟨y_lo, hy_lo, hy_lo_lt⟩ := hall_ge
          obtain ⟨y_hi, hy_hi, hy_hi_ge⟩ := hall_lt
          by_cases hnt : l + 2 ≤ ys.length
          · constructor
            · intro hf
              rcases hnc ys l hf hnt with h1 | h2
              · exact absurd (h1 y_hi hy_hi) (not_lt.mpr hy_hi_ge)
              · exact absurd (h2 y_lo hy_lo) (not_le.mpr hy_lo_lt)
            · intro hf_map
              -- ys.map h straddles γ!
              have hlo_img : h y_lo < γ := by
                simp only [h, if_pos hy_lo_lt]
                exact hFlo_lt y_lo (Finset.mem_filter.mpr ⟨inF y_lo hy_lo, hy_lo_lt⟩)
              have hhi_img : γ ≤ h y_hi := by
                simp only [h, if_neg (not_lt.mpr hy_hi_ge)]
                have hγ_lt : γ < y_hi := hγα.trans_le hy_hi_ge
                exact hγ_le_g.trans (cg.1 γ (Finset.mem_union_right _ hγW) y_hi
                  (Finset.mem_union_left _ (inF y_hi hy_hi)) hγ_lt).le
              rcases hncγ (ys.map h) l hf_map (by simpa using hnt) with h1 | h2
              · exact absurd (h1 (h y_hi) (List.mem_map_of_mem hy_hi)) (not_lt.mpr hhi_img)
              · exact absurd (h2 (h y_lo) (List.mem_map_of_mem hy_lo)) (not_le.mpr hlo_img)
          · -- Length ≤ l + 1: trivial Fact on both sides iff strictly increasing and 0 < l < length
            constructor
            · intro hf
              have hsh := fact_shape hf
              have hlen_eq : ys.length = l + 1 := by have := hsh.2.2; omega
              have hinc_map : (ys.map h).Pairwise (· < ·) := by
                rw [List.pairwise_map]
                exact hsh.1.imp_of_mem fun {x y} hx hy xy => hmono x (inF x hx) y (inF y hy) xy
              exact fact_of_len_eq_succ hinc_map hsh.2.1 (by simp [hlen_eq])
            · intro hf_map
              have hsh := fact_shape hf_map
              have hlen_eq : ys.length = l + 1 := by have := hsh.2.2; simp at this; omega
              have hinc : ys.Pairwise (· < ·) := by
                have hpw := List.pairwise_map.mp hsh.1
                exact hpw.imp_of_mem fun {x y} hx hy hxy => by
                  by_contra hge'
                  rcases (not_lt.mp hge').eq_or_lt with rfl | hyx
                  · exact lt_irrefl _ hxy
                  · exact lt_asymm hxy (hmono y (inF y hy) x (inF x hx) hyx)
              exact fact_of_len_eq_succ hinc hsh.2.1 hlen_eq
    · intro p hp
      by_cases hpα : p < α
      · simp only [h, if_pos hpα]; exact hpα.trans_le hle
      · simp only [h, if_neg hpα]; exact hglt p (Finset.mem_union_left _ hp)

/-- Every `ω * (k + 1)` is `LowerPinnedI` inside `ω²`, witnessed by the `k + 1` disjoint triples
`[ω * (j + 1), ω * (j + 1) + 1, ω * (j + 1) + 2]` (`0 ≤ j ≤ k`). -/
theorem lowerPinnedI_omega_mul_succ (k : ℕ) :
    LowerPinnedI ((ω : O) * ((k + 1 : ℕ) : O)) ((ω : O) ^ (2 : O)) := by
  classical
  let W : Finset O := (Finset.range (k + 1)).biUnion fun j =>
    {(ω : O) * ((j + 1 : ℕ) : O), (ω : O) * ((j + 1 : ℕ) : O) + 1,
      (ω : O) * ((j + 1 : ℕ) : O) + 2}
  have hmem (j : ℕ) (hj : j ≤ k) :
      (ω : O) * ((j + 1 : ℕ) : O) ∈ W ∧
      (ω : O) * ((j + 1 : ℕ) : O) + 1 ∈ W ∧
      (ω : O) * ((j + 1 : ℕ) : O) + 2 ∈ W := by
    have hjr : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    refine ⟨Finset.mem_biUnion.mpr ⟨j, hjr, by simp⟩,
      Finset.mem_biUnion.mpr ⟨j, hjr, by simp⟩,
      Finset.mem_biUnion.mpr ⟨j, hjr, by simp⟩⟩
  refine ⟨W, ?_, (hmem k le_rfl).1, ?_⟩
  · intro p hp
    obtain ⟨j, _, hjp⟩ := Finset.mem_biUnion.mp hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hjp
    have h2lt : (ω : O) * ((j + 1 : ℕ) : O) + 2 < (ω : O) ^ (2 : O) := by
      have h1 : (ω : O) * ((j + 1 : ℕ) : O) + ((2 : ℕ) : O) < (ω : O) * ((j + 1 + 1 : ℕ) : O) :=
        omega_mul_add_nat_lt_succ (j + 1) 2
      exact (by simpa using h1 : (ω : O) * ((j + 1 : ℕ) : O) + 2 <
        (ω : O) * ((j + 1 + 1 : ℕ) : O)).trans (omega_mul_lt_omega_sq (j + 1 + 1))
    rcases hjp with rfl | rfl | rfl
    · exact omega_mul_lt_omega_sq (j + 1)
    · exact ((add_lt_add_iff_left _).mpr (by norm_num : (1 : O) < 2)).trans h2lt
    · exact h2lt
  · intro h ch
    have hge : ∀ j ≤ k, (ω : O) * ((j + 1 : ℕ) : O) ≤ h ((ω : O) * ((j + 1 : ℕ) : O)) := by
      intro j
      induction j with
      | zero =>
        intro hj
        have htri : SubtleOmega.Fact
            ([(ω : O) * ((0 + 1 : ℕ) : O), (ω : O) * ((0 + 1 : ℕ) : O) + 1,
              (ω : O) * ((0 + 1 : ℕ) : O) + 2].map h) 1 :=
          (ch.2.2 [(ω : O) * ((0 + 1 : ℕ) : O), (ω : O) * ((0 + 1 : ℕ) : O) + 1,
              (ω : O) * ((0 + 1 : ℕ) : O) + 2] 1 (fun y hy => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl
            · exact (hmem 0 hj).1
            · exact (hmem 0 hj).2.1
            · exact (hmem 0 hj).2.2)).mp (fact_omega_mul_succ_triple 0)
        have hlim := fact_head_isSuccLimit_of_nontrivial htri (by simp)
        simpa using omega0_le_of_isSuccLimit hlim
      | succ j ih =>
        intro hj
        have hj_le : j ≤ k := by omega
        have hprev := ih hj_le
        have htri : SubtleOmega.Fact
            ([(ω : O) * ((j + 1 + 1 : ℕ) : O), (ω : O) * ((j + 1 + 1 : ℕ) : O) + 1,
              (ω : O) * ((j + 1 + 1 : ℕ) : O) + 2].map h) 1 :=
          (ch.2.2 [(ω : O) * ((j + 1 + 1 : ℕ) : O), (ω : O) * ((j + 1 + 1 : ℕ) : O) + 1,
              (ω : O) * ((j + 1 + 1 : ℕ) : O) + 2] 1 (fun y hy => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl
            · exact (hmem (j + 1) hj).1
            · exact (hmem (j + 1) hj).2.1
            · exact (hmem (j + 1) hj).2.2)).mp (fact_omega_mul_succ_triple (j + 1))
        have hlim : Order.IsSuccLimit (h ((ω : O) * ((j + 1 + 1 : ℕ) : O))) := by
          simpa using fact_head_isSuccLimit_of_nontrivial htri (by simp)
        have hlt_prev : (ω : O) * ((j + 1 : ℕ) : O) < h ((ω : O) * ((j + 1 + 1 : ℕ) : O)) := by
          have h1 : (ω : O) * ((j + 1 : ℕ) : O) < (ω : O) * ((j + 1 + 1 : ℕ) : O) :=
            (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono
              (by exact_mod_cast (by omega : j + 1 < j + 1 + 1))
          exact hprev.trans_lt (ch.1 _ (hmem j hj_le).1 _ (hmem (j + 1) hj).1 h1)
        by_contra hlt
        exact no_isSuccLimit_between_omega_mul (j + 1) hlt_prev (not_le.mp hlt) hlim
    exact hge k le_rfl

/-- **Unconditional ZFC lower bound `ω² + 4 < S_I`** on `Ordinal.{0}`. -/
theorem omega_sq_add_four_lt_stageOneI :
    (ω : O) ^ (2 : O) + 4 < ImageCore.next (0 : O) := by
  classical
  have hc0 : (Set.Iio (0 : O)).Countable := by
    have : Set.Iio (0 : O) = ∅ := by ext x; simp
    rw [this]; exact Set.countable_empty
  have hcov0 : Covers (0 : O) (ImageCore.next (0 : O)) := (next_spec reg_ordinal hc0).2.1
  let a : O := (ω : O) ^ (2 : O)
  let F : Finset O := {a, a + 1, a + 2, a + 3, a + 4}
  obtain ⟨h, ch, hlt⟩ := hcov0 F
  have hlt01 : a < a + 1 := lt_add_one a
  have hlt12 : a + 1 < a + 2 := (add_lt_add_iff_left a).mpr (by norm_num : (1 : O) < 2)
  have hlt23 : a + 2 < a + 3 := (add_lt_add_iff_left a).mpr (by norm_num : (2 : O) < 3)
  have hlt34 : a + 3 < a + 4 := (add_lt_add_iff_left a).mpr (by norm_num : (3 : O) < 4)
  have hge_a : a ≤ h a := by
    by_contra hlt_a
    have hha_lt : h a < a := not_le.mp hlt_a
    have hm1 : SubtleOmega.Fact [h a, h (a + 1), h (a + 2)] 1 :=
      (ch.2.2 [a, a + 1, a + 2] 1 (fun y hy => by simp [F] at hy ⊢; tauto)).mp fact_omega_sq_triple_1
    have hm3 : SubtleOmega.Fact [h a, h (a + 3), h (a + 4)] 1 :=
      (ch.2.2 [a, a + 3, a + 4] 1 (fun y hy => by simp [F] at hy ⊢; tauto)).mp fact_omega_sq_triple_3
    obtain ⟨k1, _, heq1⟩ := nontrivial_fact_lt_omega_sq_eq hm1 (by simp) (by simpa using hha_lt)
    obtain ⟨k3, _, heq3⟩ := nontrivial_fact_lt_omega_sq_eq hm3 (by simp) (by simpa using hha_lt)
    injection heq1 with h1_0 htl1
    injection htl1 with h1_1 _
    injection heq3 with h3_0 htl3
    injection htl3 with h3_1 _
    have hk_eq : (ω : O) * ((k1 + 1 : ℕ) : O) = (ω : O) * ((k3 + 1 : ℕ) : O) := h1_0.symm.trans h3_0
    have hm_eq : h (a + 1) = h (a + 3) := by rw [h1_1, h3_1, hk_eq]
    exact (ch.1 (a + 1) (by simp [F]) (a + 3) (by simp [F]) (hlt12.trans hlt23)).ne hm_eq
  have hge1 : a + 1 ≤ h (a + 1) := by
    simpa [Order.succ_eq_add_one] using
      Order.succ_le_of_lt (hge_a.trans_lt (ch.1 a (by simp [F]) (a + 1) (by simp [F]) hlt01))
  have hge2 : a + 2 ≤ h (a + 2) := by
    have hsucc : Order.succ (a + 1) = a + 2 := by rw [Order.succ_eq_add_one, add_assoc]; norm_num
    have hle := Order.succ_le_of_lt (hge1.trans_lt (ch.1 (a + 1) (by simp [F]) (a + 2) (by simp [F]) hlt12))
    rwa [hsucc] at hle
  have hge3 : a + 3 ≤ h (a + 3) := by
    have hsucc : Order.succ (a + 2) = a + 3 := by rw [Order.succ_eq_add_one, add_assoc]; norm_num
    have hle := Order.succ_le_of_lt (hge2.trans_lt (ch.1 (a + 2) (by simp [F]) (a + 3) (by simp [F]) hlt23))
    rwa [hsucc] at hle
  have hge4 : a + 4 ≤ h (a + 4) := by
    have hsucc : Order.succ (a + 3) = a + 4 := by rw [Order.succ_eq_add_one, add_assoc]; norm_num
    have hle := Order.succ_le_of_lt (hge3.trans_lt (ch.1 (a + 3) (by simp [F]) (a + 4) (by simp [F]) hlt34))
    rwa [hsucc] at hle
  exact hge4.trans_lt (hlt (a + 4) (by simp [F]))

/-- **Unconditional ZFC `Covers (ω²) S_I`** on `Ordinal.{0}`! -/
theorem covers_omega_sq_stageOneI :
    Covers ((ω : O) ^ (2 : O)) (ImageCore.next (0 : O)) := by
  have hle : (ω : O) ^ (2 : O) ≤ ImageCore.next (0 : O) :=
    (le_self_add : (ω : O) ^ (2 : O) ≤ (ω : O) ^ (2 : O) + 4).trans
      omega_sq_add_four_lt_stageOneI.le
  refine covers_stageOneI_of_noCrossing_cofinal_pinned hle noCrossing_omega_sq ?_
  intro β hβ
  obtain ⟨k, hk⟩ := lt_omega_sq_exists_mul hβ
  refine ⟨(ω : O) * ((k + 1 : ℕ) : O),
    hk.trans ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono
      (by exact_mod_cast Nat.lt_succ_self k)),
    omega_mul_lt_omega_sq (k + 1),
    noCrossing_omega_mul_succ k,
    lowerPinnedI_omega_mul_succ k⟩

/-- **Constant stage-1 `next` below `ω²`:** `∀ p ≤ ω², ImageCore.next p = S_I` unconditionally in ZFC. -/
theorem next_eq_stageOneI_of_le_omega_sq {p : O} (hp : p ≤ (ω : O) ^ (2 : O)) :
    ImageCore.next p = ImageCore.next (0 : O) := by
  have hc0 : (Set.Iio (0 : O)).Countable := by
    have : Set.Iio (0 : O) = ∅ := by ext x; simp
    rw [this]; exact Set.countable_empty
  have hle_p : p ≤ ImageCore.next (0 : O) :=
    hp.trans ((le_self_add : (ω : O) ^ (2 : O) ≤ (ω : O) ^ (2 : O) + 4).trans
      omega_sq_add_four_lt_stageOneI.le)
  have hcp : (Set.Iio p).Countable :=
    (next_spec reg_ordinal hc0).2.2.1.mono fun y hy =>
      lt_of_lt_of_le (Set.mem_Iio.mp hy) hle_p
  have h1 : ImageCore.next p ≤ ImageCore.next (0 : O) :=
    (next_spec reg_ordinal hcp).2.2.2 (ImageCore.next (0 : O)) hle_p
      (Covers.mono_left covers_omega_sq_stageOneI hp)
  have h2 : ImageCore.next (0 : O) ≤ ImageCore.next p :=
    (next_spec reg_ordinal hc0).2.2.2 (ImageCore.next p) zero_le
      (Covers.mono_left (next_spec reg_ordinal hcp).2.1 zero_le)
  exact le_antisymm h1 h2

/-- **Sharpened Least Failing Successor-Threshold on `I`:** if `S_I < C_I` (i.e. `¬ Covers S_I S_I`),
then there is a threshold `q` with `ω² ≤ q < S_I`, `Covers q S_I`, and `¬ Covers (q + 1) S_I`. -/
theorem exists_omega_sq_le_failing_threshold_of_not_covers_stageOneI
    (hfail : ¬ Covers (ImageCore.next (0 : O)) (ImageCore.next (0 : O))) :
    ∃ q : O, (ω : O) ^ (2 : O) ≤ q ∧ q < ImageCore.next (0 : O) ∧
      Covers q (ImageCore.next (0 : O)) ∧ ¬ Covers (q + 1) (ImageCore.next (0 : O)) := by
  classical
  set s := ImageCore.next (0 : O)
  let Bad : Set O := {p | ¬ Covers p s}
  have hne : Bad.Nonempty := ⟨s, hfail⟩
  let pstar := wellFounded_lt.min Bad hne
  have hpstar_bad : ¬ Covers pstar s := wellFounded_lt.min_mem Bad hne
  have hpstar_le : pstar ≤ s := not_lt.mp (wellFounded_lt.not_lt_min Bad hfail)
  have hbelow_good : ∀ p < pstar, Covers p s := fun p hp =>
    by_contra fun hbad => wellFounded_lt.not_lt_min Bad hbad hp
  -- pstar cannot be a limit ordinal (Covers is continuous at limits), nor 0, nor ≤ ω²
  have hnot_lim : ¬ Order.IsSuccLimit pstar := by
    intro hlim
    apply hpstar_bad
    intro F
    let Flo := F.filter (· < pstar)
    have hex : ∃ a < pstar, ∀ p ∈ F, p < pstar → p < a := by
      rcases Flo.eq_empty_or_nonempty with hemp | hneF
      · obtain ⟨a, ha⟩ : ∃ a, a < pstar := ⟨0, Ordinal.omega0_pos.trans_le (omega0_le_of_isSuccLimit hlim)⟩
        exact ⟨a, ha, fun p hp hlt => by
          have : p ∈ Flo := Finset.mem_filter.mpr ⟨hp, hlt⟩
          rw [hemp] at this; exact (Finset.notMem_empty p this).elim⟩
      · let m := Flo.max' hneF
        have hm : m < pstar := (Finset.mem_filter.mp (Finset.max'_mem Flo hneF)).2
        have hms : Order.succ m < pstar := hlim.succ_lt hm
        exact ⟨Order.succ m, hms, fun p hp hlt =>
          (Finset.le_max' Flo p (Finset.mem_filter.mpr ⟨hp, hlt⟩)).trans_lt (Order.lt_succ m)⟩
    obtain ⟨a, hap, haF⟩ := hex
    obtain ⟨h, ch, hlt⟩ := hbelow_good a hap F
    exact ⟨h, ⟨ch.1, fun p hp hlt' => ch.2.1 p hp (haF p hp hlt'), ch.2.2⟩, hlt⟩
  have hgt_sq : (ω : O) ^ (2 : O) < pstar := by
    by_contra hle'
    exact hpstar_bad (Covers.mono_left covers_omega_sq_stageOneI (not_lt.mp hle'))
  have hpos : (0 : O) < pstar :=
    (Ordinal.opow_pos (2 : O) Ordinal.omega0_pos).trans hgt_sq
  have hpred : ∃ q, Order.succ q = pstar := by
    have hnotmin : ¬ IsMin pstar := fun hm => (not_lt_of_ge (hm zero_le)) hpos
    by_contra hnopred
    exact hnot_lim ⟨hnotmin, fun b hb => hnopred ⟨b, hb.succ_eq⟩⟩
  obtain ⟨q, hq_succ⟩ := hpred
  have hq : q + 1 = pstar := by rwa [Order.succ_eq_add_one] at hq_succ
  have hq_lt_pstar : q < pstar := hq ▸ lt_add_one q
  refine ⟨q, ?_, hq_lt_pstar.trans_le hpstar_le, hbelow_good q hq_lt_pstar, hq.symm ▸ hpstar_bad⟩
  have hsucc_le : Order.succ ((ω : O) ^ (2 : O)) ≤ Order.succ q :=
    hq_succ.symm ▸ Order.succ_le_of_lt hgt_sq
  exact Order.succ_le_succ_iff.mp hsucc_le

end CoversTransfer

/-! ### 6. `R1Calculator` kernel checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oFour : ONote := ONote.oadd ONote.zero 4 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaSq : ONote := ONote.oadd oTwo 1 ONote.zero
private def oOmegaSqAdd1 : ONote := ONote.oadd oTwo 1 oOne
private def oOmegaSqAdd2 : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaSqAdd3 : ONote := ONote.oadd oTwo 1 oThree
private def oOmegaSqAdd4 : ONote := ONote.oadd oTwo 1 oFour

/-- Kernel-verified `R1Calculator` checks corroborating the parity divergence at `ω²`:
- `endpoint ω = ω + 1`, `endpoint (ω²) = ω² + 2`,
- `intervalCheck (ω²) (ω² + 2) = true` (whereas `¬ SubtleOmega.Fact [ω², ω² + 2, ω² + 3] 1`),
- `intervalCheck (ω²) (ω² + 3) = false` (whereas `SubtleOmega.Fact [ω², ω² + 3, ω² + 4] 1`),
- `intervalCheck (ω²) (ω² + 4) = false` (matching `¬ SubtleOmega.Fact [ω², ω² + 4, c] 1`). -/
theorem r1check_omega_sq_parity_divergence :
    endpoint oOmega = oOmegaAdd1 ∧
    endpoint oOmegaSq = oOmegaSqAdd2 ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqAdd2, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqAdd3, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqAdd4, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreOmegaSqCovers

#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.fact_of_len_eq_succ
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.fact_head_isSuccLimit_of_nontrivial
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.fact_omega_le_of_nontrivial
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.fact_omega_mul_succ_triple
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.nontrivial_fact_lt_omega_sq_eq
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.noCrossing_omega_mul_succ
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.noCrossing_omega_sq
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.fact_omega_sq_triple_1
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.not_fact_omega_sq_triple_2
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.not_fact_omega_sq_triple_1_gap
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.fact_omega_sq_triple_3
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.fact_omega_sq_step2
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.not_fact_omega_sq_ge_four
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.covers_stageOneI_of_noCrossing_cofinal_pinned
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.lowerPinnedI_omega_mul_succ
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.omega_sq_add_four_lt_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.covers_omega_sq_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.next_eq_stageOneI_of_le_omega_sq
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.exists_omega_sq_le_failing_threshold_of_not_covers_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreOmegaSqCovers.r1check_omega_sq_parity_divergence
