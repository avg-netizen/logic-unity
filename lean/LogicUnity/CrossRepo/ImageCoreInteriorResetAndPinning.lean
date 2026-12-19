import LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation
import LogicUnity.CrossRepo.ImageCoreSignedRestart
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`I`-Side): Iterated `covBy`-Shift Pinning,
# Sharp Interior-Only Successor Reset Reduction, and Exact Cofinal-Top Closure
# on Sliding Branches

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side:
`S_I = C_I` / `Covers S_I S_I` and `S_I^+ = C_I^+` / `PosCovers S_I^+ S_I^+`)
unconditionally in ZFC (no normal measure, no large-cardinal hypotheses) on arbitrary
well-orders `[LinearOrder Ω] [WellFoundedLT Ω]`.

## Main results

1. **Iterated `covBy`-shift propagation and `covBy`-chain pinning (`SubtleOmega.Fact`):**
   - `not_covBy_head_of_fact`: no nontrivial `Fact zs l` (`l + 2 ≤ zs.length`) starts at a
     successor (`r ⋖ zs[0]`).
   - `covBy_shift_of_fact` & `covBy_iter_shift_of_fact`: for any `Fact zs l` and any `k : ℕ`
     with `i + k * l + 2 < zs.length`, `zs[i] ⋖ zs[i + 1] → zs[i + k * l] ⋖ zs[i + 1 + k * l]`.
   - `fact_covBy_chain_pins_upper`: if `r ⋖ q` appears as `zs[i] = r, zs[i + 1] = q` strictly
     below the top of a `Fact zs l` with `zs[i - k * l] ⋖ zs[i - k * l + 1]` (`1 ≤ k`), then
     every `PosCopy q F f` (with `zs ⊆ F`) satisfies `f q = q`.
   - `posCovers_succ_of_covBy_chain` & `covers_succ_of_covBy_chain`: any such `covBy`-chain
     immediately lifts `PosCovers q B → PosCovers p B` and `Covers q B → Covers p B` (`q ⋖ p`).
   - `not_covBy_chain_at_failing_pos_threshold` & `not_covBy_chain_at_failing_signed_threshold`:
     contrapositive exclusion at any failing successor threshold `r ⋖ q ⋖ p`.

2. **Sharp interior-only successor reset reduction (`resetAt`):**
   - `map_resetAt_eq_self_of_le`: `resetAt q f` is literally the identity on every `ys ⊆ F`
     with `∀ y ∈ ys, y ≤ q` (in particular every `Fact` whose top is `q`).
   - `resetAt_strictMono_fix_bound`: order-preservation, `< p`-fixing, and `< B`-bounding of
     `resetAt q f` at `q ⋖ p`.
   - `succInsert_pos_iff_interior_reset` & `succInsert_signed_iff_interior_reset`: exact (`↔`)
     characterizations of `PosCovers p B` and `Covers p B` at `r ⋖ q ⋖ p` (`q < B`) strictly
     in terms of `resetAt q f` preserving (resp. preserving and reflecting) **strictly interior**
     nontrivial `Fact`s (`IsInteriorFactAt q ys l`: `l + 2 ≤ ys.length`, `q ∈ ys`, with elements
     strictly below and strictly above `q`).

3. **General cofinal-top closure and exact sliding-branch characterizations:**
   - `fact_of_cofinal_tops`: for any `xs, d, l` with `Shape (xs ++ [d]) l` and
     `¬ Suitable (xs ++ [d]) l`, if `{u < d | Fact (xs ++ [u]) l}` is cofinal in `d`, then
     `Fact (xs ++ [d]) l`.
   - `fact_top_iff_cofinal_of_slideDown`: exact (`↔`) cofinality characterization of every
     non-suitable `Fact (xs ++ [q]) l` on the downward-sliding branch `SlideDownPos q`.
   - `signed_copy_Iic_below_of_slideDown` & `fact_triple_top_iff_cofinal_of_slideDown`: signed
     `Iic q` copying below `q` and exact triple characterization under `SlideDownSigned q`.
   - `exists_fact_tail_cofinal_of_slideUpper`, `fact_top_at_trap_of_mem_interval`, and
     `not_noCrossingW_trap_of_mem_interval`: arbitrary tail-shift cofinality and trap-extension
     on the upper-sliding branch `SlideUpperPos q d`.

4. **`R1Calculator` kernel checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
open LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation
open LogicUnity.CrossRepo.ImageCoreSignedRestart

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact
local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape

/-! ### 1. Iterated `covBy`-Shift Propagation and `covBy`-Chain Upper Pinning -/

section CovByChainPinning

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- No nontrivial `SubtleOmega.Fact zs l` (`l + 2 ≤ zs.length`) can start at a successor
(`r ⋖ zs[0]`). -/
theorem not_covBy_head_of_fact {zs : List Ω} {l : ℕ} (hf : Fct zs l)
    (hlen : l + 2 ≤ zs.length) (r : Ω) : ¬ (r ⋖ zs[0]'(by omega)) := by
  intro hcov
  have hsh := fact_shape hf
  have hpw : zs.Pairwise (· < ·) := hsh.1
  have hlpos : 0 < l := hsh.2.1
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  let top : Ω := zs.getLast hne
  have htop : zs.getLast? = some top := List.getLast?_eq_some_getLast hne
  have hrefl := (fact_unfold htop hf).1.2.1
  have h0_lt_l : zs[0]'(by omega) < zs[l]'(by omega) :=
    List.pairwise_iff_getElem.mp hpw 0 l (by omega) (by omega) hlpos
  have hl_lt_top : zs[l]'(by omega) < top := by
    change zs[l]'(by omega) < zs.getLast hne
    rw [List.getLast_eq_getElem hne]
    exact List.pairwise_iff_getElem.mp hpw l (zs.length - 1) (by omega) (by omega) (by omega)
  have h0_lt_top : zs[0]'(by omega) < top := h0_lt_l.trans hl_lt_top
  have hr_lt_top : r < top := hcov.lt.trans h0_lt_top
  let F : Finset Ω := {r, zs[0]'(by omega), zs[l]'(by omega)}
  have hF_lt : ∀ y ∈ F, y < top := by
    intro y hy
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hr_lt_top
    · exact h0_lt_top
    · exact hl_lt_top
  obtain ⟨h, hmono, hfix, hpin, -⟩ := hrefl F hF_lt
  have hr_mem : r ∈ F := by simp [F]
  have h0_mem : zs[0]'(by omega) ∈ F := by simp [F]
  have hl_mem : zs[l]'(by omega) ∈ F := by simp [F]
  have hfix_r : h r = r := by
    apply hfix r hr_mem
    intro z hz
    have hz' : z ∈ zs := List.dropLast_subset zs hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz'
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hcov.lt
    · exact hcov.lt.trans (List.pairwise_iff_getElem.mp hpw 0 j (by omega) hj hjpos)
  have hpin_l : h (zs[l]'(by omega)) = zs[0]'(by omega) := by
    have hdl_len : zs.dropLast.length = zs.length - 1 := List.length_dropLast
    have ha : zs.dropLast[0]? = some (zs[0]'(by omega)) := by
      rw [List.getElem?_eq_getElem (by omega), List.getElem_dropLast (by omega)]
    have hb : zs.dropLast[0 + l]? = some (zs[l]'(by omega)) := by
      rw [Nat.zero_add, List.getElem?_eq_getElem (by omega), List.getElem_dropLast (by omega)]
    exact hpin 0 (zs[0]'(by omega)) (zs[l]'(by omega)) ha hb hl_mem
  have h1 : r < h (zs[0]'(by omega)) := by
    rw [← hfix_r]
    exact hmono r hr_mem (zs[0]'(by omega)) h0_mem hcov.lt
  have h2 : h (zs[0]'(by omega)) < zs[0]'(by omega) :=
    lt_of_lt_of_eq (hmono (zs[0]'(by omega)) h0_mem (zs[l]'(by omega)) hl_mem h0_lt_l) hpin_l
  exact hcov.2 h1 h2

/-- One-step `covBy`-shift propagation inside `SubtleOmega.Fact`:
if `zs[i] ⋖ zs[i + 1]` and `i + l + 2 < zs.length`, then `zs[i + l] ⋖ zs[i + 1 + l]`. -/
theorem covBy_shift_of_fact {zs : List Ω} {l i : ℕ} (hf : Fct zs l)
    (hi : i + l + 2 < zs.length)
    (hcov : zs[i]'(by omega) ⋖ zs[i + 1]'(by omega)) :
    zs[i + l]'(by omega) ⋖ zs[i + 1 + l]'(by omega) := by
  have hsh := fact_shape hf
  have hpw : zs.Pairwise (· < ·) := hsh.1
  have hlt : zs[i + l]'(by omega) < zs[i + 1 + l]'(by omega) :=
    List.pairwise_iff_getElem.mp hpw (i + l) (i + 1 + l) (by omega) (by omega) (by omega)
  refine ⟨hlt, fun u hu1 hu2 => ?_⟩
  have hne : zs ≠ [] := by intro h; simp [h] at hi
  let top : Ω := zs.getLast hne
  have htop : zs.getLast? = some top := List.getLast?_eq_some_getLast hne
  have hrefl := (fact_unfold htop hf).1.2.1
  have hil1_lt_top : zs[i + 1 + l]'(by omega) < top := by
    change zs[i + 1 + l]'(by omega) < zs.getLast hne
    rw [List.getLast_eq_getElem hne]
    exact List.pairwise_iff_getElem.mp hpw (i + 1 + l) (zs.length - 1) (by omega) (by omega)
      (by omega)
  let F : Finset Ω := {zs[i + l]'(by omega), u, zs[i + 1 + l]'(by omega)}
  have hF_lt : ∀ y ∈ F, y < top := by
    intro y hy
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hlt.trans hil1_lt_top
    · exact hu2.trans hil1_lt_top
    · exact hil1_lt_top
  obtain ⟨h, hmono, -, hpin, -⟩ := hrefl F hF_lt
  have hdl_len : zs.dropLast.length = zs.length - 1 := List.length_dropLast
  have hpin1 : h (zs[i + l]'(by omega)) = zs[i]'(by omega) := by
    have ha : zs.dropLast[i]? = some (zs[i]'(by omega)) := by
      rw [List.getElem?_eq_getElem (by omega), List.getElem_dropLast (by omega)]
    have hb : zs.dropLast[i + l]? = some (zs[i + l]'(by omega)) := by
      rw [List.getElem?_eq_getElem (by omega), List.getElem_dropLast (by omega)]
    exact hpin i (zs[i]'(by omega)) (zs[i + l]'(by omega)) ha hb (by simp [F])
  have hpin2 : h (zs[i + 1 + l]'(by omega)) = zs[i + 1]'(by omega) := by
    have ha : zs.dropLast[i + 1]? = some (zs[i + 1]'(by omega)) := by
      rw [List.getElem?_eq_getElem (by omega), List.getElem_dropLast (by omega)]
    have hb : zs.dropLast[i + 1 + l]? = some (zs[i + 1 + l]'(by omega)) := by
      rw [List.getElem?_eq_getElem (by omega), List.getElem_dropLast (by omega)]
    exact hpin (i + 1) (zs[i + 1]'(by omega)) (zs[i + 1 + l]'(by omega)) ha hb (by simp [F])
  have h1 : zs[i]'(by omega) < h u := by
    rw [← hpin1]
    exact hmono (zs[i + l]'(by omega)) (by simp [F]) u (by simp [F]) hu1
  have h2 : h u < zs[i + 1]'(by omega) := by
    rw [← hpin2]
    exact hmono u (by simp [F]) (zs[i + 1 + l]'(by omega)) (by simp [F]) hu2
  exact hcov.2 h1 h2

/-- Iterated `covBy`-shift propagation inside `SubtleOmega.Fact`:
for any `k : ℕ` with `i + k * l + 2 < zs.length`,
`zs[i] ⋖ zs[i + 1] → zs[i + k * l] ⋖ zs[i + 1 + k * l]`. -/
theorem covBy_iter_shift_of_fact {zs : List Ω} {l i : ℕ} (hf : Fct zs l) :
    ∀ k : ℕ, (hk : i + k * l + 2 < zs.length) →
      zs[i]'(by omega) ⋖ zs[i + 1]'(by omega) →
      zs[i + k * l]'(by omega) ⋖ zs[i + 1 + k * l]'(by omega)
  | 0, _, hcov => by simpa using hcov
  | k + 1, hk, hcov => by
    have hkl : i + k * l + 2 < zs.length := by
      have : k * l ≤ (k + 1) * l := Nat.mul_le_mul_right l (Nat.le_succ k)
      omega
    have hprev : zs[i + k * l]'(by omega) ⋖ zs[i + 1 + k * l]'(by omega) :=
      covBy_iter_shift_of_fact hf k hkl hcov
    have hstep_bound : (i + k * l) + l + 2 < zs.length := by
      have : (k + 1) * l = k * l + l := Nat.succ_mul k l
      omega
    have hstep := covBy_shift_of_fact hf hstep_bound (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hprev)
    have heq1 : i + k * l + l = i + (k + 1) * l := by
      rw [Nat.succ_mul, Nat.add_assoc]
    have heq2 : i + k * l + 1 + l = i + 1 + (k + 1) * l := by
      rw [Nat.succ_mul]; omega
    simpa [heq1, heq2] using hstep

/-- **General `covBy`-chain pinning theorem:** if `r ⋖ q` sits strictly below the top of a
`SubtleOmega.Fact zs l` as `zs[i] = r, zs[i + 1] = q` and some `k`-step earlier pair
`zs[i - k * l] ⋖ zs[i - k * l + 1]` (`1 ≤ k`) is a covering pair, then EVERY positive copy
`PosCopy q F f` (with `zs ⊆ F`) fixes `q` (`f q = q`). -/
theorem fact_covBy_chain_pins_upper {r q : Ω} {zs : List Ω} {l i k : ℕ}
    (hrq : r ⋖ q) (hf : Fct zs l)
    (hk1 : 1 ≤ k) (hki : k * l ≤ i) (hi : i + 2 < zs.length)
    (hzi : zs[i]'(by omega) = r) (hzi1 : zs[i + 1]'(by omega) = q)
    (hprev : zs[i - k * l]'(by omega) ⋖ zs[i - k * l + 1]'(by omega))
    {F : Finset Ω} (hsub : ∀ x ∈ zs, x ∈ F)
    {f : Ω → Ω} (cf : PosCopy q F f) : f q = q := by
  have hsh := fact_shape hf
  have hpw : zs.Pairwise (· < ·) := hsh.1
  have hlpos : 0 < l := hsh.2.1
  have hkl_pos : 0 < k * l := Nat.mul_pos (by omega) hlpos
  set j : ℕ := i - k * l with hj_def
  have hjk : j + k * l = i := Nat.sub_add_cancel hki
  have hj_lt_i : j < i := by omega
  have hj1_le_i : j + 1 ≤ i := by omega
  have hzj_lt_q : zs[j]'(by omega) < q := by
    rw [← hzi1]
    exact List.pairwise_iff_getElem.mp hpw j (i + 1) (by omega) (by omega) (by omega)
  have hzj1_lt_q : zs[j + 1]'(by omega) < q := by
    rw [← hzi1]
    exact List.pairwise_iff_getElem.mp hpw (j + 1) (i + 1) (by omega) (by omega) (by omega)
  have hfzj : f (zs[j]'(by omega)) = zs[j]'(by omega) :=
    cf.2.1 _ (hsub _ (List.getElem_mem _)) hzj_lt_q
  have hfzj1 : f (zs[j + 1]'(by omega)) = zs[j + 1]'(by omega) :=
    cf.2.1 _ (hsub _ (List.getElem_mem _)) hzj1_lt_q
  have hfr : f r = r := cf.2.1 r (hzi ▸ hsub _ (List.getElem_mem _)) hrq.lt
  have hfmap : Fct (zs.map f) l := cf.2.2 zs l hsub hf
  have hcov_map : (zs.map f)[j]'(by simp; omega) ⋖ (zs.map f)[j + 1]'(by simp; omega) := by
    simp only [List.getElem_map, hfzj, hfzj1]
    exact hprev
  have hshift := covBy_iter_shift_of_fact hfmap k (by simp; omega) hcov_map
  have hcov_rq : r ⋖ f q := by
    have h1 : (zs.map f)[j + k * l]'(by simp; omega) = r := by
      simp only [List.getElem_map, hjk, hzi, hfr]
    have h2 : (zs.map f)[j + 1 + k * l]'(by simp; omega) = f q := by
      have hidx : j + 1 + k * l = i + 1 := by omega
      simp only [List.getElem_map, hidx, hzi1]
    simpa [h1, h2] using hshift
  -- Uniqueness of immediate successor in a linear order
  rcases lt_trichotomy (f q) q with hlt | heq | hgt
  · exact (hrq.2 hcov_rq.lt hlt).elim
  · exact heq
  · exact (hcov_rq.2 hrq.lt hgt).elim

private lemma le_of_lt_of_covBy {q p x : Ω} (hqp : q ⋖ p) (hxp : x < p) : x ≤ q :=
  le_of_not_gt fun hqx => hqp.2 hqx hxp

private lemma ge_of_gt_of_covBy {r q x : Ω} (hrq : r ⋖ q) (hrx : r < x) : q ≤ x :=
  le_of_not_gt fun hxq => hrq.2 hrx hxq

/-- Any `covBy`-chain ending at `r ⋖ q` strictly below a `Fact` top lifts `PosCovers q B`
to `PosCovers p B` (`q ⋖ p`). -/
theorem posCovers_succ_of_covBy_chain {r q p B : Ω} {zs : List Ω} {l i k : ℕ}
    (hrq : r ⋖ q) (hqp : q ⋖ p) (hf : Fct zs l)
    (hk1 : 1 ≤ k) (hki : k * l ≤ i) (hi : i + 2 < zs.length)
    (hzi : zs[i]'(by omega) = r) (hzi1 : zs[i + 1]'(by omega) = q)
    (hprev : zs[i - k * l]'(by omega) ⋖ zs[i - k * l + 1]'(by omega))
    (hcov : PosCovers q B) : PosCovers p B := by
  classical
  intro F
  let G : Finset Ω := F ∪ zs.toFinset
  obtain ⟨f, cf, hlt⟩ := hcov G
  have hfq : f q = q := fact_covBy_chain_pins_upper hrq hf hk1 hki hi hzi hzi1 hprev
    (fun x hx => Finset.mem_union_right _ (List.mem_toFinset.mpr hx)) cf
  refine ⟨f, ⟨?_, ?_, ?_⟩, fun x hx => hlt x (Finset.mem_union_left _ hx)⟩
  · intro x hx y hy hxy
    exact cf.1 x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) hxy
  · intro x hx hxp
    rcases (le_of_lt_of_covBy hqp hxp).lt_or_eq with hxq | rfl
    · exact cf.2.1 x (Finset.mem_union_left _ hx) hxq
    · exact hfq
  · intro ys m hys hfy
    exact cf.2.2 ys m (fun y hy => Finset.mem_union_left _ (hys y hy)) hfy

/-- Signed version: any `covBy`-chain ending at `r ⋖ q` strictly below a `Fact` top lifts
`Covers q B` to `Covers p B` (`q ⋖ p`). -/
theorem covers_succ_of_covBy_chain {r q p B : Ω} {zs : List Ω} {l i k : ℕ}
    (hrq : r ⋖ q) (hqp : q ⋖ p) (hf : Fct zs l)
    (hk1 : 1 ≤ k) (hki : k * l ≤ i) (hi : i + 2 < zs.length)
    (hzi : zs[i]'(by omega) = r) (hzi1 : zs[i + 1]'(by omega) = q)
    (hprev : zs[i - k * l]'(by omega) ⋖ zs[i - k * l + 1]'(by omega))
    (hcov : Covers q B) : Covers p B := by
  classical
  intro F
  let G : Finset Ω := F ∪ zs.toFinset
  obtain ⟨f, cf, hlt⟩ := hcov G
  have hfq : f q = q := fact_covBy_chain_pins_upper hrq hf hk1 hki hi hzi hzi1 hprev
    (fun x hx => Finset.mem_union_right _ (List.mem_toFinset.mpr hx)) (posCopy_of_copy cf)
  refine ⟨f, ⟨?_, ?_, ?_⟩, fun x hx => hlt x (Finset.mem_union_left _ hx)⟩
  · intro x hx y hy hxy
    exact cf.1 x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) hxy
  · intro x hx hxp
    rcases (le_of_lt_of_covBy hqp hxp).lt_or_eq with hxq | rfl
    · exact cf.2.1 x (Finset.mem_union_left _ hx) hxq
    · exact hfq
  · intro ys m hys
    exact cf.2.2 ys m (fun y hy => Finset.mem_union_left _ (hys y hy))

/-- At any failing positive successor threshold `r ⋖ q ⋖ p` (`PosCovers q B ∧ ¬ PosCovers p B`),
no `SubtleOmega.Fact` can contain a `covBy`-chain ending at `r ⋖ q` strictly below its top. -/
theorem not_covBy_chain_at_failing_pos_threshold {r q p B : Ω}
    (hrq : r ⋖ q) (hqp : q ⋖ p) (hcov : PosCovers q B) (hnot : ¬ PosCovers p B)
    {zs : List Ω} {l i k : ℕ} (hf : Fct zs l)
    (hk1 : 1 ≤ k) (hki : k * l ≤ i) (hi : i + 2 < zs.length)
    (hzi : zs[i]'(by omega) = r) (hzi1 : zs[i + 1]'(by omega) = q) :
    ¬ (zs[i - k * l]'(by omega) ⋖ zs[i - k * l + 1]'(by omega)) :=
  fun hprev => hnot (posCovers_succ_of_covBy_chain hrq hqp hf hk1 hki hi hzi hzi1 hprev hcov)

/-- At any failing signed successor threshold `r ⋖ q ⋖ p` (`Covers q B ∧ ¬ Covers p B`),
no `SubtleOmega.Fact` can contain a `covBy`-chain ending at `r ⋖ q` strictly below its top. -/
theorem not_covBy_chain_at_failing_signed_threshold {r q p B : Ω}
    (hrq : r ⋖ q) (hqp : q ⋖ p) (hcov : Covers q B) (hnot : ¬ Covers p B)
    {zs : List Ω} {l i k : ℕ} (hf : Fct zs l)
    (hk1 : 1 ≤ k) (hki : k * l ≤ i) (hi : i + 2 < zs.length)
    (hzi : zs[i]'(by omega) = r) (hzi1 : zs[i + 1]'(by omega) = q) :
    ¬ (zs[i - k * l]'(by omega) ⋖ zs[i - k * l + 1]'(by omega)) :=
  fun hprev => hnot (covers_succ_of_covBy_chain hrq hqp hf hk1 hki hi hzi hzi1 hprev hcov)

end CovByChainPinning

/-! ### 2. Sharp Interior-Only Successor Reset Reduction (`resetAt`) -/

section InteriorResetReduction

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Single-point reset of a map `f` at `q`: sends `q` back to `q` and leaves all other points
at `f x`. -/
noncomputable def resetAt (q : Ω) (f : Ω → Ω) (x : Ω) : Ω :=
  by classical exact if x = q then q else f x

theorem resetAt_self (q : Ω) (f : Ω → Ω) : resetAt q f q = q := by
  classical simp [resetAt]

theorem resetAt_of_ne (q : Ω) (f : Ω → Ω) {x : Ω} (hx : x ≠ q) :
    resetAt q f x = f x := by
  classical simp [resetAt, hx]

/-- `resetAt q f` is literally the identity on every list `ys ⊆ F` with `∀ y ∈ ys, y ≤ q`
(in particular on every `Fact` whose top is `q`). -/
theorem map_resetAt_eq_self_of_le {q : Ω} {F : Finset Ω} {f : Ω → Ω}
    (hfix : ∀ x ∈ F, x < q → f x = x) {ys : List Ω}
    (hsub : ∀ y ∈ ys, y ∈ F) (hle : ∀ y ∈ ys, y ≤ q) :
    ys.map (resetAt q f) = ys := by
  conv_rhs => rw [← List.map_id ys]
  refine List.map_congr_left fun y hy => ?_
  rcases (hle y hy).lt_or_eq with hlt | rfl
  · rw [resetAt_of_ne q f hlt.ne, hfix y (hsub y hy) hlt]; rfl
  · rw [resetAt_self]; rfl

/-- `resetAt q f` agrees with `f` on every list not containing `q`. -/
theorem map_resetAt_eq_map_of_not_mem {q : Ω} {f : Ω → Ω} {ys : List Ω} (hnot : q ∉ ys) :
    ys.map (resetAt q f) = ys.map f :=
  List.map_congr_left fun _ hy => resetAt_of_ne q f (fun h => hnot (h ▸ hy))

/-- Order-preservation, `< p`-fixing, and `< B`-bounding of `resetAt q f` at `q ⋖ p`. -/
theorem resetAt_strictMono_fix_bound {q p B : Ω} {F : Finset Ω} {f : Ω → Ω}
    (hqp : q ⋖ p) (hqB : q < B) (hqf : q ≤ f q)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hfix : ∀ x ∈ F, x < q → f x = x)
    (hlt : ∀ x ∈ F, f x < B) :
    (∀ x ∈ F, ∀ y ∈ F, x < y → resetAt q f x < resetAt q f y) ∧
    (∀ x ∈ F, x < p → resetAt q f x = x) ∧
    (∀ x ∈ F, resetAt q f x < B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hxq : x = q
    · subst hxq
      rw [resetAt_self, resetAt_of_ne x f hxy.ne']
      exact hqf.trans_lt (hmono x hx y hy hxy)
    · by_cases hyq : y = q
      · subst hyq
        rw [resetAt_of_ne y f hxq, resetAt_self, hfix x hx hxy]
        exact hxy
      · rw [resetAt_of_ne q f hxq, resetAt_of_ne q f hyq]
        exact hmono x hx y hy hxy
  · intro x hx hxp
    rcases (le_of_lt_of_covBy hqp hxp).lt_or_eq with hxq | rfl
    · rw [resetAt_of_ne q f hxq.ne, hfix x hx hxq]
    · exact resetAt_self x f
  · intro x hx
    by_cases hxq : x = q
    · subst hxq; rwa [resetAt_self]
    · rw [resetAt_of_ne q f hxq]; exact hlt x hx

/-- A nontrivial list `ys` with `q` strictly in its interior (`∃ x ∈ ys, x < q` and
`∃ y ∈ ys, q < y`). -/
def IsInteriorFactAt (q : Ω) (ys : List Ω) (l : ℕ) : Prop :=
  l + 2 ≤ ys.length ∧ q ∈ ys ∧ (∃ x ∈ ys, x < q) ∧ (∃ y ∈ ys, q < y)

private lemma shape_map_of_strictMono {F : Finset Ω} {g : Ω → Ω}
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → g x < g y)
    {ys : List Ω} {l : ℕ} (hsub : ∀ y ∈ ys, y ∈ F) :
    Shape (ys.map g) l ↔ Shape ys l := by
  unfold ReflectionCompletion.ShapedFacts.Shape
  rw [List.length_map, List.pairwise_map]
  constructor
  · rintro ⟨hpw, hl1, hl2⟩
    refine ⟨?_, hl1, hl2⟩
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    have hlt := List.pairwise_iff_getElem.mp hpw i j hi hj hij
    by_contra hnot
    rcases (not_lt.mp hnot).eq_or_lt with heq | hgt
    · exact hlt.ne (congrArg g heq.symm)
    · exact lt_asymm hlt (hmono _ (hsub _ (List.getElem_mem hj)) _
        (hsub _ (List.getElem_mem hi)) hgt)
  · rintro ⟨hpw, hl1, hl2⟩
    refine ⟨?_, hl1, hl2⟩
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      hmono _ (hsub _ (List.getElem_mem hi)) _ (hsub _ (List.getElem_mem hj))
        (List.pairwise_iff_getElem.mp hpw i j hi hj hij)

private lemma exists_lt_of_nontrivial_mem_succ {r q : Ω} {ys : List Ω} {l : ℕ}
    (hrq : r ⋖ q) (hf : Fct ys l) (hlen : l + 2 ≤ ys.length) (hq : q ∈ ys) :
    ∃ x ∈ ys, x < q := by
  have hpw := (fact_shape hf).1
  have h0_lt_len : 0 < ys.length := by omega
  by_contra hno
  push Not at hno
  have h0_ge : q ≤ ys[0] := hno _ (List.getElem_mem h0_lt_len)
  obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hq
  have h0_le : ys[0] ≤ q := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hqj.le
    · exact (List.pairwise_iff_getElem.mp hpw 0 j h0_lt_len hj hjpos).le.trans hqj.le
  have h0_eq : ys[0] = q := le_antisymm h0_le h0_ge
  exact not_covBy_head_of_fact hf hlen r (h0_eq ▸ hrq)

/-- **Exact (`↔`) positive interior-only reset reduction at a successor `r ⋖ q ⋖ p`:**
`PosCovers p B` holds iff every finite `F` containing `r, q` admits a positive copy `PosCopy q F f`
below `B` whose `resetAt q f` preserves `Fact` on strictly interior nontrivial lists
`IsInteriorFactAt q ys l`. -/
theorem succInsert_pos_iff_interior_reset {r q p B : Ω}
    (hrq : r ⋖ q) (hqp : q ⋖ p) (hqB : q < B) :
    PosCovers p B ↔
      ∀ F : Finset Ω, r ∈ F → q ∈ F →
        ∃ f, PosCopy q F f ∧ (∀ x ∈ F, f x < B) ∧
          ∀ ys l, (∀ y ∈ ys, y ∈ F) → IsInteriorFactAt q ys l →
            Fct ys l → Fct (ys.map (resetAt q f)) l := by
  classical
  constructor
  · intro hcov F hrF hqF
    obtain ⟨f, cf, hlt⟩ := hcov F
    have hfq : f q = q := cf.2.1 q hqF hqp.lt
    have hreset : ∀ x, resetAt q f x = f x := fun x => by
      by_cases hxq : x = q
      · subst hxq; rw [resetAt_self, hfq]
      · exact resetAt_of_ne q f hxq
    refine ⟨f, posCopy_mono_param hqp.lt.le cf, hlt, fun ys l hys _ hfy => ?_⟩
    have hmap : ys.map (resetAt q f) = ys.map f := List.map_congr_left fun x _ => hreset x
    rw [hmap]
    exact cf.2.2 ys l hys hfy
  · intro h F₀
    let F : Finset Ω := insert r (insert q F₀)
    have hrF : r ∈ F := Finset.mem_insert_self _ _
    have hqF : q ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hF₀F : F₀ ⊆ F := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    obtain ⟨f, cf, hlt, hreset_int⟩ := h F hrF hqF
    have hfr : f r = r := cf.2.1 r hrF hrq.lt
    have hqf : q ≤ f q := ge_of_gt_of_covBy hrq (hfr ▸ cf.1 r hrF q hqF hrq.lt)
    obtain ⟨hrmono, hrfix, hrlt⟩ :=
      resetAt_strictMono_fix_bound hqp hqB hqf cf.1 cf.2.1 hlt
    refine ⟨resetAt q f, ⟨?_, ?_, ?_⟩, fun x hx => hrlt x (hF₀F hx)⟩
    · intro x hx y hy hxy
      exact hrmono x (hF₀F hx) y (hF₀F hy) hxy
    · intro x hx hxp
      exact hrfix x (hF₀F hx) hxp
    · intro ys l hys hfy
      have hysF : ∀ y ∈ ys, y ∈ F := fun y hy => hF₀F (hys y hy)
      by_cases hlen : l + 2 ≤ ys.length
      · by_cases hqys : q ∈ ys
        · by_cases hle : ∀ y ∈ ys, y ≤ q
          · rw [map_resetAt_eq_self_of_le cf.2.1 hysF hle]; exact hfy
          · push Not at hle
            have hlt_ex : ∃ x ∈ ys, x < q := exists_lt_of_nontrivial_mem_succ hrq hfy hlen hqys
            exact hreset_int ys l hysF ⟨hlen, hqys, hlt_ex, hle⟩ hfy
        · rw [map_resetAt_eq_map_of_not_mem hqys]
          exact cf.2.2 ys l hysF hfy
      · have hshort : ys.length < l + 2 := Nat.lt_of_not_ge hlen
        have hshort_map : (ys.map (resetAt q f)).length < l + 2 := by simpa using hshort
        rw [fact_iff_shape_of_len_lt hshort_map]
        exact (shape_map_of_strictMono hrmono hysF).mpr (fact_shape hfy)

/-- **Exact (`↔`) signed interior-only reset reduction at a successor `r ⋖ q ⋖ p`:**
`Covers p B` holds iff every finite `F` containing `r, q` admits a signed copy `Copy q F f`
below `B` whose `resetAt q f` preserves and reflects `Fact` on strictly interior nontrivial lists
`IsInteriorFactAt q ys l`. -/
theorem succInsert_signed_iff_interior_reset {r q p B : Ω}
    (hrq : r ⋖ q) (hqp : q ⋖ p) (hqB : q < B) :
    Covers p B ↔
      ∀ F : Finset Ω, r ∈ F → q ∈ F →
        ∃ f, Copy q F f ∧ (∀ x ∈ F, f x < B) ∧
          ∀ ys l, (∀ y ∈ ys, y ∈ F) → IsInteriorFactAt q ys l →
            (Fct ys l ↔ Fct (ys.map (resetAt q f)) l) := by
  classical
  constructor
  · intro hcov F hrF hqF
    obtain ⟨f, cf, hlt⟩ := hcov F
    have hfq : f q = q := cf.2.1 q hqF hqp.lt
    have hreset : ∀ x, resetAt q f x = f x := fun x => by
      by_cases hxq : x = q
      · subst hxq; rw [resetAt_self, hfq]
      · exact resetAt_of_ne q f hxq
    refine ⟨f, ⟨cf.1, fun x hx hxq => cf.2.1 x hx (hxq.trans hqp.lt), cf.2.2⟩, hlt,
      fun ys l hys _ => ?_⟩
    have hmap : ys.map (resetAt q f) = ys.map f := List.map_congr_left fun x _ => hreset x
    rw [hmap]
    exact cf.2.2 ys l hys
  · intro h F₀
    let F : Finset Ω := insert r (insert q F₀)
    have hrF : r ∈ F := Finset.mem_insert_self _ _
    have hqF : q ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hF₀F : F₀ ⊆ F := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    obtain ⟨f, cf, hlt, hreset_int⟩ := h F hrF hqF
    have hfr : f r = r := cf.2.1 r hrF hrq.lt
    have hqf : q ≤ f q := ge_of_gt_of_covBy hrq (hfr ▸ cf.1 r hrF q hqF hrq.lt)
    obtain ⟨hrmono, hrfix, hrlt⟩ :=
      resetAt_strictMono_fix_bound hqp hqB hqf cf.1 cf.2.1 hlt
    refine ⟨resetAt q f, ⟨?_, ?_, ?_⟩, fun x hx => hrlt x (hF₀F hx)⟩
    · intro x hx y hy hxy
      exact hrmono x (hF₀F hx) y (hF₀F hy) hxy
    · intro x hx hxp
      exact hrfix x (hF₀F hx) hxp
    · intro ys l hys
      have hysF : ∀ y ∈ ys, y ∈ F := fun y hy => hF₀F (hys y hy)
      by_cases hlen : l + 2 ≤ ys.length
      · by_cases hqys : q ∈ ys
        · by_cases hle : ∀ y ∈ ys, y ≤ q
          · rw [map_resetAt_eq_self_of_le cf.2.1 hysF hle]
          · push Not at hle
            by_cases hlt_ex : ∃ x ∈ ys, x < q
            · exact hreset_int ys l hysF ⟨hlen, hqys, hlt_ex, hle⟩
            · -- No element of `ys` is `< q`, so `q` is the minimum of `ys` (and of `ys.map (resetAt q f)`)
              constructor
              · intro hfy
                exact (hlt_ex (exists_lt_of_nontrivial_mem_succ hrq hfy hlen hqys)).elim
              · intro hfy_map
                have hq_mem_map : q ∈ ys.map (resetAt q f) :=
                  List.mem_map.mpr ⟨q, hqys, resetAt_self q f⟩
                obtain ⟨z, hz_mem, hz_lt⟩ :=
                  exists_lt_of_nontrivial_mem_succ hrq hfy_map (by simpa using hlen) hq_mem_map
                obtain ⟨x, hx_mem, rfl⟩ := List.mem_map.mp hz_mem
                have hxq_ge : q ≤ x := not_lt.mp fun hxq => hlt_ex ⟨x, hx_mem, hxq⟩
                rcases hxq_ge.eq_or_lt with rfl | hqx
                · rw [resetAt_self] at hz_lt; exact (lt_irrefl q hz_lt).elim
                · have hrx : q < resetAt q f x :=
                    calc q = resetAt q f q := (resetAt_self q f).symm
                      _ < resetAt q f x := hrmono q hqF x (hysF x hx_mem) hqx
                  exact (lt_asymm hz_lt hrx).elim
        · rw [map_resetAt_eq_map_of_not_mem hqys]
          exact cf.2.2 ys l hysF
      · have hshort : ys.length < l + 2 := Nat.lt_of_not_ge hlen
        have hshort_map : (ys.map (resetAt q f)).length < l + 2 := by simpa using hshort
        rw [fact_iff_shape_of_len_lt hshort, fact_iff_shape_of_len_lt hshort_map,
          shape_map_of_strictMono hrmono hysF]

end InteriorResetReduction

/-! ### 3. General Cofinal-Top Closure and Exact Sliding-Branch Characterizations -/

section CofinalTopAndSliding

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

private lemma refl_of_cofinal_tops {xs : List Ω} {d : Ω} {l : ℕ}
    (hcof : ∀ t < d, ∃ u, t < u ∧ u < d ∧ Refl (BelowR Fct u) xs u l) :
    Refl (BelowR Fct d) xs d l := by
  intro F hF_lt
  by_cases hne : F.Nonempty
  · let t : Ω := F.max' hne
    have ht_lt : t < d := hF_lt t (Finset.max'_mem F hne)
    obtain ⟨u, htu, hud, hrefl_u⟩ := hcof t ht_lt
    have hF_lt_u : ∀ y ∈ F, y < u := fun y hy => (Finset.le_max' F y hy).trans_lt htu
    obtain ⟨h, hmono, hfix, hpin, hkeep⟩ := hrefl_u F hF_lt_u
    refine ⟨h, hmono, hfix, hpin, fun ys m hbelow hysF => ?_⟩
    have hbelow_u : BelowR Fct u ys m :=
      ⟨hbelow.1, fun e he => hF_lt_u e (hysF e (List.mem_of_getLast? he))⟩
    have hres := hkeep ys m hbelow_u hysF
    exact ⟨hres.1, fun e he => (hres.2 e he).trans hud⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨id, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ _ _ _ _ h => (Finset.notMem_empty _ h).elim,
      fun ys m hbelow hys => ?_⟩
    have hnil : ys = [] := List.eq_nil_iff_forall_not_mem.mpr fun y hy =>
      Finset.notMem_empty y (hys y hy)
    subst hnil
    have hsh := fact_shape hbelow.1
    exact absurd hsh.2.2 (by simp)

/-- **General cofinal-top closure for `SubtleOmega.Fact` (unconditional ZFC):**
if `Shape (xs ++ [d]) l`, `¬ Suitable (xs ++ [d]) l`, and `{u < d | Fact (xs ++ [u]) l}` is
cofinal below `d`, then `Fact (xs ++ [d]) l`. -/
theorem fact_of_cofinal_tops {xs : List Ω} {d : Ω} {l : ℕ}
    (hsh : Shape (xs ++ [d]) l) (hns : ¬ Suitable (xs ++ [d]) l)
    (hcof : ∀ t < d, ∃ u, t < u ∧ u < d ∧ Fct (xs ++ [u]) l) :
    Fct (xs ++ [d]) l := by
  have htop : (xs ++ [d]).getLast? = some d := by simp
  apply fact_of_basic htop _ hns
  refine ⟨hsh, ?_, ?_⟩
  · rw [List.dropLast_concat]
    apply refl_of_cofinal_tops
    intro t htd
    obtain ⟨u, htu, hud, hfu⟩ := hcof t htd
    have htop_u : (xs ++ [u]).getLast? = some u := by simp
    have hru := (fact_unfold htop_u hfu).1.2.1
    rw [List.dropLast_concat] at hru
    exact ⟨u, htu, hud, hru⟩
  · intro hl3 hlen6
    have hxs_len : xs.length = 5 := by simp at hlen6; omega
    have hdrop : (xs ++ [d]).drop 3 = xs.drop 3 ++ [d] := by
      rw [List.drop_append_of_le_length (by omega)]
    have hsh_drop : Shape ((xs ++ [d]).drop 3) 1 := by
      refine ⟨hsh.1.drop, by omega, ?_⟩
      rw [List.length_drop, hlen6]; omega
    refine ⟨hsh_drop, ?_⟩
    rw [hdrop, List.dropLast_concat]
    apply refl_of_cofinal_tops
    intro t htd
    obtain ⟨u, htu, hud, hfu⟩ := hcof t htd
    have htop_u : (xs ++ [u]).getLast? = some u := by simp
    have hlen6_u : (xs ++ [u]).length = 6 := by simp [hxs_len]
    have hptr := (fact_unfold htop_u hfu).1.2.2 hl3 hlen6_u
    have hdrop_u : (xs ++ [u]).drop 3 = xs.drop 3 ++ [u] := by
      rw [List.drop_append_of_le_length (by omega)]
    rw [hdrop_u, List.dropLast_concat] at hptr
    exact ⟨u, htu, hud, hptr.2⟩

/-- Positive downward-sliding hypothesis at `q`: every finite `F` has a positive copy fixing `< q`
that pushes `q` into `(t, q)` for every `t < q`. -/
def SlideDownPos (q : Ω) : Prop :=
  ∀ (F : Finset Ω) (t : Ω), t < q → ∃ f, PosCopy q F f ∧ t < f q ∧ f q < q

/-- Signed downward-sliding hypothesis at `q`. -/
def SlideDownSigned (q : Ω) : Prop :=
  ∀ (F : Finset Ω) (t : Ω), t < q → ∃ f, Copy q F f ∧ t < f q ∧ f q < q

theorem slideDownPos_of_signed {q : Ω} (h : SlideDownSigned q) : SlideDownPos q := fun F t ht =>
  let ⟨f, cf, h1, h2⟩ := h F t ht
  ⟨f, posCopy_of_copy cf, h1, h2⟩

/-- **Exact (`↔`) cofinality characterization on the downward-sliding branch:**
under `SlideDownPos q`, every non-suitable `Fact (xs ++ [q]) l` holds iff `{u < q | Fact (xs ++ [u]) l}`
is cofinal in `q`. -/
theorem fact_top_iff_cofinal_of_slideDown {q : Ω} (hsd : SlideDownPos q)
    {xs : List Ω} {l : ℕ} (hsh : Shape (xs ++ [q]) l) (hns : ¬ Suitable (xs ++ [q]) l) :
    Fct (xs ++ [q]) l ↔ ∀ t < q, ∃ u, t < u ∧ u < q ∧ Fct (xs ++ [u]) l := by
  classical
  constructor
  · intro hfq t htq
    let F : Finset Ω := insert q xs.toFinset
    obtain ⟨f, cf, htf, hfq_lt⟩ := hsd F t htq
    have hxs_lt : ∀ x ∈ xs, x < q := by
      intro x hx
      have hpw := List.pairwise_append.mp hsh.1
      exact hpw.2.2 x hx q (List.mem_singleton_self q)
    have hmap_xs : xs.map f = xs := by
      conv_rhs => rw [← List.map_id xs]
      exact List.map_congr_left fun x hx =>
        cf.2.1 x (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)) (hxs_lt x hx)
    have hsub : ∀ y ∈ xs ++ [q], y ∈ F := by
      intro y hy
      rcases List.mem_append.mp hy with hx | hq
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)
      · rw [List.mem_singleton.mp hq]; exact Finset.mem_insert_self _ _
    have hfu : Fct (xs ++ [f q]) l := by
      have := cf.2.2 (xs ++ [q]) l hsub hfq
      simpa [List.map_append, hmap_xs] using this
    exact ⟨f q, htf, hfq_lt, hfu⟩
  · exact fact_of_cofinal_tops hsh hns

/-- Specialization to `l = 1` triples `[a, b, q]` on the downward-sliding branch. -/
theorem fact_triple_top_iff_cofinal_of_slideDown {q a b : Ω} (hsd : SlideDownPos q)
    (hab : a < b) (hbq : b < q) :
    Fct [a, b, q] 1 ↔ ∀ t < q, ∃ u, t < u ∧ u < q ∧ Fct [a, b, u] 1 := by
  have hsh : Shape ([a, b] ++ [q]) 1 := by
    refine ⟨?_, by omega, by simp⟩
    simp [hab, hbq, hab.trans hbq]
  have hns : ¬ Suitable ([a, b] ++ [q]) 1 := fun ⟨_, h⟩ => by omega
  simpa using fact_top_iff_cofinal_of_slideDown hsd hsh hns

/-- Under `SlideDownSigned q`, every finite subset of `Iic q` has a signed copy strictly below `q`
fixing `F ∩ Iio q` and pushing `q` above any `t < q`. -/
theorem signed_copy_Iic_below_of_slideDown {q : Ω} (hsd : SlideDownSigned q)
    (F : Finset Ω) (hF : ∀ x ∈ F, x ≤ q) (t : Ω) (htq : t < q) :
    ∃ f, Copy q F f ∧ t < f q ∧ ∀ x ∈ F, f x < q := by
  obtain ⟨f, cf, htf, hfq_lt⟩ := hsd F t htq
  refine ⟨f, cf, htf, fun x hx => ?_⟩
  rcases (hF x hx).lt_or_eq with hlt | rfl
  · rw [cf.2.1 x hx hlt]; exact hlt
  · exact hfq_lt

/-- Positive upper-sliding hypothesis on `[q, d)`: `q < d` and every finite `F` has a positive
copy fixing `< q` that maps `q` above `t` and maps `F ∩ Iio d` into `Iio d`. -/
def SlideUpperPos (q d : Ω) : Prop :=
  q < d ∧ ∀ (F : Finset Ω) (t : Ω), t < d →
    ∃ g, PosCopy q F g ∧ t < g q ∧ ∀ x ∈ F, x < d → g x < d

/-- **Arbitrary tail-shift cofinality on the upper-sliding branch:**
any `Fact (L ++ M) l` with `L ⊆ Iio q` and nonempty `M ⊆ [q, d)` slides its entire tail `M`
arbitrarily close to `d` while fixing `L`. -/
theorem exists_fact_tail_cofinal_of_slideUpper {q d : Ω} (hsu : SlideUpperPos q d)
    {L M : List Ω} {l : ℕ} (hf : Fct (L ++ M) l)
    (hL : ∀ x ∈ L, x < q) (hM : ∀ y ∈ M, q ≤ y ∧ y < d) :
    ∀ t < d, ∃ M' : List Ω, M'.length = M.length ∧ (∀ y ∈ M', t < y ∧ y < d) ∧
      Fct (L ++ M') l := by
  classical
  intro t htd
  let F : Finset Ω := insert q (L ++ M).toFinset
  obtain ⟨g, cg, htg, hgd⟩ := hsu.2 F t htd
  have hsub : ∀ z ∈ L ++ M, z ∈ F := fun z hz =>
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr hz)
  have hmapL : L.map g = L := by
    conv_rhs => rw [← List.map_id L]
    exact List.map_congr_left fun x hx =>
      cg.2.1 x (hsub x (List.mem_append_left _ hx)) (hL x hx)
  refine ⟨M.map g, List.length_map .., ?_, ?_⟩
  · intro y hy
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hy
    have hmF : m ∈ F := hsub m (List.mem_append_right _ hm)
    have hqF : q ∈ F := Finset.mem_insert_self _ _
    have hqm : g q ≤ g m := by
      rcases (hM m hm).1.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (cg.1 q hqF m hmF hlt).le
    exact ⟨htg.trans_le hqm, hgd m hmF (hM m hm).2⟩
  · have hfg := cg.2.2 (L ++ M) l hsub hf
    simpa [List.map_append, hmapL] using hfg

/-- Direct trap-extension on the upper-sliding branch via `fact_of_cofinal_tops` and
`exists_fact_tail_cofinal_of_slideUpper`. -/
theorem fact_top_at_trap_of_mem_interval {q d y : Ω} (hsu : SlideUpperPos q d)
    {xs : List Ω} {l : ℕ} (hxs : ∀ x ∈ xs, x < q) (hqy : q ≤ y) (hyd : y < d)
    (hns : ¬ Suitable (xs ++ [y]) l) (hf : Fct (xs ++ [y]) l) :
    Fct (xs ++ [d]) l := by
  have hsh_y := fact_shape hf
  have hsh_d : Shape (xs ++ [d]) l := by
    refine ⟨List.pairwise_append.mpr ⟨(List.pairwise_append.mp hsh_y.1).1,
      List.pairwise_singleton _ _, fun x hx z hz => ?_⟩, hsh_y.2.1, by simpa using hsh_y.2.2⟩
    rw [List.mem_singleton.mp hz]
    exact (hxs x hx).trans hsu.1
  have hns_d : ¬ Suitable (xs ++ [d]) l := by
    intro ⟨h1, h2⟩; exact hns ⟨by simpa using h1, h2⟩
  apply fact_of_cofinal_tops hsh_d hns_d
  intro t htd
  obtain ⟨M', hlen, hM'_mem, hfu⟩ := exists_fact_tail_cofinal_of_slideUpper hsu hf hxs
    (fun z hz => by rw [List.mem_singleton.mp hz]; exact ⟨hqy, hyd⟩) t htd
  cases M' with
  | nil => simp at hlen
  | cons u rest =>
    cases rest with
    | nil =>
      have hu := hM'_mem u (List.mem_singleton_self u)
      exact ⟨u, hu.1, hu.2, hfu⟩
    | cons _ _ => simp at hlen

/-- Any nontrivial non-suitable `Fact (xs ++ [y]) l` with `xs ⊆ Iio q` and `y ∈ [q, d)` on an
upper-sliding interval `[q, d)` witnesses `¬ NoCrossingW d`. -/
theorem not_noCrossingW_trap_of_mem_interval {q d y : Ω} (hsu : SlideUpperPos q d)
    {xs : List Ω} {l : ℕ} (hxs : ∀ x ∈ xs, x < q) (hqy : q ≤ y) (hyd : y < d)
    (hlen : l + 2 ≤ (xs ++ [y]).length) (hns : ¬ Suitable (xs ++ [y]) l)
    (hf : Fct (xs ++ [y]) l) : ¬ NoCrossingW d := by
  intro hnc
  have hfd : Fct (xs ++ [d]) l := fact_top_at_trap_of_mem_interval hsu hxs hqy hyd hns hf
  have hlen_d : l + 2 ≤ (xs ++ [d]).length := by simpa using hlen
  have hxs_ne : xs ≠ [] := by
    intro h; subst h; simp at hlen
  have hx0_mem : xs[0]'(List.length_pos_of_ne_nil hxs_ne) ∈ xs := List.getElem_mem _
  have h0_lt : xs[0]'(List.length_pos_of_ne_nil hxs_ne) < d := (hxs _ hx0_mem).trans hsu.1
  rcases hnc (xs ++ [d]) l hfd hlen_d with hlt | hge
  · exact (lt_irrefl d (hlt d (by simp))).elim
  · exact (not_lt_of_ge (hge _ (List.mem_append_left _ hx0_mem)) h0_lt).elim

end CofinalTopAndSliding

/-! ### 4. `R1Calculator` Kernel Checks Below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaAdd2 : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaAdd3 : ONote := ONote.oadd oOne 1 oThree
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 ONote.zero
private def oOmegaPowOmegaEnd : ONote := ONote.oadd oOmega 1 oOmegaAdd1
private def oOmegaPowOmegaEndPlus : ONote := ONote.oadd oOmega 1 oOmegaAdd2
private def oOmegaPowOmegaSucc : ONote := ONote.oadd oOmegaAdd1 1 ONote.zero
private def oOmegaPowOmegaSuccEnd : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd2
private def oOmegaPowOmegaSuccEndPlus : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd3

/-- Kernel-verified `R1Calculator` checks (`by decide`) at `ω`, `ω + 1`, `ω + 2`,
`ω^ω`, and `ω^(ω + 1)`. -/
theorem r1check_interior_reset_landmarks :
    endpoint oOmega = oOmegaAdd1 ∧
    endpoint oOmegaAdd1 = oOmegaAdd1 ∧
    endpoint oOmegaAdd2 = oOmegaAdd2 ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd2, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaAdd1, by decide⟩ ⟨oOmegaAdd2, by decide⟩ = false ∧
    endpoint oOmegaPowOmega = oOmegaPowOmegaEnd ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaEnd, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaEndPlus, by decide⟩ = false ∧
    endpoint oOmegaPowOmegaSucc = oOmegaPowOmegaSuccEnd ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccEnd, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccEndPlus, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning

#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.not_covBy_head_of_fact
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.covBy_shift_of_fact
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.covBy_iter_shift_of_fact
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.fact_covBy_chain_pins_upper
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.posCovers_succ_of_covBy_chain
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.covers_succ_of_covBy_chain
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.not_covBy_chain_at_failing_pos_threshold
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.not_covBy_chain_at_failing_signed_threshold
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.map_resetAt_eq_self_of_le
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.map_resetAt_eq_map_of_not_mem
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.resetAt_strictMono_fix_bound
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.succInsert_pos_iff_interior_reset
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.succInsert_signed_iff_interior_reset
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.fact_of_cofinal_tops
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.fact_top_iff_cofinal_of_slideDown
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.fact_triple_top_iff_cofinal_of_slideDown
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.signed_copy_Iic_below_of_slideDown
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.exists_fact_tail_cofinal_of_slideUpper
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.fact_top_at_trap_of_mem_interval
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.not_noCrossingW_trap_of_mem_interval
#print axioms LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning.r1check_interior_reset_landmarks
