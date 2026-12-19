import LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`I`-Side): Cantor-Bendixson Rank Top-Spectrum Finiteness,
Exact `ω`-Fact Uniqueness & Top-Lift Refutation, Finite-Rank Top Pinning, and All-Stride
`covBy`-Block Closure

Advances `ROADMAP.md` Active Target #2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side:
`SubtleOmega.Fact`, `PosCopy`, `PosCovers`, `Covers`) unconditionally in ZFC (zero `sorry`,
zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

## Main results

1. **Minimal-head exclusion and finite Cantor-Bendixson rank top-spectrum bound**
   (arbitrary well-orders `[LinearOrder Ω] [WellFoundedLT Ω]`):
   - `not_min_head_of_fact`: no nontrivial `SubtleOmega.Fact zs l` (`l + 2 ≤ zs.length`) starts
     at a minimal element of `Ω`.
   - `CBRank n a`: finite Cantor-Bendixson rank (`CBRank 0 a` = minimal or successor;
     `CBRank (n + 1) a` = `CBRank n a` or `∃ m < a, ∀ x, m < x → x < a → CBRank n x`).
   - `card_topSpectrum_le_of_cbRank`: if `CBRank n a`, then every finite subset `T` of
     `TopSpectrum a` (distinct tops of nontrivial `Fact`s starting at `a`) satisfies `T.card ≤ n`.
   - `exists_finset_topSpectrum_of_cbRank`: `TopSpectrum a` is finite of cardinality `≤ n`.
   - `unique_top_of_cbRank_one`: at every isolated limit (`CBRank 1 a`), all nontrivial `Fact`s
     starting at `a` share the exact same top.

2. **Exact classification of nontrivial `Fact`s at `ω` and refutation of general top-lift**
   (`Ordinal.{0}`):
   - `fact_trivial_of_length_eq_succ`: every strictly increasing list of length `l + 1` (`0 < l`)
     is trivially a `Fact` in any well-order.
   - `cbRank_lt_omega_pow`: every `α < ω ^ (n : Ordinal.{0})` has `CBRank n α`.
   - `fact_omega_triple`: `Fact ([ω, ω + 1, ω + 2] : List Ordinal.{0}) 1` holds unconditionally.
   - `omega_unique_nontrivial_fact`: `[ω, ω + 1, ω + 2]` (with `l = 1`) is the **unique**
     nontrivial `Fact` starting at `ω`.
   - `not_fact_omega_triple_top_lift` & `not_general_step_one_top_lift`: for every `c > ω + 2`,
     `¬ Fact ([ω, ω + 1, c] : List Ordinal.{0}) 1`, refuting general step-1 top-lift preservation
     `Fact (xs ++ [b]) 1 → b < c → Fact (xs ++ [c]) 1`.

3. **Finite-CB-rank top pinning for `PosCopy` and `PosCovers`:**
   - `exists_witness_hull_pinning_topSpectrum_of_cbRank`: for any `a` with `CBRank n a`, there
     is a finite witness hull `W : Finset Ω` such that for every `q > a`, every `F ⊇ W`, and
     every `PosCopy q F f`, `f` fixes every `c ∈ TopSpectrum a`.
   - `topSpectrum_lt_of_posCovers_of_cbRank`: if `PosCovers q B` and `a < q` with `CBRank n a`,
     then every `c ∈ TopSpectrum a` satisfies `c < B`.
   - `omega_pow_omega_le_head_of_top_unpinned`: on `Ordinal.{0}`, any nontrivial `Fact` whose
     head `< q` fails finite-hull top pinning (or has a top `≥ B` under `PosCovers q B`) must
     have head `≥ ω ^ ω` (infinite CB rank).

4. **All-stride (`l ≥ 1`) `covBy`-block closure and finite-rank Case-1 discharge:**
   - `fact_covBy_step_inCovBlock_all_strides` & `fact_covBy_iter_inCovBlock_all_strides`:
     `covBy_shift_of_fact` preserves membership in the contiguous `covBy`-block `CovBlock q F`
     at **every** stride `l ≥ 1`.
   - `map_resetBlock_eq_self_of_step_one_covBy_of_cbRank`: for any step-1 `Fact ys 1` containing
     `r ⋖ q` whose head has finite CB rank `CBRank n (ys[0])`, `resetBlock q F f` fixes `ys`
     verbatim on any `F` containing `ys` and the witness hull of `ys[0]`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`)** at `ω`, `ω²`, `ω³`, `ω^ω`.
-/

namespace LogicUnity.CrossRepo.ImageCoreCBRankTopPinning

open Classical
open scoped Ordinal
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
open LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation
open LogicUnity.CrossRepo.ImageCoreInteriorResetAndPinning

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact
local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape

/-! ### 1. Minimal-Head Exclusion and Cantor-Bendixson Rank Top-Spectrum Bound -/

section CBRankTopSpectrum

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `c` is the top of some nontrivial `SubtleOmega.Fact` (`l + 2 ≤ zs.length`) starting at `a`. -/
def NontrivialFactAt (a c : Ω) : Prop :=
  ∃ zs : List Ω, ∃ l : ℕ, Fct zs l ∧ l + 2 ≤ zs.length ∧ zs[0]? = some a ∧ zs.getLast? = some c

/-- The top spectrum of `a`: all tops of nontrivial `SubtleOmega.Fact`s starting at `a`. -/
def TopSpectrum (a : Ω) : Set Ω :=
  {c | NontrivialFactAt a c}

/-- No nontrivial `SubtleOmega.Fact zs l` (`l + 2 ≤ zs.length`) can start at a minimal element
of `Ω`. -/
theorem not_min_head_of_fact {zs : List Ω} {l : ℕ} (hf : Fct zs l)
    (hlen : l + 2 ≤ zs.length) : ¬ (∀ x : Ω, ¬ x < zs[0]'(by omega)) := by
  intro hmin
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
  let F : Finset Ω := {zs[0]'(by omega), zs[l]'(by omega)}
  have hF_lt : ∀ y ∈ F, y < top := by
    intro y hy
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact h0_lt_l.trans hl_lt_top
    · exact hl_lt_top
  obtain ⟨h, hmono, -, hpin, -⟩ := hrefl F hF_lt
  have hdl_len : zs.dropLast.length = zs.length - 1 := List.length_dropLast
  have hpin_l : h (zs[l]'(by omega)) = zs[0]'(by omega) := by
    have ha : zs.dropLast[0]? = some (zs[0]'(by omega)) := by
      rw [List.getElem?_eq_getElem (by omega), List.getElem_dropLast (by omega)]
    have hb : zs.dropLast[0 + l]? = some (zs[l]'(by omega)) := by
      rw [Nat.zero_add, List.getElem?_eq_getElem (by omega), List.getElem_dropLast (by omega)]
    exact hpin 0 (zs[0]'(by omega)) (zs[l]'(by omega)) ha hb (by simp [F])
  have hlt : h (zs[0]'(by omega)) < zs[0]'(by omega) :=
    lt_of_lt_of_eq (hmono (zs[0]'(by omega)) (by simp [F]) (zs[l]'(by omega)) (by simp [F]) h0_lt_l)
      hpin_l
  exact hmin (h (zs[0]'(by omega))) hlt

/-- Finite Cantor-Bendixson rank `≤ n` in `(Ω, <)`. -/
def CBRank : ℕ → Ω → Prop
  | 0, a => (∀ x : Ω, ¬ x < a) ∨ (∃ r : Ω, r ⋖ a)
  | n + 1, a => CBRank n a ∨ ∃ m < a, ∀ x, m < x → x < a → CBRank n x

theorem cbRank_mono {k n : ℕ} (hkn : k ≤ n) {a : Ω} (ha : CBRank k a) : CBRank n a := by
  induction hkn with
  | refl => exact ha
  | step _ ih => exact Or.inl ih

theorem topSpectrum_empty_of_cbRank_zero {a : Ω} (ha : CBRank 0 a) : TopSpectrum a = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨zs, l, hf, hlen, h0, -⟩
  have h0eq : zs[0]'(by omega) = a := by
    rw [List.getElem?_eq_getElem (by omega)] at h0
    exact Option.some.inj h0
  rcases ha with hmin | ⟨r, hcov⟩
  · exact not_min_head_of_fact hf hlen (by simpa [h0eq] using hmin)
  · exact not_covBy_head_of_fact hf hlen r (by simpa [h0eq] using hcov)

/-- Helper: every element of a strictly increasing list `zs` with `zs.getLast? = some c` is `≤ c`. -/
private theorem mem_le_of_pairwise_getLast? {zs : List Ω} {c : Ω}
    (hpw : zs.Pairwise (· < ·)) (hlast : zs.getLast? = some c) {y : Ω} (hy : y ∈ zs) : y ≤ c := by
  have hne : zs ≠ [] := by intro h; simp [h] at hlast
  have hceq : zs.getLast hne = c := by
    rw [List.getLast?_eq_some_getLast hne] at hlast
    exact Option.some.inj hlast
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  rw [← hceq, List.getLast_eq_getElem hne]
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hj) with hlt | heq
  · exact (List.pairwise_iff_getElem.mp hpw j (zs.length - 1) hj (by omega) hlt).le
  · simp [heq]

/-- Helper: every element of a strictly increasing list `zs` with `zs[0]? = some a` is `≥ a`. -/
private theorem head_le_of_pairwise_getElem? {zs : List Ω} {a : Ω}
    (hpw : zs.Pairwise (· < ·)) (h0 : zs[0]? = some a) {y : Ω} (hy : y ∈ zs) : a ≤ y := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have h0eq : zs[0]'(by omega) = a := by
    rw [List.getElem?_eq_getElem (by omega)] at h0
    exact Option.some.inj h0
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp [h0eq]
  · rw [← h0eq]
    exact (List.pairwise_iff_getElem.mp hpw 0 j (by omega) hj hjpos).le

/-- **Cantor-Bendixson Top-Spectrum Cardinality Bound:** if `CBRank n a`, then any finite
collection `T` of distinct tops of nontrivial `SubtleOmega.Fact`s starting at `a` has
`T.card ≤ n`. -/
theorem card_topSpectrum_le_of_cbRank :
    ∀ (n : ℕ) {a : Ω} (_ha : CBRank n a) (T : Finset Ω),
      (∀ c ∈ T, c ∈ TopSpectrum a) → T.card ≤ n
  | 0, a, ha, T, hT => by
    have hempty : T = ∅ := by
      ext c
      simp only [Finset.notMem_empty, iff_false]
      intro hc
      have hmem := hT c hc
      rw [topSpectrum_empty_of_cbRank_zero ha] at hmem
      exact hmem
    simp [hempty]
  | n + 1, a, ha, T, hT => by
    rcases ha with han | ⟨m, hma, hgap⟩
    · exact (card_topSpectrum_le_of_cbRank n han T hT).trans (Nat.le_succ n)
    · by_contra hgt
      push Not at hgt
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      let cMax : Ω := T.max' hTne
      have hcMax_mem : cMax ∈ T := Finset.max'_mem T hTne
      let T' : Finset Ω := T.erase cMax
      have hT'_card : n + 1 ≤ T'.card := by
        rw [Finset.card_erase_of_mem hcMax_mem]
        omega
      have hT'_lt : ∀ c ∈ T', c < cMax := by
        intro c hc
        have hne : c ≠ cMax := (Finset.mem_erase.mp hc).1
        have hmem : c ∈ T := (Finset.mem_erase.mp hc).2
        exact lt_of_le_of_ne (Finset.le_max' T c hmem) hne
      obtain ⟨ws, lw, hwf, hwlen, hw0, hwlast⟩ := hT cMax hcMax_mem
      have hwsh := fact_shape hwf
      have hwpw : ws.Pairwise (· < ·) := hwsh.1
      have hwlpos : 0 < lw := hwsh.2.1
      have hwne : ws ≠ [] := by intro h; simp [h] at hwlen
      have hw0eq : ws[0]'(by omega) = a := by
        rw [List.getElem?_eq_getElem (by omega)] at hw0
        exact Option.some.inj hw0
      have hwcMax : ws.getLast hwne = cMax := by
        rw [List.getLast?_eq_some_getLast hwne] at hwlast
        exact Option.some.inj hwlast
      have hwl_lt_cMax : ws[lw]'(by omega) < cMax := by
        rw [← hwcMax, List.getLast_eq_getElem hwne]
        exact List.pairwise_iff_getElem.mp hwpw lw (ws.length - 1) (by omega) (by omega) (by omega)
      have ha_lt_wl : a < ws[lw]'(by omega) := by
        rw [← hw0eq]
        exact List.pairwise_iff_getElem.mp hwpw 0 lw (by omega) (by omega) hwlpos
      have hm_lt_cMax : m < cMax := hma.trans (ha_lt_wl.trans hwl_lt_cMax)
      -- Choose one witness nontrivial Fact for each c ∈ T'
      have hwit : ∀ c ∈ T', ∃ p : List Ω × ℕ,
          Fct p.1 p.2 ∧ p.2 + 2 ≤ p.1.length ∧ p.1[0]? = some a ∧ p.1.getLast? = some c := by
        intro c hc
        obtain ⟨zs, l, hf, hlen, h0, hlast⟩ := hT c (Finset.mem_erase.mp hc).2
        exact ⟨(zs, l), hf, hlen, h0, hlast⟩
      choose witF hwitF using hwit
      let F : Finset Ω :=
        insert m (insert a (insert (ws[lw]'(by omega))
          (T'.attach.biUnion fun c => (witF c.1 c.2).1.toFinset)))
      have hF_lt : ∀ y ∈ F, y < cMax := by
        intro y hy
        simp only [F, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach, true_and,
          Subtype.exists] at hy
        rcases hy with rfl | rfl | rfl | ⟨c, hc, hyz⟩
        · exact hm_lt_cMax
        · exact ha_lt_wl.trans hwl_lt_cMax
        · exact hwl_lt_cMax
        · have hmem : y ∈ (witF c hc).1 := List.mem_toFinset.mp hyz
          have hsh := fact_shape (hwitF c hc).1
          exact (mem_le_of_pairwise_getLast? hsh.1 (hwitF c hc).2.2.2 hmem).trans_lt (hT'_lt c hc)
      have hrefl := (fact_unfold hwlast hwf).1.2.1
      obtain ⟨h, hmono, hfix, hpin, hkeep⟩ := hrefl F hF_lt
      have hm_mem : m ∈ F := by simp [F]
      have ha_mem : a ∈ F := by simp [F]
      have hwl_mem : ws[lw]'(by omega) ∈ F := by simp [F]
      have hfix_m : h m = m := by
        apply hfix m hm_mem
        intro z hz
        have hz' : z ∈ ws := List.dropLast_subset ws hz
        exact hma.trans_le (head_le_of_pairwise_getElem? hwpw hw0 hz')
      have hpin_wl : h (ws[lw]'(by omega)) = a := by
        have hdl_len : ws.dropLast.length = ws.length - 1 := List.length_dropLast
        have ha' : ws.dropLast[0]? = some a := by
          rw [List.getElem?_eq_getElem (by omega), List.getElem_dropLast (by omega), hw0eq]
        have hb' : ws.dropLast[0 + lw]? = some (ws[lw]'(by omega)) := by
          rw [Nat.zero_add, List.getElem?_eq_getElem (by omega), List.getElem_dropLast (by omega)]
        exact hpin 0 a (ws[lw]'(by omega)) ha' hb' hwl_mem
      have hm_lt_ha : m < h a := by
        rw [← hfix_m]
        exact hmono m hm_mem a ha_mem hma
      have hha_lt_a : h a < a :=
        lt_of_lt_of_eq (hmono a ha_mem (ws[lw]'(by omega)) hwl_mem ha_lt_wl) hpin_wl
      have hcb_ha : CBRank n (h a) := hgap (h a) hm_lt_ha hha_lt_a
      -- Map T' via h into TopSpectrum (h a)
      have hT'_sub_F : ∀ c ∈ T', c ∈ F := by
        intro c hc
        have hcmem : c ∈ (witF c hc).1 := List.mem_of_getLast? (hwitF c hc).2.2.2
        simp only [F, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach, true_and,
          Subtype.exists]
        exact Or.inr (Or.inr (Or.inr ⟨c, hc, List.mem_toFinset.mpr hcmem⟩))
      have hinj : Set.InjOn h (T' : Set Ω) := by
        intro x hx y hy hxy
        rcases lt_trichotomy x y with hlt | rfl | hgt'
        · exact absurd hxy (hmono x (hT'_sub_F x hx) y (hT'_sub_F y hy) hlt).ne
        · rfl
        · exact absurd hxy.symm (hmono y (hT'_sub_F y hy) x (hT'_sub_F x hx) hgt').ne
      have himg_card : (T'.image h).card = T'.card := Finset.card_image_of_injOn hinj
      have himg_spec : ∀ d ∈ T'.image h, d ∈ TopSpectrum (h a) := by
        intro d hd
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hf, hlen, h0, hlast⟩ := hwitF c hc
        have hsub : ∀ y ∈ (witF c hc).1, y ∈ F := by
          intro y hy
          simp only [F, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach, true_and,
            Subtype.exists]
          exact Or.inr (Or.inr (Or.inr ⟨c, hc, List.mem_toFinset.mpr hy⟩))
        have hbelow : BelowR Fct cMax (witF c hc).1 (witF c hc).2 := by
          refine ⟨hf, fun d' hd' => ?_⟩
          rw [hlast] at hd'
          cases hd'
          exact hT'_lt c hc
        have hf' : Fct ((witF c hc).1.map h) (witF c hc).2 := (hkeep _ _ hbelow hsub).1
        refine ⟨(witF c hc).1.map h, (witF c hc).2, hf', by simpa using hlen, ?_, ?_⟩
        · rw [List.getElem?_map, h0]; rfl
        · rw [List.getLast?_map, hlast]; rfl
      have hle := card_topSpectrum_le_of_cbRank n hcb_ha (T'.image h) himg_spec
      omega

/-- **Finiteness of `TopSpectrum a` for finite CB rank:** if `CBRank n a`, then `TopSpectrum a`
equals a finite set `T : Finset Ω` of cardinality `≤ n`. -/
theorem exists_finset_topSpectrum_of_cbRank {n : ℕ} {a : Ω} (ha : CBRank n a) :
    ∃ T : Finset Ω, (∀ c, c ∈ T ↔ c ∈ TopSpectrum a) ∧ T.card ≤ n := by
  have hfin : (TopSpectrum a).Finite := by
    by_contra hinf
    have hinf' : (TopSpectrum a).Infinite := hinf
    obtain ⟨T, hTsub, hTcard⟩ := hinf'.exists_subset_card_eq (n + 1)
    have hle := card_topSpectrum_le_of_cbRank n ha T (fun c hc => hTsub hc)
    omega
  refine ⟨hfin.toFinset, fun c => Set.Finite.mem_toFinset hfin, ?_⟩
  exact card_topSpectrum_le_of_cbRank n ha hfin.toFinset (fun c hc => (Set.Finite.mem_toFinset hfin).mp hc)

/-- **Isolated-Limit Top Uniqueness:** if `CBRank 1 a` (in particular, if `a` is an isolated
limit), then all nontrivial `SubtleOmega.Fact`s starting at `a` have the exact same top. -/
theorem unique_top_of_cbRank_one {a c₁ c₂ : Ω} (ha : CBRank 1 a)
    (h1 : c₁ ∈ TopSpectrum a) (h2 : c₂ ∈ TopSpectrum a) : c₁ = c₂ := by
  by_contra hne
  have hcard : ({c₁, c₂} : Finset Ω).card = 2 := Finset.card_pair hne
  have hle := card_topSpectrum_le_of_cbRank 1 ha {c₁, c₂} (by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption)
  omega

/-- Every strictly increasing list of length `l + 1` (`0 < l`) is trivially a `SubtleOmega.Fact`. -/
theorem fact_trivial_of_length_eq_succ {zs : List Ω} {l : ℕ}
    (hpw : zs.Pairwise (· < ·)) (hlpos : 0 < l) (hlen : zs.length = l + 1) : Fct zs l := by
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  let c : Ω := zs.getLast hne
  have hlast : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
  have hsh : Shape zs l := ⟨hpw, hlpos, by omega⟩
  have hrefl : Refl (BelowR Fct c) zs.dropLast c l := by
    intro F _
    refine ⟨id, fun _ _ _ _ h => h, fun _ _ _ => rfl, ?_, fun ys m hys _ => by simpa using hys⟩
    intro i a b _ hb _
    have hdl : zs.dropLast.length = l := by rw [List.length_dropLast, hlen]; omega
    have hlt : i + l < zs.dropLast.length := (List.getElem?_eq_some_iff.mp hb).1
    omega
  have hptr : l = 3 → zs.length = 6 →
      Shape (zs.drop 3) 1 ∧ Refl (BelowR Fct c) (zs.drop 3).dropLast c 1 := by
    intro h3 h6
    omega
  have hns : ¬ Suitable zs l := by
    rintro ⟨h2l, hl2⟩
    omega
  exact fact_of_basic hlast ⟨hsh, hrefl, hptr⟩ hns

end CBRankTopSpectrum

/-! ### 2. Exact `Ordinal.{0}` Classification at `ω`, `CBRank` Below `ω^ω`, and Top-Lift Refutation -/

section OrdinalExactness

/-- `CBRank` is invariant under left ordinal addition for positive right summands. -/
theorem cbRank_add_left :
    ∀ (n : ℕ) (γ β : Ordinal.{0}), (0 : Ordinal.{0}) < β → CBRank n β → CBRank n (γ + β)
  | 0, γ, β, hβpos, hβ => by
    rcases hβ with hmin | ⟨r, hcov⟩
    · exact absurd hβpos (hmin 0)
    · right
      refine ⟨γ + r, ?_⟩
      refine ⟨(add_lt_add_iff_left γ).mpr hcov.lt, fun u hu1 hu2 => ?_⟩
      have hγu : γ ≤ u := le_self_add.trans hu1.le
      have hsub_gt : r < u - γ := by
        have h1 : γ + r < γ + (u - γ) := by rwa [Ordinal.add_sub_cancel_of_le hγu]
        exact (add_lt_add_iff_left γ).mp h1
      have hsub_lt : u - γ < β := by
        have h2 : γ + (u - γ) < γ + β := by rwa [Ordinal.add_sub_cancel_of_le hγu]
        exact (add_lt_add_iff_left γ).mp h2
      exact hcov.2 hsub_gt hsub_lt
  | n + 1, γ, β, hβpos, hβ => by
    rcases hβ with hβn | ⟨m, hmβ, hgap⟩
    · exact Or.inl (cbRank_add_left n γ β hβpos hβn)
    · right
      refine ⟨γ + m, (add_lt_add_iff_left γ).mpr hmβ, fun x hx1 hx2 => ?_⟩
      have hγx : γ ≤ x := le_self_add.trans hx1.le
      have hsub_gt : m < x - γ := by
        have h1 : γ + m < γ + (x - γ) := by rwa [Ordinal.add_sub_cancel_of_le hγx]
        exact (add_lt_add_iff_left γ).mp h1
      have hsub_lt : x - γ < β := by
        have h2 : γ + (x - γ) < γ + β := by rwa [Ordinal.add_sub_cancel_of_le hγx]
        exact (add_lt_add_iff_left γ).mp h2
      have hsub_pos : (0 : Ordinal.{0}) < x - γ := (zero_le (a := m)).trans_lt hsub_gt
      have hcb : CBRank n (γ + (x - γ)) := cbRank_add_left n γ (x - γ) hsub_pos (hgap (x - γ) hsub_gt hsub_lt)
      rwa [Ordinal.add_sub_cancel_of_le hγx] at hcb

/-- Every ordinal strictly below `ω ^ (n : Ordinal.{0})` has finite Cantor-Bendixson rank `≤ n`. -/
theorem cbRank_lt_omega_pow :
    ∀ (n : ℕ) (α : Ordinal.{0}), α < (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) → CBRank n α
  | 0, α, hα => by
    rw [Nat.cast_zero, Ordinal.opow_zero, Order.lt_one_iff] at hα
    subst hα
    exact Or.inl fun x hx => not_lt_of_ge (zero_le (a := x)) hx
  | n + 1, α, hα => by
    have hpow_pos : (0 : Ordinal.{0}) < (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) :=
      Ordinal.opow_pos _ Ordinal.omega0_pos
    have hpow_ne : (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) ≠ 0 := hpow_pos.ne'
    let q := α / ((ω : Ordinal.{0}) ^ (n : Ordinal.{0}))
    let r := α % ((ω : Ordinal.{0}) ^ (n : Ordinal.{0}))
    have hqr : (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) * q + r = α := Ordinal.div_add_mod α _
    have hr_lt : r < (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) := Ordinal.mod_lt α hpow_ne
    have hq_lt : q < (ω : Ordinal.{0}) := by
      have hmul : (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) * q <
          (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) * (ω : Ordinal.{0}) := by
        calc (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) * q
            ≤ (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) * q + r := le_self_add
          _ = α := hqr
          _ < (ω : Ordinal.{0}) ^ ((n + 1 : ℕ) : Ordinal.{0}) := hα
          _ = (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) * (ω : Ordinal.{0}) := by
              rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
      exact (mul_lt_mul_iff_right₀ hpow_pos).mp hmul
    rcases eq_or_lt_of_le (zero_le (a := r)) with hr0 | hrpos
    · -- r = 0, so α = ω^n * q with q < ω
      have hαeq : α = (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) * q := by
        rw [← hqr, ← hr0, add_zero]
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hq_lt
      rw [hk] at hαeq
      cases k with
      | zero =>
        rw [Nat.cast_zero, mul_zero] at hαeq
        subst hαeq
        exact cbRank_mono (Nat.zero_le _) (Or.inl fun x hx => not_lt_of_ge (zero_le (a := x)) hx)
      | succ k =>
        right
        let m : Ordinal.{0} := (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) * (k : Ordinal.{0})
        have hmα : m < α := by
          rw [hαeq]
          exact (mul_lt_mul_iff_right₀ hpow_pos).mpr (Nat.cast_lt.mpr (Nat.lt_succ_self k))
        refine ⟨m, hmα, fun x hmx hxα => ?_⟩
        have hsub_pos : (0 : Ordinal.{0}) < x - m := by
          have h1 : m + 0 < m + (x - m) := by rw [add_zero, Ordinal.add_sub_cancel_of_le hmx.le]; exact hmx
          exact (add_lt_add_iff_left m).mp h1
        have hsub_lt : x - m < (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) := by
          have h1 : m + (x - m) < m + (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) := by
            rw [Ordinal.add_sub_cancel_of_le hmx.le]
            simpa [m, hαeq, Nat.cast_add, Nat.cast_one, mul_add, mul_one] using hxα
          exact (add_lt_add_iff_left m).mp h1
        have hcb := cbRank_add_left n m (x - m) hsub_pos (cbRank_lt_omega_pow n (x - m) hsub_lt)
        rwa [Ordinal.add_sub_cancel_of_le hmx.le] at hcb
    · -- 0 < r < ω^n
      have hcb_r : CBRank n r := cbRank_lt_omega_pow n r hr_lt
      have hcb := cbRank_add_left n ((ω : Ordinal.{0}) ^ (n : Ordinal.{0}) * q) r hrpos hcb_r
      rw [hqr] at hcb
      exact Or.inl hcb

/-- Every ordinal strictly below `ω ^ ω` has some finite Cantor-Bendixson rank. -/
theorem exists_cbRank_of_lt_omega_pow_omega {α : Ordinal.{0}}
    (hα : α < (ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) : ∃ n : ℕ, CBRank n α := by
  have h1 : (1 : Ordinal.{0}) < (ω : Ordinal.{0}) := Ordinal.one_lt_omega0
  rcases eq_or_lt_of_le (zero_le (a := α)) with hα0 | hαpos
  · rw [← hα0]
    exact ⟨0, Or.inl fun x hx => not_lt_of_ge (zero_le (a := x)) hx⟩
  · have hlog : Ordinal.log (ω : Ordinal.{0}) α < (ω : Ordinal.{0}) :=
      (Ordinal.lt_opow_iff_log_lt h1 hαpos.ne').mp hα
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hlog
    have hlt : α < (ω : Ordinal.{0}) ^ ((n + 1 : ℕ) : Ordinal.{0}) := by
      have h1' : Ordinal.log (ω : Ordinal.{0}) α < ((n + 1 : ℕ) : Ordinal.{0}) := by
        rw [hn]
        exact Nat.cast_lt.mpr (Nat.lt_succ_self n)
      exact (Ordinal.lt_opow_iff_log_lt h1 hαpos.ne').mpr h1'
    exact ⟨n + 1, cbRank_lt_omega_pow (n + 1) α hlt⟩

/-- **Top-Spectrum Cardinality Bound Below `ω ^ n`:** every `α < ω ^ n` has at most `n`
distinct tops of nontrivial `SubtleOmega.Fact`s starting at `α`. -/
theorem card_topSpectrum_le_of_lt_omega_pow {n : ℕ} {α : Ordinal.{0}}
    (hα : α < (ω : Ordinal.{0}) ^ (n : Ordinal.{0})) (T : Finset Ordinal.{0})
    (hT : ∀ c ∈ T, c ∈ TopSpectrum α) : T.card ≤ n :=
  card_topSpectrum_le_of_cbRank n (cbRank_lt_omega_pow n α hα) T hT

/-- Helper: `r ⋖ r + 1` in `Ordinal.{0}`. -/
private theorem ordinal_covBy_add_one (r : Ordinal.{0}) : r ⋖ r + 1 := by
  refine ⟨Order.lt_add_one_iff.mpr le_rfl, fun u hu1 hu2 => ?_⟩
  exact not_lt_of_ge (Order.add_one_le_iff.mpr hu1) hu2

/-- On `Ordinal.{0}`, every nontrivial `SubtleOmega.Fact zs l` starts at `≥ ω`. -/
theorem omega_le_head_of_nontrivial_fact {zs : List Ordinal.{0}} {l : ℕ}
    (hf : Fct zs l) (hlen : l + 2 ≤ zs.length) : (ω : Ordinal.{0}) ≤ zs[0]'(by omega) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hlt
  cases k with
  | zero =>
    apply not_min_head_of_fact hf hlen
    intro x hx
    rw [hk, Nat.cast_zero] at hx
    exact not_lt_of_ge (zero_le (a := x)) hx
  | succ k =>
    apply not_covBy_head_of_fact hf hlen (k : Ordinal.{0})
    rw [hk, Nat.cast_add, Nat.cast_one]
    exact ordinal_covBy_add_one (k : Ordinal.{0})

/-- On `Ordinal.{0}`, every nontrivial `SubtleOmega.Fact zs l` has top `≥ ω + 2`. -/
theorem omega_add_two_le_top_of_nontrivial_fact {zs : List Ordinal.{0}} {l : ℕ}
    (hf : Fct zs l) (hlen : l + 2 ≤ zs.length) :
    (ω : Ordinal.{0}) + 2 ≤ zs.getLast (by intro h; simp [h] at hlen) := by
  have hsh := fact_shape hf
  have hpw := hsh.1
  have hlpos : 0 < l := hsh.2.1
  have h0 : (ω : Ordinal.{0}) ≤ zs[0]'(by omega) := omega_le_head_of_nontrivial_fact hf hlen
  have h01 : zs[0]'(by omega) < zs[1]'(by omega) :=
    List.pairwise_iff_getElem.mp hpw 0 1 (by omega) (by omega) (by omega)
  have h12 : zs[1]'(by omega) < zs[2]'(by omega) :=
    List.pairwise_iff_getElem.mp hpw 1 2 (by omega) (by omega) (by omega)
  have h1 : (ω : Ordinal.{0}) + 1 ≤ zs[1]'(by omega) := by
    simpa using Order.add_one_le_iff.mpr (h0.trans_lt h01)
  have h2 : (ω : Ordinal.{0}) + 2 ≤ zs[2]'(by omega) := by
    have : (ω : Ordinal.{0}) + 1 + 1 ≤ zs[2]'(by omega) := by
      simpa using Order.add_one_le_iff.mpr (h1.trans_lt h12)
    simpa [add_assoc, one_add_one_eq_two] using this
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  rw [List.getLast_eq_getElem hne]
  rcases eq_or_lt_of_le (show 2 ≤ zs.length - 1 by omega) with heq | hlt
  · simpa [← heq] using h2
  · exact h2.trans (List.pairwise_iff_getElem.mp hpw 2 (zs.length - 1) (by omega) (by omega) hlt).le

/-- **Exact Existence at `ω`:** `Fact [ω, ω + 1, ω + 2] 1` holds unconditionally in ZFC. -/
theorem fact_omega_triple :
    Fct ([(ω : Ordinal.{0}), (ω : Ordinal.{0}) + 1, (ω : Ordinal.{0}) + 2]) 1 := by
  let zs : List Ordinal.{0} := [(ω : Ordinal.{0}), (ω : Ordinal.{0}) + 1, (ω : Ordinal.{0}) + 2]
  have hlast : zs.getLast? = some ((ω : Ordinal.{0}) + 2) := rfl
  have h01 : (ω : Ordinal.{0}) < (ω : Ordinal.{0}) + 1 := Order.lt_add_one_iff.mpr le_rfl
  have h12 : (ω : Ordinal.{0}) + 1 < (ω : Ordinal.{0}) + 2 :=
    (add_lt_add_iff_left (ω : Ordinal.{0})).mpr (by norm_num)
  have hsh : Shape zs 1 := by
    refine ⟨?_, Nat.zero_lt_one, by decide⟩
    simp [zs, h01, h12, h01.trans h12]
  have hrefl : Refl (BelowR Fct ((ω : Ordinal.{0}) + 2)) zs.dropLast ((ω : Ordinal.{0}) + 2) 1 := by
    intro F hFlt
    let Ffin : Finset Ordinal.{0} := F.filter (fun x => x < (ω : Ordinal.{0}))
    let m : Ordinal.{0} :=
      if hne : Ffin.Nonempty then Ffin.max' hne + 1 else 0
    have hm_lt_omega : m < (ω : Ordinal.{0}) := by
      dsimp only [m]
      split_ifs with hne
      · have hmax : Ffin.max' hne < (ω : Ordinal.{0}) :=
          (Finset.mem_filter.mp (Finset.max'_mem Ffin hne)).2
        obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hmax
        rw [hk, ← Nat.cast_one, ← Nat.cast_add]
        exact Ordinal.natCast_lt_omega0 (k + 1)
      · exact Ordinal.omega0_pos
    have hlt_m : ∀ x ∈ F, x < (ω : Ordinal.{0}) → x < m := by
      intro x hx hxo
      have hxfin : x ∈ Ffin := Finset.mem_filter.mpr ⟨hx, hxo⟩
      have hne : Ffin.Nonempty := ⟨x, hxfin⟩
      dsimp only [m]
      rw [dif_pos hne]
      exact (Finset.le_max' Ffin x hxfin).trans_lt (Order.lt_add_one_iff.mpr le_rfl)
    let h : Ordinal.{0} → Ordinal.{0} := fun x =>
      if x < (ω : Ordinal.{0}) then x
      else if x = (ω : Ordinal.{0}) then m
      else (ω : Ordinal.{0})
    have hF_le : ∀ x ∈ F, x ≤ (ω : Ordinal.{0}) + 1 := by
      intro x hx
      have hlt : x < (ω : Ordinal.{0}) + 1 + 1 := by
        simpa [add_assoc, one_add_one_eq_two] using hFlt x hx
      exact Order.lt_add_one_iff.mp hlt
    have hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y := by
      intro x hx y hy hxy
      by_cases hxo : x < (ω : Ordinal.{0})
      · by_cases hyo : y < (ω : Ordinal.{0})
        · dsimp only [h]; rw [if_pos hxo, if_pos hyo]; exact hxy
        · by_cases hyeq : y = (ω : Ordinal.{0})
          · dsimp only [h]; rw [if_pos hxo, if_neg hyo, if_pos hyeq]; exact hlt_m x hx hxo
          · dsimp only [h]; rw [if_pos hxo, if_neg hyo, if_neg hyeq]; exact hxo
      · have hxge : (ω : Ordinal.{0}) ≤ x := not_lt.mp hxo
        have hyo : ¬ y < (ω : Ordinal.{0}) := not_lt.mpr (hxge.trans hxy.le)
        have hyeq : y ≠ (ω : Ordinal.{0}) := (hxge.trans_lt hxy).ne'
        have hxeq : x = (ω : Ordinal.{0}) := by
          have hyle : y ≤ (ω : Ordinal.{0}) + 1 := hF_le y hy
          have hxl : x < (ω : Ordinal.{0}) + 1 := hxy.trans_le hyle
          exact le_antisymm (Order.lt_add_one_iff.mp hxl) hxge
        dsimp only [h]; rw [if_neg hxo, if_pos hxeq, if_neg hyo, if_neg hyeq]
        exact hm_lt_omega
    have hfix : ∀ y ∈ F, (∀ z ∈ zs.dropLast, y < z) → h y = y := by
      intro y _ hyz
      have hyo : y < (ω : Ordinal.{0}) := hyz (ω : Ordinal.{0}) (by simp [zs])
      simp [h, hyo]
    have hpin : ∀ i a b, zs.dropLast[i]? = some a → zs.dropLast[i + 1]? = some b →
        b ∈ F → h b = a := by
      intro i a b ha hb _
      have hdl : zs.dropLast = [(ω : Ordinal.{0}), (ω : Ordinal.{0}) + 1] := rfl
      rw [hdl] at ha hb
      rcases i with _ | i
      · simp at ha hb
        subst ha; subst hb
        simp [h, not_lt.mpr h01.le, h01.ne']
      · simp at hb
    have hkeep : ∀ ys k, BelowR Fct ((ω : Ordinal.{0}) + 2) ys k → (∀ y ∈ ys, y ∈ F) →
        BelowR Fct ((ω : Ordinal.{0}) + 2) (ys.map h) k := by
      intro ys k ⟨hyf, hylt⟩ hysF
      have hysh := fact_shape hyf
      have hlen_le : ys.length ≤ k + 1 := by
        by_contra hgt
        push Not at hgt
        have hge := omega_add_two_le_top_of_nontrivial_fact hyf (by omega)
        have hne : ys ≠ [] := by intro he; simp [he] at hgt
        have hlt := hylt (ys.getLast hne) (List.getLast?_eq_some_getLast hne)
        exact not_lt_of_ge hge hlt
      have hlen_eq : ys.length = k + 1 := by have := hysh.2.2; omega
      have hpw' : (ys.map h).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact hysh.1.imp_of_mem fun {a b} ha hb hab => hmono a (hysF a ha) b (hysF b hb) hab
      have hf' : Fct (ys.map h) k :=
        fact_trivial_of_length_eq_succ hpw' hysh.2.1 (by simp [hlen_eq])
      refine ⟨hf', fun d hd => ?_⟩
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ ys, h y = d := by
        have hmem := List.mem_of_getLast? hd
        exact List.mem_map.mp hmem
      have hhy : h y ≤ (ω : Ordinal.{0}) := by
        dsimp only [h]
        split_ifs with h1 h2
        · exact h1.le
        · exact hm_lt_omega.le
        · exact le_rfl
      exact hhy.trans_lt (h01.trans h12)
    exact ⟨h, hmono, hfix, hpin, hkeep⟩
  exact fact_of_basic hlast ⟨hsh, hrefl, by omega⟩ (by rintro ⟨-, h⟩; omega)

/-- **Exact Uniqueness of Nontrivial `Fact`s at `ω`:** `[ω, ω + 1, ω + 2]` (with `l = 1`) is
the unique nontrivial `SubtleOmega.Fact` starting at `ω`. -/
theorem omega_unique_nontrivial_fact {zs : List Ordinal.{0}} {l : ℕ}
    (hf : Fct zs l) (hlen : l + 2 ≤ zs.length) (h0 : zs[0]? = some (ω : Ordinal.{0})) :
    zs = [(ω : Ordinal.{0}), (ω : Ordinal.{0}) + 1, (ω : Ordinal.{0}) + 2] ∧ l = 1 := by
  have hcb1 : CBRank 1 (ω : Ordinal.{0}) := by
    right
    refine ⟨0, Ordinal.omega0_pos, fun x hx0 hxo => ?_⟩
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hxo
    cases k with
    | zero => exact absurd hx0 (lt_irrefl 0)
    | succ k =>
      right
      refine ⟨(k : Ordinal.{0}), ?_⟩
      rw [Nat.cast_add, Nat.cast_one]
      exact ordinal_covBy_add_one (k : Ordinal.{0})
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  let top := zs.getLast hne
  have htop_mem : top ∈ TopSpectrum (ω : Ordinal.{0}) :=
    ⟨zs, l, hf, hlen, h0, List.getLast?_eq_some_getLast hne⟩
  have homega_mem : (ω : Ordinal.{0}) + 2 ∈ TopSpectrum (ω : Ordinal.{0}) :=
    ⟨[(ω : Ordinal.{0}), (ω : Ordinal.{0}) + 1, (ω : Ordinal.{0}) + 2], 1,
      fact_omega_triple, by decide, rfl, rfl⟩
  have htop_eq : top = (ω : Ordinal.{0}) + 2 := unique_top_of_cbRank_one hcb1 htop_mem homega_mem
  have hsh := fact_shape hf
  have hpw : zs.Pairwise (· < ·) := hsh.1
  have hlpos : 0 < l := hsh.2.1
  have hz0 : zs[0]'(by omega) = (ω : Ordinal.{0}) := by
    rw [List.getElem?_eq_getElem (by omega)] at h0
    exact Option.some.inj h0
  -- Every zs[j] is at least ω + j, and zs[zs.length - 1] = ω + 2, so zs.length = 3 and l = 1
  have hstep : ∀ j, (hj : j < zs.length) → (ω : Ordinal.{0}) + (j : Ordinal.{0}) ≤ zs[j]'hj := by
    intro j
    induction j with
    | zero => intro _; simp [hz0]
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hlt : zs[j]'(by omega) < zs[j + 1]'hj :=
        List.pairwise_iff_getElem.mp hpw j (j + 1) (by omega) hj (Nat.lt_succ_self j)
      have h1 : (ω : Ordinal.{0}) + (j : Ordinal.{0}) + 1 ≤ zs[j + 1]'hj :=
        Order.add_one_le_iff.mpr (hprev.trans_lt hlt)
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h1
  have hlen3 : zs.length = 3 := by
    by_contra hne3
    have hge4 : 4 ≤ zs.length := by omega
    have h3 : (ω : Ordinal.{0}) + (3 : ℕ) ≤ zs[3]'(by omega) := hstep 3 (by omega)
    have hle_top : zs[3]'(by omega) ≤ (ω : Ordinal.{0}) + 2 := by
      rw [← htop_eq]
      exact mem_le_of_pairwise_getLast? hpw (List.getLast?_eq_some_getLast hne) (List.getElem_mem _)
    have h32 : (ω : Ordinal.{0}) + (3 : Ordinal.{0}) ≤ (ω : Ordinal.{0}) + (2 : Ordinal.{0}) := by
      simpa using h3.trans hle_top
    have : (3 : Ordinal.{0}) ≤ (2 : Ordinal.{0}) := (add_le_add_iff_left (ω : Ordinal.{0})).mp h32
    norm_num at this
  have hl1 : l = 1 := by omega
  have hz2 : zs[2]'(by omega) = (ω : Ordinal.{0}) + 2 := by
    rw [← htop_eq]
    change zs[2]'(by omega) = zs.getLast hne
    rw [List.getLast_eq_getElem hne]
    congr 1; omega
  have hz1 : zs[1]'(by omega) = (ω : Ordinal.{0}) + 1 := by
    have hge : (ω : Ordinal.{0}) + (1 : Ordinal.{0}) ≤ zs[1]'(by omega) := by
      simpa using hstep 1 (by omega)
    have hlt : zs[1]'(by omega) < (ω : Ordinal.{0}) + (1 : Ordinal.{0}) + 1 := by
      have h12 : zs[1]'(by omega) < zs[2]'(by omega) :=
        List.pairwise_iff_getElem.mp hpw 1 2 (by omega) (by omega) (by omega)
      simpa [hz2, add_assoc, one_add_one_eq_two] using h12
    exact le_antisymm (Order.lt_add_one_iff.mp hlt) hge
  refine ⟨?_, hl1⟩
  rcases zs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · simp at hlen3
  · simp at hlen3
  · simp at hlen3
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hz0 hz1 hz2
    rw [hz0, hz1, hz2]
  · simp at hlen3

/-- **Refutation of Top-Lift at `ω`:** for every `c > ω + 2`, `¬ Fact [ω, ω + 1, c] 1`. -/
theorem not_fact_omega_triple_top_lift {c : Ordinal.{0}} (hc : (ω : Ordinal.{0}) + 2 < c) :
    ¬ Fct ([(ω : Ordinal.{0}), (ω : Ordinal.{0}) + 1, c]) 1 := by
  intro hf
  have huniq := (omega_unique_nontrivial_fact hf (by simp) rfl).1
  have h2 := congrArg (fun l => l[2]?) huniq
  simp at h2
  exact hc.ne' h2

/-- **Refutation of General Step-1 Top-Lift Preservation:** `Fact (xs ++ [b]) 1` does NOT imply
`Fact (xs ++ [c]) 1` for `b < c` in `SubtleOmega.Fact`. -/
theorem not_general_step_one_top_lift :
    ¬ (∀ (xs : List Ordinal.{0}) (b c : Ordinal.{0}),
        Fct (xs ++ [b]) 1 → b < c → Fct (xs ++ [c]) 1) := by
  intro hall
  have hc : (ω : Ordinal.{0}) + 2 < (ω : Ordinal.{0}) + 3 := by
    have h1 : (2 : Ordinal.{0}) < (3 : Ordinal.{0}) := by norm_num
    exact (add_lt_add_iff_left (ω : Ordinal.{0})).mpr h1
  exact not_fact_omega_triple_top_lift hc
    (hall [(ω : Ordinal.{0}), (ω : Ordinal.{0}) + 1] ((ω : Ordinal.{0}) + 2) ((ω : Ordinal.{0}) + 3)
      fact_omega_triple hc)

end OrdinalExactness

/-! ### 3. Finite-CB-Rank Top Pinning for `PosCopy` and `PosCovers` -/

section FiniteRankTopPinning

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Any strictly monotone self-map on a finite subset of a linear order is the identity on it. -/
theorem strictMonoOn_finset_eq_id {T : Finset Ω} {f : Ω → Ω}
    (hmono : ∀ x ∈ T, ∀ y ∈ T, x < y → f x < f y)
    (hmap : ∀ x ∈ T, f x ∈ T) : ∀ x ∈ T, f x = x := by
  -- Proof by well-founded induction on `x` (downward/upward) or strong induction on `T.card`
  -- Using `T.card` induction via `T.min'`
  revert f
  induction hcard : T.card generalizing T with
  | zero =>
    intro f _ _ x hx
    exact absurd hx (Finset.card_eq_zero.mp hcard ▸ Finset.notMem_empty x)
  | succ k ih =>
    intro f hmono hmap
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let m := T.min' hne
    have hm_mem : m ∈ T := Finset.min'_mem T hne
    have hm_le : ∀ y ∈ T, m ≤ y := fun y hy => Finset.min'_le T y hy
    have hfm : f m = m := by
      by_contra hne_m
      have hgt : m < f m := lt_of_le_of_ne (hm_le (f m) (hmap m hm_mem)) (Ne.symm hne_m)
      -- Then f maps T injectively into T.erase m, contradicting cardinality
      have hsub : T.image f ⊆ T.erase m := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        refine Finset.mem_erase.mpr ⟨?_, hmap y hy⟩
        rcases eq_or_lt_of_le (hm_le y hy) with rfl | hmy
        · exact hgt.ne'
        · exact (hgt.trans (hmono m hm_mem y hy hmy)).ne'
      have hinj : Set.InjOn f (T : Set Ω) := by
        intro x hx y hy hxy
        rcases lt_trichotomy x y with hlt | rfl | hgt'
        · exact absurd hxy (hmono x hx y hy hlt).ne
        · rfl
        · exact absurd hxy.symm (hmono y hy x hx hgt').ne
      have hle_card := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hm_mem] at hle_card
      omega
    let T' := T.erase m
    have hT'_card : T'.card = k := by rw [Finset.card_erase_of_mem hm_mem, hcard]; omega
    have hT'_map : ∀ x ∈ T', f x ∈ T' := by
      intro x hx
      have hxne : x ≠ m := (Finset.mem_erase.mp hx).1
      have hxmem : x ∈ T := (Finset.mem_erase.mp hx).2
      have hmx : m < x := lt_of_le_of_ne (hm_le x hxmem) (Ne.symm hxne)
      refine Finset.mem_erase.mpr ⟨?_, hmap x hxmem⟩
      rw [← hfm]
      exact (hmono m hm_mem x hxmem hmx).ne'
    have hT'_mono : ∀ x ∈ T', ∀ y ∈ T', x < y → f x < f y :=
      fun x hx y hy hxy => hmono x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hxy
    have hT'_id := ih hT'_card hT'_mono hT'_map
    intro x hx
    by_cases hxm : x = m
    · rw [hxm, hfm]
    · exact hT'_id x (Finset.mem_erase.mpr ⟨hxm, hx⟩)

/-- **Finite-CB-Rank Witness Hull Top Pinning:** for any `a` with `CBRank n a`, there exists a
finite witness hull `W : Finset Ω` (containing one nontrivial `Fact` witness for each top in
`TopSpectrum a`) such that for every `q > a`, every `F ⊇ W`, and every `PosCopy q F f`, `f`
fixes every `c ∈ TopSpectrum a`. -/
theorem exists_witness_hull_pinning_topSpectrum_of_cbRank {n : ℕ} {a : Ω} (ha : CBRank n a) :
    ∃ W : Finset Ω,
      (∀ c ∈ TopSpectrum a, c ∈ W) ∧
      ∀ (q : Ω), a < q → ∀ (F : Finset Ω), W ⊆ F → ∀ (f : Ω → Ω), PosCopy q F f →
        ∀ c ∈ TopSpectrum a, f c = c := by
  obtain ⟨T, hT_iff, -⟩ := exists_finset_topSpectrum_of_cbRank ha
  have hwit : ∀ c ∈ T, ∃ p : List Ω × ℕ,
      Fct p.1 p.2 ∧ p.2 + 2 ≤ p.1.length ∧ p.1[0]? = some a ∧ p.1.getLast? = some c := by
    intro c hc
    obtain ⟨zs, l, hf, hlen, h0, hlast⟩ := (hT_iff c).mp hc
    exact ⟨(zs, l), hf, hlen, h0, hlast⟩
  choose witF hwitF using hwit
  let W : Finset Ω := T.attach.biUnion fun c => (witF c.1 c.2).1.toFinset
  refine ⟨W, ?_, ?_⟩
  · intro c hc
    have hcT : c ∈ T := (hT_iff c).mpr hc
    have hcmem : c ∈ (witF c hcT).1 := List.mem_of_getLast? (hwitF c hcT).2.2.2
    simp only [W, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨c, hcT, List.mem_toFinset.mpr hcmem⟩
  · intro q haq F hWF f hf
    have hT_sub_F : ∀ c ∈ T, c ∈ F := fun c hc => hWF (by
      have hcmem : c ∈ (witF c hc).1 := List.mem_of_getLast? (hwitF c hc).2.2.2
      simp only [W, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨c, hc, List.mem_toFinset.mpr hcmem⟩)
    have hmap : ∀ c ∈ T, f c ∈ T := by
      intro c hc
      obtain ⟨hfact, hlen, h0, hlast⟩ := hwitF c hc
      have hsub : ∀ y ∈ (witF c hc).1, y ∈ F := fun y hy => hWF (by
        simp only [W, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨c, hc, List.mem_toFinset.mpr hy⟩)
      have ha_mem : a ∈ F := hsub a (List.mem_of_getElem? h0)
      have hfa : f a = a := hf.2.1 a ha_mem haq
      have hfact' : Fct ((witF c hc).1.map f) (witF c hc).2 := hf.2.2 _ _ hsub hfact
      apply (hT_iff (f c)).mpr
      refine ⟨(witF c hc).1.map f, (witF c hc).2, hfact', by simpa using hlen, ?_, ?_⟩
      · rw [List.getElem?_map, h0, Option.map_some, hfa]
      · rw [List.getLast?_map, hlast, Option.map_some]
    have hmono : ∀ x ∈ T, ∀ y ∈ T, x < y → f x < f y :=
      fun x hx y hy hxy => hf.1 x (hT_sub_F x hx) y (hT_sub_F y hy) hxy
    have hid := strictMonoOn_finset_eq_id hmono hmap
    intro c hc
    exact hid c ((hT_iff c).mpr hc)

/-- **`PosCovers` Upper Bound on Finite-CB-Rank Top Spectra:** if `PosCovers q B` holds and
`a < q` has `CBRank n a`, then every top `c ∈ TopSpectrum a` satisfies `c < B`. -/
theorem topSpectrum_lt_of_posCovers_of_cbRank {n : ℕ} {a q B : Ω}
    (ha : CBRank n a) (haq : a < q) (hcov : PosCovers q B) :
    ∀ c ∈ TopSpectrum a, c < B := by
  obtain ⟨W, hW_sub, hW_pin⟩ := exists_witness_hull_pinning_topSpectrum_of_cbRank ha
  obtain ⟨f, hcopy, hlt⟩ := hcov W
  intro c hc
  rw [← hW_pin q haq W (Finset.Subset.refl W) f hcopy c hc]
  exact hlt c (hW_sub c hc)

/-- **Infinite-CB-Rank Floor for Unpinned / Escaping Tops on `Ordinal.{0}`:** if `PosCovers q B`
holds and some `a < q` has a nontrivial `Fact` top `c ≥ B`, then `ω ^ ω ≤ a`. -/
theorem omega_pow_omega_le_head_of_escaping_top {a q B c : Ordinal.{0}}
    (haq : a < q) (hcov : PosCovers q B) (hc : c ∈ TopSpectrum a) (hBc : B ≤ c) :
    (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) ≤ a := by
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn⟩ := exists_cbRank_of_lt_omega_pow_omega hlt
  exact not_lt_of_ge hBc (topSpectrum_lt_of_posCovers_of_cbRank hn haq hcov c hc)

end FiniteRankTopPinning

/-! ### 4. All-Stride (`l ≥ 1`) `covBy`-Block Closure and Finite-Rank Step-1 Discharge -/

section AllStrideCovBlock

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Contiguous `covBy`-chain inside `F` starting at `q`. -/
inductive CovBlock (q : Ω) (F : Finset Ω) : Ω → Prop
  | base (hq : q ∈ F) : CovBlock q F q
  | step {a b : Ω} (ha : CovBlock q F a) (hb : b ∈ F) (hcov : a ⋖ b) : CovBlock q F b

theorem covBlock_ge {q : Ω} {F : Finset Ω} {x : Ω} (hx : CovBlock q F x) : q ≤ x := by
  induction hx with
  | base _ => exact le_rfl
  | step _ _ hcov ih => exact ih.trans hcov.lt.le

/-- **All-Stride `covBy`-Block Closure:** for EVERY stride `l ≥ 1`, if `Fact ys l` holds with
`ys ⊆ F`, `i + l + 2 < ys.length`, `ys[i] ⋖ ys[i + 1]`, and `CovBlock q F (ys[i + l])`, then
`CovBlock q F (ys[i + 1 + l])`. -/
theorem fact_covBy_step_in_covBlock_all_strides {q : Ω} {F : Finset Ω} {ys : List Ω} {l i : ℕ}
    (hf : Fct ys l) (hys : ∀ y ∈ ys, y ∈ F) (hi : i + l + 2 < ys.length)
    (hcov : ys[i]'(by omega) ⋖ ys[i + 1]'(by omega))
    (hin : CovBlock q F (ys[i + l]'(by omega))) :
    CovBlock q F (ys[i + 1 + l]'(by omega)) :=
  CovBlock.step hin (hys _ (List.getElem_mem _)) (covBy_shift_of_fact hf hi hcov)

/-- Iterated all-stride `covBy`-block closure for any `k : ℕ` with `i + k * l + 2 < ys.length`. -/
theorem fact_covBy_iter_in_covBlock_all_strides {q : Ω} {F : Finset Ω} {ys : List Ω} {l i k : ℕ}
    (hf : Fct ys l) (hys : ∀ y ∈ ys, y ∈ F) (hk : i + k * l + 2 < ys.length)
    (hcov : ys[i]'(by omega) ⋖ ys[i + 1]'(by omega))
    (hin : CovBlock q F (ys[i + k * l]'(by omega))) :
    CovBlock q F (ys[i + 1 + k * l]'(by omega)) :=
  CovBlock.step hin (hys _ (List.getElem_mem _)) (covBy_iter_shift_of_fact hf k hk hcov)

/-- Block-reset map fixing `CovBlock q F` and agreeing with `f` outside it. -/
noncomputable def resetBlock (q : Ω) (F : Finset Ω) (f : Ω → Ω) (x : Ω) : Ω :=
  if CovBlock q F x then x else f x

/-- **Step-1 `dropLast` Fixity + Finite-CB-Rank Top Pinning = Exact Identity:**
for any step-1 `Fact ys 1` (`3 ≤ ys.length`) containing `r ⋖ q` (`r ∈ ys, q ∈ ys`) whose head
`a = ys[0]` has finite CB rank `CBRank n a`, on any `F` containing both `ys` and the witness
hull `W` of `a`, every `PosCopy q F f` satisfies `ys.map (resetBlock q F f) = ys`. -/
theorem map_resetBlock_eq_self_of_step_one_covBy_of_cbRank
    {n : ℕ} {a r q : Ω} (ha : CBRank n a) (hrq : r ⋖ q) :
    ∃ W : Finset Ω, ∀ (F : Finset Ω), W ⊆ F → ∀ (f : Ω → Ω), PosCopy q F f →
      ∀ (ys : List Ω), Fct ys 1 → 3 ≤ ys.length → ys[0]? = some a →
        (∀ y ∈ ys, y ∈ F) → r ∈ ys → q ∈ ys →
        ys.map (resetBlock q F f) = ys := by
  obtain ⟨W, -, hW_pin⟩ := exists_witness_hull_pinning_topSpectrum_of_cbRank ha
  refine ⟨W, fun F hWF f hf ys hfact hlen h0 hysF hrmem hqmem => ?_⟩
  have hsh := fact_shape hfact
  have hpw : ys.Pairwise (· < ·) := hsh.1
  have haq : a < q := by
    have har : a ≤ r := head_le_of_pairwise_getElem? hpw h0 hrmem
    exact har.trans_lt hrq.lt
  have hne : ys ≠ [] := by intro h; simp [h] at hlen
  -- Step 1: every y ∈ ys.dropLast is either < q or in CovBlock q F
  obtain ⟨ir, hir, hr_eq⟩ := List.getElem_of_mem hrmem
  obtain ⟨iq, hiq, hq_eq⟩ := List.getElem_of_mem hqmem
  have hir_lt_iq : ir < iq := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact hrq.lt.ne (hr_eq.symm.trans hq_eq)
    · have := List.pairwise_iff_getElem.mp hpw iq ir hiq hir hgt
      rw [hq_eq, hr_eq] at this
      exact not_lt_of_gt hrq.lt this
  have hiq_eq : iq = ir + 1 := by
    by_contra hne_iq
    have hlt : ir + 1 < iq := by omega
    have h1 : r < ys[ir + 1]'(by omega) := by
      rw [← hr_eq]
      exact List.pairwise_iff_getElem.mp hpw ir (ir + 1) hir (by omega) (Nat.lt_succ_self ir)
    have h2 : ys[ir + 1]'(by omega) < q := by
      rw [← hq_eq]
      exact List.pairwise_iff_getElem.mp hpw (ir + 1) iq (by omega) hiq hlt
    exact hrq.2 h1 h2
  have hcov_step : ∀ j, (hj : j + 1 < ys.length) → iq ≤ j → CovBlock q F (ys[j]'(by omega)) := by
    intro j
    induction j with
    | zero => intro _ h0'; omega
    | succ j ih =>
      intro hj hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · subst heq
        rw [hq_eq]
        exact CovBlock.base (hysF q hqmem)
      · have hprev : CovBlock q F (ys[j]'(by omega)) := ih (by omega) (by omega)
        have hcov_r : ys[ir]'(by omega) ⋖ ys[ir + 1]'(by omega) := by
          have hq' : ys[ir + 1]'(by omega) = q := by
            have := hq_eq
            simpa [hiq_eq] using this
          rw [hr_eq, hq']
          exact hrq
        have hk : ir + (j - ir) * 1 + 2 < ys.length := by omega
        have hshift := covBy_iter_shift_of_fact hfact (j - ir) hk hcov_r
        have hcov_j : ys[j]'(by omega) ⋖ ys[j + 1]'(by omega) := by
          have h1 : ys[ir + (j - ir) * 1]'(by omega) = ys[j]'(by omega) := by congr 1; omega
          have h2 : ys[ir + 1 + (j - ir) * 1]'(by omega) = ys[j + 1]'(by omega) := by congr 1; omega
          rwa [h1, h2] at hshift
        exact CovBlock.step hprev (hysF _ (List.getElem_mem _)) hcov_j
  -- Step 2: resetBlock fixes every element of ys
  have hfix_all : ∀ y ∈ ys, resetBlock q F f y = y := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hj) with hdl | hlast
    · -- j < ys.length - 1 (dropLast)
      by_cases hltq : j < iq
      · have hylt : ys[j]'hj < q := by
          rw [← hq_eq]
          exact List.pairwise_iff_getElem.mp hpw j iq hj hiq hltq
        have hnotin : ¬ CovBlock q F (ys[j]'hj) := fun hcb => not_lt_of_ge (covBlock_ge hcb) hylt
        simp [resetBlock, hnotin, hf.2.1 _ (hysF _ (List.getElem_mem _)) hylt]
      · have hcb : CovBlock q F (ys[j]'hj) := hcov_step j (by omega) (not_lt.mp hltq)
        simp [resetBlock, hcb]
    · -- j = ys.length - 1 (top of ys)
      have htop_eq : ys[j]'hj = ys.getLast hne := by
        rw [List.getLast_eq_getElem hne]
        congr 1
      have htop_mem : ys[j]'hj ∈ TopSpectrum a := by
        refine ⟨ys, 1, hfact, hlen, h0, ?_⟩
        rw [htop_eq]
        exact List.getLast?_eq_some_getLast hne
      have hpin := hW_pin q haq F hWF f hf (ys[j]'hj) htop_mem
      dsimp only [resetBlock]
      split_ifs
      · rfl
      · exact hpin
  exact List.ext_getElem (by simp) fun j hj1 _ => by
    simp only [List.getElem_map]
    exact hfix_all _ (List.getElem_mem _)

end AllStrideCovBlock

/-! ### 5. `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oFour : ONote := ONote.oadd ONote.zero 4 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaAdd2 : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaMul2 : ONote := ONote.oadd oOne 2 ONote.zero
private def oOmegaMul2Add1 : ONote := ONote.oadd oOne 2 oOne
private def oOmegaSq : ONote := ONote.oadd oTwo 1 ONote.zero
private def oOmegaSqAdd2 : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaSqAdd3 : ONote := ONote.oadd oTwo 1 oThree
private def oOmegaCube : ONote := ONote.oadd oThree 1 ONote.zero
private def oOmegaCubeAdd3 : ONote := ONote.oadd oThree 1 oThree
private def oOmegaCubeAdd4 : ONote := ONote.oadd oThree 1 oFour
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 ONote.zero
private def oOmegaPowOmegaEnd : ONote := ONote.oadd oOmega 1 oOmegaAdd1
private def oOmegaPowOmegaEndPlus : ONote := ONote.oadd oOmega 1 oOmegaAdd2

/-- Kernel-verified `R1Calculator` checks (`by decide`) tracking the CB-rank `n` endpoints
`endpoint (ω ^ n) = ω ^ n + n` for `n = 1, 2, 3`, `endpoint (ω · 2) = ω · 2 + 1`, and the
first infinite-CB-rank ordinal `endpoint (ω ^ ω) = ω ^ ω + ω + 1`. -/
theorem r1check_cb_rank_endpoints :
    endpoint oOmega = oOmegaAdd1 ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd2, by decide⟩ = false ∧
    endpoint oOmegaMul2 = oOmegaMul2Add1 ∧
    endpoint oOmegaSq = oOmegaSqAdd2 ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqAdd2, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqAdd3, by decide⟩ = false ∧
    endpoint oOmegaCube = oOmegaCubeAdd3 ∧
    intervalCheck ⟨oOmegaCube, by decide⟩ ⟨oOmegaCubeAdd3, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaCube, by decide⟩ ⟨oOmegaCubeAdd4, by decide⟩ = false ∧
    endpoint oOmegaPowOmega = oOmegaPowOmegaEnd ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaEnd, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaEndPlus, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreCBRankTopPinning

#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.not_min_head_of_fact
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.cbRank_mono
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.topSpectrum_empty_of_cbRank_zero
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.card_topSpectrum_le_of_cbRank
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.exists_finset_topSpectrum_of_cbRank
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.unique_top_of_cbRank_one
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.fact_trivial_of_length_eq_succ
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.cbRank_add_left
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.cbRank_lt_omega_pow
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.exists_cbRank_of_lt_omega_pow_omega
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.card_topSpectrum_le_of_lt_omega_pow
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.omega_le_head_of_nontrivial_fact
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.omega_add_two_le_top_of_nontrivial_fact
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.fact_omega_triple
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.omega_unique_nontrivial_fact
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.not_fact_omega_triple_top_lift
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.not_general_step_one_top_lift
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.strictMonoOn_finset_eq_id
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.exists_witness_hull_pinning_topSpectrum_of_cbRank
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.topSpectrum_lt_of_posCovers_of_cbRank
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.omega_pow_omega_le_head_of_escaping_top
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.covBlock_ge
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.fact_covBy_step_in_covBlock_all_strides
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.fact_covBy_iter_in_covBlock_all_strides
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.map_resetBlock_eq_self_of_step_one_covBy_of_cbRank
#print axioms LogicUnity.CrossRepo.ImageCoreCBRankTopPinning.r1check_cb_rank_endpoints
