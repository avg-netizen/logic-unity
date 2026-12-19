import LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation
import LogicUnity.CrossRepo.ImageCoreSeeds
import LogicUnity.CrossRepo.FactLogicCore
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`I`-Side): Full Coinductive Tail-Lift at `PosCoreI`,
# Absoluteness of `S_I` / `S_I^+` / `C_I^+` / `S_I = C_I`, and `IterUlt` Transfer (`seed 0` Crossing)

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side):
`S_I = C_I` (`Covers S_I S_I`) and `S_I^+ = C_I^+` (`PosCovers S_I^+ S_I^+`).

## Main results

1. **Full Coinductive Tail-Lift & Prefix-Invariance at `PosCoreI` (ZFC, any well-order `Ω`):**
   - `refl_lift_of_posCoreI`: `Refl (BelowR Fact C) xs C l → Refl (BelowR Fact c) xs c l`
     for any `PosCoreI C`, `xs ≠ []` with `xs < C`, and `C ≤ c`.
   - `fact_lift_of_posCoreI`: for ANY `PosCoreI C` (including `C_I^+` and `C_I`), ANY `ys` with
     `∀ y ∈ ys, y < C`, ANY `m : ℕ`, and ANY `c ≥ C`:
     `Fact (ys ++ [C]) m → Fact (ys ++ [c]) m`.
     Proved via `SubtleOmega.coinduct` — holds for **all** facts, including `Suitable` completion!
   - `fact_tail_iff_of_posCoreI`: for any `PosCoreI C`, any non-suitable `ys < C`, and any `c ≥ C`:
     `Fact (ys ++ [c]) m ↔ Fact (ys ++ [C]) m`.
   - `fact_triple_tail_iff_of_posCoreI` and `exists_crossing_triple_posCoreI_iff`:
     for `a < b < C ≤ c`, `Fact [a, b, c] 1 ↔ Fact [a, b, C] 1`.

2. **Exact Initial-Segment Invariance / Absoluteness (ZFC, any `Reg Ω`, `Reg Λ`):**
   For any strict-mono initial-segment embedding `f : Ω → Λ`:
   - `covers_iff_initial`, `posCovers_iff_initial`, `posCoreI_iff_initial`.
   - `next_initial`, `posNext_initial`.
   - `stageOneI_initial`: `stageOneI regΛ = f (stageOneI regΩ)`.
   - `posStageOneI_initial`: `posStageOneI regΛ = f (posStageOneI regΩ)`.
   - `leastPosCoreI_initial`: `leastPosCoreI regΛ = f (leastPosCoreI regΩ)`.
   - `stageOneI_eq_leastCoreI_iff_initial`: `S_I = C_I` in `Ω` ↔ `S_I = C_I` in `Λ`.
   - `posStageOneI_eq_leastPosCoreI_iff_initial`: `S_I^+ = C_I^+` in `Ω` ↔ `S_I^+ = C_I^+` in `Λ`.
   - `noCrossingW_bwd_initial`: `NoCrossingW (f a) → NoCrossingW a`.

3. **Exact `IterUlt M` (`konst M`) Transfer and `seed 0` Crossing (NormalMeasure `M`):**
   - `reg_of_normalMeasure`: any `NormalMeasure Ω` gives `Reg Ω`.
   - `covers_konst_iff`, `posCovers_konst_iff`, `posCoreI_konst_iff`.
   - `next_konst`, `posNext_konst`, `least_posCore_konst`.
   - `noCrossingW_konst_iff`: `NoCrossingW a ↔ NoCrossingW (konst M a)`.
   - `exists_unbounded_triple_reach_of_normalMeasure`: in `Ω`, there exist `a < b` with
     `{c : Ω | Fact [a, b, c] 1} ∈ M.U` (hence `∀ z, ∃ c > z, Fact [a, b, c] 1`).
   - `exists_prefix_fact_at_seed_zero` & `seed_zero_coreI_and_not_noCrossingW`:
     in `IterUlt M`, `∃ a b : Ω, a < b ∧ ∀ c ≥ seed 0, Fact [konst M a, konst M b, c] 1`,
     and `CoreI (seed 0) ∧ ¬ NoCrossingW (seed 0)` (with pivot `konst M b < seed 0`).

4. **`R1Calculator` kernel checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCoreLiftAndInvariance

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.ImageInvariance
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
open LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation
open LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.CompletionLos
open Ordinal
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u v

local notation "Fct" => SubtleOmega.Fact
local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape

/-! ### 1. Full Coinductive Tail-Lift & Exact Prefix-Invariance at `PosCoreI` -/

section CoinductiveTailLift

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `Refl` relative to `BelowR Fact C` lifts to `BelowR Fact c` for any `PosCoreI C`,
`xs ≠ []` with `xs < C`, and `C ≤ c`. -/
theorem refl_lift_of_posCoreI {C c : Ω} {xs : List Ω} {l : ℕ}
    (hne : xs ≠ []) (hC : PosCoreI C) (hCc : C ≤ c) (hxs_lt : ∀ x ∈ xs, x < C)
    (hrefl : Refl (BelowR Fct C) xs C l) :
    Refl (BelowR Fct c) xs c l := by
  classical
  intro F _
  let F' : Finset Ω := F ∪ xs.toFinset
  obtain ⟨g, cg, hglt⟩ := hC F'
  let G : Finset Ω := F'.image g
  have hG_lt_C : ∀ z ∈ G, z < C := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hglt x hx
  obtain ⟨h, hmono, hfix, hpin, hkeep⟩ := hrefl G hG_lt_C
  refine ⟨h ∘ g, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq pq
    exact hmono (g p) (Finset.mem_image_of_mem g (Finset.mem_union_left _ hp))
      (g q) (Finset.mem_image_of_mem g (Finset.mem_union_left _ hq))
      (cg.1 p (Finset.mem_union_left _ hp) q (Finset.mem_union_left _ hq) pq)
  · intro x hx hxlt
    rcases xs with _ | ⟨x0, xs'⟩
    · exact absurd rfl hne
    · have hx_lt_C : x < C := (hxlt x0 List.mem_cons_self).trans (hxs_lt x0 List.mem_cons_self)
      have hgx : g x = x := cg.2.1 x (Finset.mem_union_left _ hx) hx_lt_C
      simp only [Function.comp_apply, hgx]
      exact hfix x (hgx ▸ Finset.mem_image_of_mem g (Finset.mem_union_left _ hx)) hxlt
  · intro i p q hp hq hqF
    have hq_mem : q ∈ xs := List.mem_of_getElem? hq
    have hq_lt_C : q < C := hxs_lt q hq_mem
    have hgq : g q = q := cg.2.1 q (Finset.mem_union_left _ hqF) hq_lt_C
    simp only [Function.comp_apply, hgq]
    exact hpin i p q hp hq (hgq ▸ Finset.mem_image_of_mem g (Finset.mem_union_left _ hqF))
  · intro ys m hlow hysF
    have hysF' : ∀ y ∈ ys, y ∈ F' := fun y hy => Finset.mem_union_left _ (hysF y hy)
    have hg_fact : Fct (ys.map g) m := cg.2.2 ys m hysF' hlow.1
    have hsubG : ∀ z ∈ ys.map g, z ∈ G := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact Finset.mem_image_of_mem g (hysF' y hy)
    have hlow_C : BelowR Fct C (ys.map g) m := by
      refine ⟨hg_fact, fun d hd => ?_⟩
      exact hG_lt_C d (hsubG d (List.mem_of_getLast? hd))
    have hh_low : BelowR Fct C ((ys.map g).map h) m := hkeep (ys.map g) m hlow_C hsubG
    rw [List.map_map] at hh_low
    exact ⟨hh_low.1, fun d hd => (hh_low.2 d hd).trans_le hCc⟩

private lemma pairwise_append_singleton_of_lt {ys : List Ω} {a b : Ω}
    (hpw : (ys ++ [a]).Pairwise (· < ·)) (hlt : ∀ y ∈ ys, y < b) :
    (ys ++ [b]).Pairwise (· < ·) := by
  rw [List.pairwise_append] at hpw ⊢
  refine ⟨hpw.1, List.pairwise_singleton _ _, fun y hy z hz => ?_⟩
  rw [List.mem_singleton.mp hz]
  exact hlt y hy

private lemma shape_append_singleton_lift {ys : List Ω} {C c : Ω} {m : ℕ}
    (hsh : Shape (ys ++ [C]) m) (hlt : ∀ y ∈ ys, y < C) (hCc : C ≤ c) :
    Shape (ys ++ [c]) m := by
  refine ⟨pairwise_append_singleton_of_lt hsh.1 (fun y hy => (hlt y hy).trans_le hCc),
    hsh.2.1, ?_⟩
  simpa using hsh.2.2

private lemma drop_append_singleton_of_le {ys : List Ω} {a : Ω} {k : ℕ} (hk : k ≤ ys.length) :
    (ys ++ [a]).drop k = ys.drop k ++ [a] := by
  rw [List.drop_append_of_le_length hk]

private lemma take_append_singleton_of_le {ys : List Ω} {a : Ω} {k : ℕ} (hk : k ≤ ys.length) :
    (ys ++ [a]).take k = ys.take k := by
  rw [List.take_append_of_le_length hk]

private lemma dropLast_append_singleton (ys : List Ω) (a : Ω) :
    (ys ++ [a]).dropLast = ys := by
  simp

/-- **Full Coinductive Tail-Lift at `PosCoreI` (ZFC, ALL facts including `Suitable` completion):**
For any `PosCoreI C`, any `ys` strictly below `C`, any `m`, and any `c ≥ C`,
`Fact (ys ++ [C]) m → Fact (ys ++ [c]) m`. -/
theorem fact_lift_of_posCoreI {C c : Ω} (hC : PosCoreI C) (hCc : C ≤ c)
    {ys : List Ω} {m : ℕ} (hlt : ∀ y ∈ ys, y < C) (hf : Fct (ys ++ [C]) m) :
    Fct (ys ++ [c]) m := by
  let G : Set (List Ω × ℕ) :=
    {q | ∃ ys' : List Ω, q.1 = ys' ++ [c] ∧ (∀ y ∈ ys', y < C) ∧ Fct (ys' ++ [C]) q.2}
  suffices hco : G ≤ Φ (BelowR Fct c) c G by
    exact coinduct c G hco (ys ++ [c], m) ⟨ys, rfl, hlt, hf⟩
  rintro ⟨zs, k⟩ ⟨ys', rfl, hys'_lt, hf'⟩
  have hlastC : (ys' ++ [C]).getLast? = some C := by simp
  have hlastc : (ys' ++ [c]).getLast? = some c := by simp
  obtain ⟨⟨hshC, hreflC, hptrC⟩, hcompC⟩ := fact_unfold hlastC hf'
  have hys'_ne : ys' ≠ [] := by
    intro hemp
    subst hemp
    have h1 := hshC.2.1
    have h2 := hshC.2.2
    simp at h2
    omega
  refine ⟨hlastc, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact shape_append_singleton_lift hshC hys'_lt hCc
  · rw [dropLast_append_singleton]
    rw [dropLast_append_singleton] at hreflC
    exact refl_lift_of_posCoreI hys'_ne hC hCc hys'_lt hreflC
  · intro hk3 hlen6
    have hlen6C : (ys' ++ [C]).length = 6 := by simpa using hlen6
    have hlen_ys' : ys'.length = 5 := by simp at hlen6; omega
    obtain ⟨hsh_dC, hrefl_dC⟩ := hptrC hk3 hlen6C
    have hd_c : (ys' ++ [c]).drop 3 = ys'.drop 3 ++ [c] :=
      drop_append_singleton_of_le (by omega)
    have hd_C : (ys' ++ [C]).drop 3 = ys'.drop 3 ++ [C] :=
      drop_append_singleton_of_le (by omega)
    have hd_lt : ∀ y ∈ ys'.drop 3, y < C := fun y hy => hys'_lt y (List.mem_of_mem_drop hy)
    have hd_ne : ys'.drop 3 ≠ [] := by
      intro hemp
      have := congrArg List.length hemp
      simp [hlen_ys'] at this
    rw [hd_c]
    rw [hd_C] at hsh_dC hrefl_dC
    refine ⟨shape_append_singleton_lift hsh_dC hd_lt hCc, ?_⟩
    rw [dropLast_append_singleton]
    rw [dropLast_append_singleton] at hrefl_dC
    exact refl_lift_of_posCoreI hd_ne hC hCc hd_lt hrefl_dC
  · intro hsuit_c us hreq_c
    have hsuit_C : Suitable (ys' ++ [C]) k := by
      unfold Suitable at hsuit_c ⊢
      simpa using hsuit_c
    have hlen_ys' : ys'.length = 2 * k := by
      have h := hsuit_c.1
      simp at h
      omega
    have hk2 : 2 ≤ k := hsuit_c.2
    have hreq_C : ReqAt (ys' ++ [C]) k us := by
      refine ⟨hreq_c.1, hreq_c.2.1, fun u hu => ?_⟩
      obtain ⟨hleft, hright⟩ := hreq_c.2.2 u hu
      have htk_c : (ys' ++ [c]).take k = ys'.take k := take_append_singleton_of_le (by omega)
      have htk_C : (ys' ++ [C]).take k = ys'.take k := take_append_singleton_of_le (by omega)
      have hdr_c : (ys' ++ [c]).drop k = ys'.drop k ++ [c] := drop_append_singleton_of_le (by omega)
      have hdr_C : (ys' ++ [C]).drop k = ys'.drop k ++ [C] := drop_append_singleton_of_le (by omega)
      constructor
      · intro x hx
        rw [htk_C] at hx
        exact hleft x (by rw [htk_c]; exact hx)
      · intro x hx
        rw [hdr_C] at hx
        rcases List.mem_append.mp hx with hx_dr | hx_C
        · exact hright x (by rw [hdr_c]; exact List.mem_append_left _ hx_dr)
        · rw [List.mem_singleton.mp hx_C]
          have hmem_k : ys'[k]'(by omega) ∈ ys'.drop k := by
            have := List.getElem_mem (l := ys'.drop k) (n := 0) (by simp [hlen_ys']; omega)
            simpa using this
          have hu_lt_yk : u < ys'[k]'(by omega) :=
            hright _ (by rw [hdr_c]; exact List.mem_append_left _ hmem_k)
          exact hu_lt_yk.trans (hys'_lt _ (List.getElem_mem _))
    obtain ⟨vs, hans_C, hf_next_C⟩ := hcompC hsuit_C us hreq_C
    have hvs_lt_C : ∀ v ∈ vs, v < C := by
      intro v hv
      have hdr2 : (ys' ++ [C]).drop (2 * k) = [C] := by
        rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
      exact (hans_C.2.2.1 v hv).2 C (by rw [hdr2]; simp)
    have hus_lt_C : ∀ u ∈ us, u < C := by
      intro u hu
      have hdr_C : (ys' ++ [C]).drop k = ys'.drop k ++ [C] := drop_append_singleton_of_le (by omega)
      exact (hreq_C.2.2 u hu).2 C (by rw [hdr_C]; simp)
    have hkl_eq : ∀ j, kList (ys' ++ [c]) us vs k j = kList (ys' ++ [C]) us vs k j := by
      intro j
      unfold kList
      rw [take_append_singleton_of_le (by omega), take_append_singleton_of_le (by omega),
          drop_append_singleton_of_le (by omega), drop_append_singleton_of_le (by omega),
          dropLast_append_singleton, dropLast_append_singleton]
    have hans_c : Answer (BelowR Fct c) (ys' ++ [c]) k us vs := by
      refine ⟨hans_C.1, hans_C.2.1, fun v hv => ?_, fun j hj => ?_⟩
      · obtain ⟨hl, hr⟩ := hans_C.2.2.1 v hv
        rw [dropLast_append_singleton] at hl ⊢
        refine ⟨hl, fun x hx => ?_⟩
        have hdr2c : (ys' ++ [c]).drop (2 * k) = [c] := by
          rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
        rw [hdr2c, List.mem_singleton] at hx
        subst hx
        exact (hvs_lt_C v hv).trans_le hCc
      · rw [hkl_eq j]
        have hlowC := hans_C.2.2.2 j hj
        exact ⟨hlowC.1, fun d hd => (hlowC.2 d hd).trans_le hCc⟩
    refine ⟨vs, hans_c, ?_⟩
    let ys_next := ys'.take k ++ us ++ ys'.drop k ++ vs
    have hfl_c : fList (ys' ++ [c]) us vs k = ys_next ++ [c] := by
      unfold fList
      have hdr2c : (ys' ++ [c]).drop (2 * k) = [c] := by
        rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
      rw [take_append_singleton_of_le (by omega), drop_append_singleton_of_le (by omega),
          dropLast_append_singleton, hdr2c]
    have hfl_C : fList (ys' ++ [C]) us vs k = ys_next ++ [C] := by
      unfold fList
      have hdr2C : (ys' ++ [C]).drop (2 * k) = [C] := by
        rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
      rw [take_append_singleton_of_le (by omega), drop_append_singleton_of_le (by omega),
          dropLast_append_singleton, hdr2C]
    refine ⟨ys_next, hfl_c, ?_, ?_⟩
    · intro y hy
      simp only [ys_next, List.mem_append] at hy
      rcases hy with ((hy | hy) | hy) | hy
      · exact hys'_lt y (List.mem_of_mem_take hy)
      · exact hus_lt_C y hy
      · exact hys'_lt y (List.mem_of_mem_drop hy)
      · exact hvs_lt_C y hy
    · rw [← hfl_C]
      exact hf_next_C

/-- **Exact Prefix-Invariance of Non-Suitable Crossing `Fact`s at `PosCoreI` (ZFC):**
for any `PosCoreI C`, any non-suitable `ys < C`, and any `c ≥ C`,
`Fact (ys ++ [c]) m ↔ Fact (ys ++ [C]) m`. -/
theorem fact_tail_iff_of_posCoreI {C c : Ω} (hC : PosCoreI C) (hCc : C ≤ c)
    {ys : List Ω} {m : ℕ} (hlt : ∀ y ∈ ys, y < C) (hns : ¬ Suitable (ys ++ [C]) m) :
    Fct (ys ++ [c]) m ↔ Fct (ys ++ [C]) m := by
  constructor
  · intro hf
    have hns_c : ¬ Suitable (ys ++ [c]) m := by
      unfold Suitable at hns ⊢
      simpa using hns
    have h := fact_truncate_to_posCoreI hC hf hns_c (by simpa using hlt) (by simp) (by simpa using hCc)
    simpa using h
  · exact fact_lift_of_posCoreI hC hCc hlt

/-- **Exact `l = 1` Triple Tail-Invariance at `PosCoreI` (ZFC):**
for any `PosCoreI C` and `a < b < C ≤ c`, `Fact [a, b, c] 1 ↔ Fact [a, b, C] 1`. -/
theorem fact_triple_tail_iff_of_posCoreI {C a b c : Ω} (hC : PosCoreI C)
    (hab : a < b) (hbC : b < C) (hCc : C ≤ c) :
    Fct [a, b, c] 1 ↔ Fct [a, b, C] 1 := by
  have hlt : ∀ y ∈ ([a, b] : List Ω), y < C := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hab.trans hbC
    · exact hbC
  have hns : ¬ Suitable (([a, b] : List Ω) ++ [C]) 1 := by simp [Suitable]
  simpa using fact_tail_iff_of_posCoreI hC hCc hlt hns

/-- Existence of a crossing `l = 1` triple at `PosCoreI C` is equivalent to a triple with top `C`. -/
theorem exists_crossing_triple_posCoreI_iff {C : Ω} (hC : PosCoreI C) :
    (∃ a b c : Ω, a < b ∧ b < C ∧ C ≤ c ∧ Fct [a, b, c] 1) ↔
      (∃ a b : Ω, a < b ∧ b < C ∧ Fct [a, b, C] 1) := by
  constructor
  · rintro ⟨a, b, c, hab, hbC, hCc, hf⟩
    exact ⟨a, b, hab, hbC, (fact_triple_tail_iff_of_posCoreI hC hab hbC hCc).mp hf⟩
  · rintro ⟨a, b, hab, hbC, hf⟩
    exact ⟨a, b, C, hab, hbC, le_rfl, hf⟩

end CoinductiveTailLift


/-! ### 2. Exact Initial-Segment Invariance / Absoluteness Across All `Reg` Well-Orders -/

section InitialSegmentInvariance

variable {Ω : Type u} {Λ : Type v} [LinearOrder Ω] [WellFoundedLT Ω]
  [LinearOrder Λ] [WellFoundedLT Λ] {f : Ω → Λ}

/-- The least element `botI` is preserved by any initial-segment embedding between `Reg` well-orders. -/
theorem botI_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) :
    botI regΛ = f (botI regΩ) := by
  apply le_antisymm (botI_le regΛ (f (botI regΩ)))
  by_contra hlt
  have h1 : botI regΛ < f (botI regΩ) := not_le.mp hlt
  obtain ⟨x, hx⟩ := init (botI regΩ) (botI regΛ) h1
  rw [← hx] at h1
  exact not_lt.mpr (botI_le regΩ x) (mono.lt_iff_lt.mp h1)

/-- Forward initial-segment invariance of `Covers a b` (requires only `(Set.Iio a).Countable`). -/
theorem covers_fwd_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) {a b : Ω} (ca : (Set.Iio a).Countable)
    (hcov : Covers a b) : Covers (f a) (f b) := by
  classical
  intro F'
  have fi := fun zs l => fact_initial mono init (reg_nomax regΩ) zs l
  obtain ⟨h₁, c₁, cnt⟩ := reflect regΛ (iio_countable mono init ca) F'
  have r₁ : ∀ p ∈ F', h₁ p ∈ Set.range f := fun p hp =>
    countable_mem_range mono init regΩ (cnt p hp)
  let k : Λ → Ω := fun p => inv f a (h₁ p)
  have fk : ∀ p ∈ F', f (k p) = h₁ p := fun p hp => f_inv a (r₁ p hp)
  let F : Finset Ω := F'.image k
  obtain ⟨h₂, c₂, lt₂⟩ := hcov F
  refine ⟨fun p => f (h₂ (k p)), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp q hq pq
    apply mono
    apply c₂.1 _ (Finset.mem_image_of_mem k hp) _ (Finset.mem_image_of_mem k hq)
    apply mono.lt_iff_lt.mp
    rw [fk p hp, fk q hq]
    exact c₁.1 p hp q hq pq
  · intro p hp pa
    have e₁ := c₁.2.1 p hp pa
    obtain ⟨x, rfl⟩ := init a p pa
    have xa : x < a := mono.lt_iff_lt.mp pa
    have kx : k (f x) = x := by
      change inv f a (h₁ (f x)) = x
      rw [e₁, inv_f mono]
    have xm : x ∈ F := Finset.mem_image.mpr ⟨f x, hp, kx⟩
    change f (h₂ (k (f x))) = f x
    rw [kx, c₂.2.1 x xm xa]
  · intro ys m sub
    have e1 : (ys.map k).map f = ys.map h₁ := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp => fk p (sub p hp)
    have e2 : ys.map (fun p => f (h₂ (k p))) = ((ys.map k).map h₂).map f := by
      rw [List.map_map, List.map_map]
      rfl
    rw [c₁.2.2 ys m sub, ← e1, ← fi, c₂.2.2 (ys.map k) m (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_image_of_mem k (sub p hp)), fi, e2]
  · intro p hp
    exact mono (lt₂ _ (Finset.mem_image_of_mem k hp))

/-- Backward initial-segment invariance of `Covers a b`. -/
theorem covers_bwd_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (nomax : ∀ x : Ω, ∃ y, x < y) {a b : Ω} (hcov : Covers (f a) (f b)) : Covers a b := by
  classical
  intro F
  have fi := fun zs l => fact_initial mono init nomax zs l
  obtain ⟨h', c', lt'⟩ := hcov (F.image f)
  have r : ∀ p ∈ F, h' (f p) ∈ Set.range f := fun p hp =>
    init b _ (lt' _ (Finset.mem_image_of_mem f hp))
  let h : Ω → Ω := fun p => inv f a (h' (f p))
  have fh : ∀ p ∈ F, f (h p) = h' (f p) := fun p hp => f_inv a (r p hp)
  refine ⟨h, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp q hq pq
    apply mono.lt_iff_lt.mp
    rw [fh p hp, fh q hq]
    exact c'.1 _ (Finset.mem_image_of_mem f hp) _ (Finset.mem_image_of_mem f hq) (mono pq)
  · intro p hp pa
    apply mono.injective
    rw [fh p hp]
    exact c'.2.1 _ (Finset.mem_image_of_mem f hp) (mono pa)
  · intro ys m sub
    have e : (ys.map f).map h' = (ys.map h).map f := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p hp => (fh p (sub p hp)).symm
    rw [fi ys m, c'.2.2 (ys.map f) m (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_image_of_mem f (sub p hp)), e, ← fi]
  · intro p hp
    apply mono.lt_iff_lt.mp
    rw [fh p hp]
    exact lt' _ (Finset.mem_image_of_mem f hp)

/-- Exact initial-segment invariance of `Covers a b`. -/
theorem covers_iff_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) {a b : Ω} (ca : (Set.Iio a).Countable) :
    Covers a b ↔ Covers (f a) (f b) :=
  ⟨covers_fwd_initial mono init regΩ regΛ ca, covers_bwd_initial mono init (reg_nomax regΩ)⟩

/-- Forward initial-segment invariance of `PosCovers a b` (requires only `(Set.Iio a).Countable`). -/
theorem posCovers_fwd_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) {a b : Ω} (ca : (Set.Iio a).Countable)
    (hcov : PosCovers a b) : PosCovers (f a) (f b) := by
  classical
  intro F'
  have fi := fun zs l => fact_initial mono init (reg_nomax regΩ) zs l
  obtain ⟨h₁, c₁, cnt⟩ := reflect regΛ (iio_countable mono init ca) F'
  have r₁ : ∀ p ∈ F', h₁ p ∈ Set.range f := fun p hp =>
    countable_mem_range mono init regΩ (cnt p hp)
  let k : Λ → Ω := fun p => inv f a (h₁ p)
  have fk : ∀ p ∈ F', f (k p) = h₁ p := fun p hp => f_inv a (r₁ p hp)
  let F : Finset Ω := F'.image k
  obtain ⟨h₂, c₂, lt₂⟩ := hcov F
  refine ⟨fun p => f (h₂ (k p)), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp q hq pq
    apply mono
    apply c₂.1 _ (Finset.mem_image_of_mem k hp) _ (Finset.mem_image_of_mem k hq)
    apply mono.lt_iff_lt.mp
    rw [fk p hp, fk q hq]
    exact c₁.1 p hp q hq pq
  · intro p hp pa
    have e₁ := c₁.2.1 p hp pa
    obtain ⟨x, rfl⟩ := init a p pa
    have xa : x < a := mono.lt_iff_lt.mp pa
    have kx : k (f x) = x := by
      change inv f a (h₁ (f x)) = x
      rw [e₁, inv_f mono]
    have xm : x ∈ F := Finset.mem_image.mpr ⟨f x, hp, kx⟩
    change f (h₂ (k (f x))) = f x
    rw [kx, c₂.2.1 x xm xa]
  · intro ys m sub hf
    have e1 : (ys.map k).map f = ys.map h₁ := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp => fk p (sub p hp)
    have e2 : ys.map (fun p => f (h₂ (k p))) = ((ys.map k).map h₂).map f := by
      rw [List.map_map, List.map_map]
      rfl
    have hf1 : Fct (ys.map h₁) m := (c₁.2.2 ys m sub).mp hf
    rw [← e1] at hf1
    have hfk : Fct (ys.map k) m := (fi (ys.map k) m).mpr hf1
    have hfk2 : Fct ((ys.map k).map h₂) m := c₂.2.2 (ys.map k) m (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_image_of_mem k (sub p hp)) hfk
    rw [e2]
    exact (fi ((ys.map k).map h₂) m).mp hfk2
  · intro p hp
    exact mono (lt₂ _ (Finset.mem_image_of_mem k hp))

/-- Backward initial-segment invariance of `PosCovers a b`. -/
theorem posCovers_bwd_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (nomax : ∀ x : Ω, ∃ y, x < y) {a b : Ω} (hcov : PosCovers (f a) (f b)) : PosCovers a b := by
  classical
  intro F
  have fi := fun zs l => fact_initial mono init nomax zs l
  obtain ⟨h', c', lt'⟩ := hcov (F.image f)
  have r : ∀ p ∈ F, h' (f p) ∈ Set.range f := fun p hp =>
    init b _ (lt' _ (Finset.mem_image_of_mem f hp))
  let h : Ω → Ω := fun p => inv f a (h' (f p))
  have fh : ∀ p ∈ F, f (h p) = h' (f p) := fun p hp => f_inv a (r p hp)
  refine ⟨h, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp q hq pq
    apply mono.lt_iff_lt.mp
    rw [fh p hp, fh q hq]
    exact c'.1 _ (Finset.mem_image_of_mem f hp) _ (Finset.mem_image_of_mem f hq) (mono pq)
  · intro p hp pa
    apply mono.injective
    rw [fh p hp]
    exact c'.2.1 _ (Finset.mem_image_of_mem f hp) (mono pa)
  · intro ys m sub hf
    have e : (ys.map f).map h' = (ys.map h).map f := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p hp => (fh p (sub p hp)).symm
    have hff : Fct (ys.map f) m := (fi ys m).mp hf
    have hf' : Fct ((ys.map f).map h') m := c'.2.2 (ys.map f) m (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_image_of_mem f (sub p hp)) hff
    rw [e] at hf'
    exact (fi (ys.map h) m).mpr hf'
  · intro p hp
    apply mono.lt_iff_lt.mp
    rw [fh p hp]
    exact lt' _ (Finset.mem_image_of_mem f hp)

/-- Exact initial-segment invariance of `PosCovers a b`. -/
theorem posCovers_iff_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) {a b : Ω} (ca : (Set.Iio a).Countable) :
    PosCovers a b ↔ PosCovers (f a) (f b) :=
  ⟨posCovers_fwd_initial mono init regΩ regΛ ca, posCovers_bwd_initial mono init (reg_nomax regΩ)⟩

/-- Exact initial-segment invariance of `PosCoreI a`. -/
theorem posCoreI_iff_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) {a : Ω} (ca : (Set.Iio a).Countable) :
    PosCoreI a ↔ PosCoreI (f a) :=
  posCovers_iff_initial mono init regΩ regΛ ca

/-- Exact initial-segment invariance of `next`. -/
theorem next_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) {a : Ω} (ca : (Set.Iio a).Countable) :
    next (f a) = f (next a) := by
  have hΩ := next_spec regΩ ca
  have hΛ := next_spec regΛ (iio_countable mono init ca)
  apply le_antisymm
  · exact hΛ.2.2.2 (f (next a)) (mono.monotone hΩ.1)
      (covers_fwd_initial mono init regΩ regΛ ca hΩ.2.1)
  · by_contra hlt
    have h1 : next (f a) < f (next a) := not_le.mp hlt
    obtain ⟨b, hb⟩ := init (next a) (next (f a)) h1
    rw [← hb] at h1
    have hcov_fb : Covers (f a) (f b) := hb ▸ hΛ.2.1
    have hcov_b : Covers a b := covers_bwd_initial mono init (reg_nomax regΩ) hcov_fb
    have hab : a ≤ b := mono.le_iff_le.mp (hb ▸ hΛ.1)
    exact not_lt.mpr (hΩ.2.2.2 b hab hcov_b) (mono.lt_iff_lt.mp h1)

/-- Exact initial-segment invariance of `posNext`. -/
theorem posNext_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) {a : Ω} (ca : (Set.Iio a).Countable) :
    posNext (f a) = f (posNext a) := by
  have hΩ := posNext_spec regΩ ca
  have hΛ := posNext_spec regΛ (iio_countable mono init ca)
  apply le_antisymm
  · exact hΛ.2.2.1 (f (posNext a)) (posCovers_fwd_initial mono init regΩ regΛ ca hΩ.2.1)
  · by_contra hlt
    have h1 : posNext (f a) < f (posNext a) := not_le.mp hlt
    obtain ⟨b, hb⟩ := init (posNext a) (posNext (f a)) h1
    rw [← hb] at h1
    have hcov_fb : PosCovers (f a) (f b) := hb ▸ hΛ.2.1
    have hcov_b : PosCovers a b := posCovers_bwd_initial mono init (reg_nomax regΩ) hcov_fb
    exact not_lt.mpr (hΩ.2.2.1 b hcov_b) (mono.lt_iff_lt.mp h1)

/-- Exact initial-segment invariance of `stageOneI` (`S_I`). -/
theorem stageOneI_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) :
    stageOneI regΛ = f (stageOneI regΩ) := by
  unfold stageOneI
  rw [botI_initial mono init regΩ regΛ]
  exact next_initial mono init regΩ regΛ (Iio_botI_countable regΩ)

/-- Exact initial-segment invariance of `posStageOneI` (`S_I^+`). -/
theorem posStageOneI_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) :
    posStageOneI regΛ = f (posStageOneI regΩ) := by
  unfold posStageOneI
  rw [botI_initial mono init regΩ regΛ]
  exact posNext_initial mono init regΩ regΛ (Iio_botI_countable regΩ)

/-- Exact initial-segment invariance of `leastCoreI` (`C_I`). -/
theorem leastCoreI_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) :
    leastCoreI regΛ = f (leastCoreI regΩ) := by
  have hΩ := leastCoreI_spec regΩ
  have hΛ := leastCoreI_spec regΛ
  have h := least_core_initial mono init regΩ regΛ hΩ.2.2.1 hΩ.2.2.2.1 hΩ.2.2.2.2
  exact le_antisymm (hΛ.2.2.2.2 _ h.1) (h.2 _ hΛ.2.2.1)

/-- Exact initial-segment invariance of `leastPosCoreI` (`C_I^+`). -/
theorem leastPosCoreI_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) :
    leastPosCoreI regΛ = f (leastPosCoreI regΩ) := by
  have hcnt : (Set.Iio (leastPosCoreI regΩ)).Countable :=
    (leastCoreI_spec regΩ).2.2.2.1.mono fun y hy =>
      lt_of_lt_of_le hy (leastPosCoreI_le_leastCoreI regΩ)
  have hposΛ : PosCoreI (f (leastPosCoreI regΩ)) :=
    (posCoreI_iff_initial mono init regΩ regΛ hcnt).mp (leastPosCoreI_posCoreI regΩ)
  apply le_antisymm (leastPosCoreI_le regΛ hposΛ)
  by_contra hlt
  have h1 : leastPosCoreI regΛ < f (leastPosCoreI regΩ) := not_le.mp hlt
  obtain ⟨x, hx⟩ := init (leastPosCoreI regΩ) (leastPosCoreI regΛ) h1
  rw [← hx] at h1
  have hpos_fx : PosCoreI (f x) := hx ▸ leastPosCoreI_posCoreI regΛ
  have hpos_x : PosCoreI x := posCovers_bwd_initial mono init (reg_nomax regΩ) hpos_fx
  exact not_lt.mpr (leastPosCoreI_le regΩ hpos_x) (mono.lt_iff_lt.mp h1)

/-- **Absoluteness of Stage-1 Collapse (`S_I = C_I`):**
`stageOneI = leastCoreI` holds in `Ω` iff it holds in `Λ`. -/
theorem stageOneI_eq_leastCoreI_iff_initial (mono : StrictMono f)
    (init : ∀ a p, p < f a → p ∈ Set.range f) (regΩ : Reg Ω) (regΛ : Reg Λ) :
    stageOneI regΩ = leastCoreI regΩ ↔ stageOneI regΛ = leastCoreI regΛ := by
  rw [stageOneI_initial mono init regΩ regΛ, leastCoreI_initial mono init regΩ regΛ]
  exact mono.injective.eq_iff.symm

/-- **Absoluteness of Positive Stage-1 Collapse (`S_I^+ = C_I^+`):**
`posStageOneI = leastPosCoreI` holds in `Ω` iff it holds in `Λ`. -/
theorem posStageOneI_eq_leastPosCoreI_iff_initial (mono : StrictMono f)
    (init : ∀ a p, p < f a → p ∈ Set.range f) (regΩ : Reg Ω) (regΛ : Reg Λ) :
    posStageOneI regΩ = leastPosCoreI regΩ ↔ posStageOneI regΛ = leastPosCoreI regΛ := by
  rw [posStageOneI_initial mono init regΩ regΛ, leastPosCoreI_initial mono init regΩ regΛ]
  exact mono.injective.eq_iff.symm

/-- Backward initial-segment invariance of `NoCrossingW`: `NoCrossingW (f a) → NoCrossingW a`. -/
theorem noCrossingW_bwd_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (nomax : ∀ x : Ω, ∃ y, x < y) {a : Ω} (hnc : NoCrossingW (f a)) :
    NoCrossingW a := by
  intro zs l hf hlen
  have hf' : Fct (zs.map f) l := (fact_initial mono init nomax zs l).mp hf
  have hlen' : l + 2 ≤ (zs.map f).length := by simpa using hlen
  rcases hnc (zs.map f) l hf' hlen' with hlt | hge
  · exact Or.inl fun y hy => mono.lt_iff_lt.mp (hlt (f y) (List.mem_map_of_mem hy))
  · exact Or.inr fun y hy => mono.le_iff_le.mp (hge (f y) (List.mem_map_of_mem hy))

end InitialSegmentInvariance


/-! ### 3. Exact `IterUlt M` (`konst M`) Transfer and `seed 0` Crossing -/

section IterUltTransferAndSeedZero

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

/-- Any well-order carrying a `NormalMeasure` satisfies `Reg Ω` (every countable subset is bounded). -/
theorem reg_of_normalMeasure (M : NormalMeasure Ω) : Reg Ω := by
  intro S hS
  haveI : Countable S := hS.to_subtype
  have hall : (⋂ x : S, {y : Ω | x.1 < y}) ∈ M.U :=
    ImageMover.countable_mem (fun x : S => {y : Ω | x.1 < y}) (fun x => M.tail x.1)
  obtain ⟨b, hb⟩ := M.U.nonempty_of_mem hall
  exact ⟨b, fun x hx => Set.mem_iInter.mp hb ⟨x, hx⟩⟩

/-- Exact `konst M` transfer of `Covers a b` (holds without `Reg (IterUlt M)`). -/
theorem covers_konst_iff (a b : Ω) : Covers a b ↔ Covers (konst M a) (konst M b) := by
  classical
  constructor
  · intro hcov F
    obtain ⟨g, gm, gc, gf⟩ := seed_copy F
    obtain ⟨h, ch, lt⟩ := hcov (F.image g)
    refine ⟨fun p => konst M (h (g p)), ⟨fun p hp q hq pq => ?_, fun p hp pa => ?_,
      fun ys m sub => ?_⟩, fun p hp => (konst_lt _ _).mpr (lt _ (Finset.mem_image_of_mem g hp))⟩
    · exact (konst_lt _ _).mpr (ch.1 _ (Finset.mem_image_of_mem g hp) _
        (Finset.mem_image_of_mem g hq) (gm p hp q hq pq))
    · obtain ⟨x, rfl⟩ := const_of_lt_seed (pa.trans (konst_lt_seed a 0))
      have gx : g (konst M x) = x := gc _ hp x rfl
      have xa : x < a := (konst_lt _ _).mp pa
      change konst M (h (g (konst M x))) = konst M x
      rw [gx, ch.2.1 x (by rw [← gx]; exact Finset.mem_image_of_mem g hp) xa]
    · have e : ys.map (fun p => konst M (h (g p))) = (((ys.map g).map h).map (konst M)) := by
        rw [List.map_map, List.map_map]
        rfl
      rw [e, fact_konst, ← ch.2.2 (ys.map g) m (fun y hy => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        exact Finset.mem_image_of_mem g (sub p hp))]
      exact gf ys m sub
  · intro hcov G
    obtain ⟨h', ch, lt⟩ := hcov (G.image (konst M))
    have cst : ∀ p ∈ G, ∃ c, h' (konst M p) = konst M c := fun p hp =>
      const_of_lt_seed ((lt _ (Finset.mem_image_of_mem _ hp)).trans (konst_lt_seed b 0))
    let h : Ω → Ω := fun p => if hp : p ∈ G then (cst p hp).choose else p
    have hh : ∀ p ∈ G, konst M (h p) = h' (konst M p) := fun p hp => by
      simp only [h, dif_pos hp]
      exact (cst p hp).choose_spec.symm
    refine ⟨h, ⟨fun p hp q hq pq => ?_, fun p hp pa => ?_, fun ys m sub => ?_⟩, fun p hp => ?_⟩
    · apply (konst_lt (M := M) _ _).mp
      rw [hh p hp, hh q hq]
      exact ch.1 _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hq)
        ((konst_lt _ _).mpr pq)
    · apply konst_inj (M := M)
      rw [hh p hp]
      exact ch.2.1 _ (Finset.mem_image_of_mem _ hp) ((konst_lt _ _).mpr pa)
    · have e : (ys.map (konst M)).map h' = (ys.map h).map (konst M) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun p hp => (hh p (sub p hp)).symm
      rw [← fact_konst (M := M) ys m, ch.2.2 (ys.map (konst M)) m (fun y hy => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        exact Finset.mem_image_of_mem _ (sub p hp)), e, fact_konst]
    · apply (konst_lt (M := M) _ _).mp
      rw [hh p hp]
      exact lt _ (Finset.mem_image_of_mem _ hp)

/-- Exact `konst M` transfer of `PosCovers a b`. -/
theorem posCovers_konst_iff (a b : Ω) : PosCovers a b ↔ PosCovers (konst M a) (konst M b) := by
  classical
  constructor
  · intro hcov F
    obtain ⟨g, gm, gc, gf⟩ := seed_copy F
    obtain ⟨h, ch, lt⟩ := hcov (F.image g)
    refine ⟨fun p => konst M (h (g p)), ⟨fun p hp q hq pq => ?_, fun p hp pa => ?_,
      fun ys m sub hf => ?_⟩, fun p hp => (konst_lt _ _).mpr (lt _ (Finset.mem_image_of_mem g hp))⟩
    · exact (konst_lt _ _).mpr (ch.1 _ (Finset.mem_image_of_mem g hp) _
        (Finset.mem_image_of_mem g hq) (gm p hp q hq pq))
    · obtain ⟨x, rfl⟩ := const_of_lt_seed (pa.trans (konst_lt_seed a 0))
      have gx : g (konst M x) = x := gc _ hp x rfl
      have xa : x < a := (konst_lt _ _).mp pa
      change konst M (h (g (konst M x))) = konst M x
      rw [gx, ch.2.1 x (by rw [← gx]; exact Finset.mem_image_of_mem g hp) xa]
    · have e : ys.map (fun p => konst M (h (g p))) = (((ys.map g).map h).map (konst M)) := by
        rw [List.map_map, List.map_map]
        rfl
      have hfg : Fct (ys.map g) m := (gf ys m sub).mp hf
      have hfgh : Fct ((ys.map g).map h) m := ch.2.2 (ys.map g) m (fun y hy => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        exact Finset.mem_image_of_mem g (sub p hp)) hfg
      rw [e, fact_konst]
      exact hfgh
  · intro hcov G
    obtain ⟨h', ch, lt⟩ := hcov (G.image (konst M))
    have cst : ∀ p ∈ G, ∃ c, h' (konst M p) = konst M c := fun p hp =>
      const_of_lt_seed ((lt _ (Finset.mem_image_of_mem _ hp)).trans (konst_lt_seed b 0))
    let h : Ω → Ω := fun p => if hp : p ∈ G then (cst p hp).choose else p
    have hh : ∀ p ∈ G, konst M (h p) = h' (konst M p) := fun p hp => by
      simp only [h, dif_pos hp]
      exact (cst p hp).choose_spec.symm
    refine ⟨h, ⟨fun p hp q hq pq => ?_, fun p hp pa => ?_, fun ys m sub hf => ?_⟩, fun p hp => ?_⟩
    · apply (konst_lt (M := M) _ _).mp
      rw [hh p hp, hh q hq]
      exact ch.1 _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hq)
        ((konst_lt _ _).mpr pq)
    · apply konst_inj (M := M)
      rw [hh p hp]
      exact ch.2.1 _ (Finset.mem_image_of_mem _ hp) ((konst_lt _ _).mpr pa)
    · have e : (ys.map (konst M)).map h' = (ys.map h).map (konst M) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun p hp => (hh p (sub p hp)).symm
      have hfk : Fct (ys.map (konst M)) m := (fact_konst (M := M) ys m).mpr hf
      have hf' : Fct ((ys.map (konst M)).map h') m := ch.2.2 (ys.map (konst M)) m (fun y hy => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        exact Finset.mem_image_of_mem _ (sub p hp)) hfk
      rw [e, fact_konst] at hf'
      exact hf'
    · apply (konst_lt (M := M) _ _).mp
      rw [hh p hp]
      exact lt _ (Finset.mem_image_of_mem _ hp)

/-- Exact `konst M` transfer of `PosCoreI a`. -/
theorem posCoreI_konst_iff (a : Ω) : PosCoreI a ↔ PosCoreI (konst M a) :=
  posCovers_konst_iff (M := M) a a

/-- Exact `konst M` transfer of `next`. -/
theorem next_konst {a : Ω} (ca : (Set.Iio a).Countable) :
    ImageCore.next (konst M a) = konst M (ImageCore.next a) := by
  classical
  have hΩ := next_spec (reg_of_normalMeasure M) ca
  have hle : konst M a ≤ konst M (ImageCore.next a) := by
    rcases eq_or_lt_of_le hΩ.1 with heq | hlt
    · exact le_of_eq (congrArg (konst M) heq)
    · exact ((konst_lt (M := M) _ _).mpr hlt).le
  have hcov : Covers (konst M a) (konst M (ImageCore.next a)) :=
    (covers_konst_iff a (ImageCore.next a)).mp hΩ.2.1
  have hex : ∃ c : IterUlt M, konst M a ≤ c ∧ Covers (konst M a) c :=
    ⟨konst M (ImageCore.next a), hle, hcov⟩
  have hdef : ImageCore.next (konst M a) =
      wellFounded_lt.min {c | konst M a ≤ c ∧ Covers (konst M a) c} hex := by
    unfold ImageCore.next
    rw [dif_pos hex]
  have hmem := wellFounded_lt.min_mem {c | konst M a ≤ c ∧ Covers (konst M a) c} hex
  rw [← hdef] at hmem
  have hmin : ImageCore.next (konst M a) ≤ konst M (ImageCore.next a) := by
    rw [hdef]
    exact not_lt.mp (wellFounded_lt.not_lt_min {c | konst M a ≤ c ∧ Covers (konst M a) c}
      (show konst M (ImageCore.next a) ∈ {c | konst M a ≤ c ∧ Covers (konst M a) c} from ⟨hle, hcov⟩))
  apply le_antisymm hmin
  obtain ⟨b, hb⟩ := const_of_lt_seed (hmin.trans_lt (konst_lt_seed (ImageCore.next a) 0))
  rw [hb] at hmem ⊢
  have hab : a ≤ b := by
    by_contra hlt
    exact not_lt.mpr hmem.1 ((konst_lt (M := M) b a).mpr (not_le.mp hlt))
  have hcov_b : Covers a b := (covers_konst_iff a b).mpr hmem.2
  have hnb : ImageCore.next a ≤ b := hΩ.2.2.2 b hab hcov_b
  rcases eq_or_lt_of_le hnb with heq | hlt
  · exact le_of_eq (congrArg (konst M) heq)
  · exact ((konst_lt (M := M) _ _).mpr hlt).le

/-- Exact `konst M` transfer of `posNext`. -/
theorem posNext_konst {a : Ω} (ca : (Set.Iio a).Countable) :
    posNext (konst M a) = konst M (posNext a) := by
  classical
  have hΩ := posNext_spec (reg_of_normalMeasure M) ca
  have hcov : PosCovers (konst M a) (konst M (posNext a)) :=
    (posCovers_konst_iff a (posNext a)).mp hΩ.2.1
  have hex : ∃ c : IterUlt M, PosCovers (konst M a) c := ⟨konst M (posNext a), hcov⟩
  have hdef : posNext (konst M a) =
      wellFounded_lt.min {c | PosCovers (konst M a) c} hex := by
    unfold posNext
    rw [dif_pos hex]
  have hmem : PosCovers (konst M a) (posNext (konst M a)) := by
    rw [hdef]
    exact wellFounded_lt.min_mem {c | PosCovers (konst M a) c} hex
  have hmin : posNext (konst M a) ≤ konst M (posNext a) := by
    rw [hdef]
    exact not_lt.mp (wellFounded_lt.not_lt_min _ hcov)
  apply le_antisymm hmin
  obtain ⟨b, hb⟩ := const_of_lt_seed (hmin.trans_lt (konst_lt_seed (posNext a) 0))
  rw [hb] at hmem ⊢
  have hcov_b : PosCovers a b := (posCovers_konst_iff a b).mpr hmem
  have hnb : posNext a ≤ b := hΩ.2.2.1 b hcov_b
  rcases eq_or_lt_of_le hnb with heq | hlt
  · rw [heq]
  · exact ((konst_lt (M := M) _ _).mpr hlt).le

/-- The least positive core point of `IterUlt M` is the constant image of `C_I^+` in `Ω`. -/
theorem least_posCore_konst {a : Ω} (hpos : PosCoreI a) (hleast : ∀ b, PosCoreI b → a ≤ b) :
    PosCoreI (konst M a) ∧ ∀ c : IterUlt M, PosCoreI c → konst M a ≤ c := by
  refine ⟨(posCoreI_konst_iff a).mp hpos, fun c hc => ?_⟩
  by_contra nle
  have hlt : c < konst M a := not_le.mp nle
  obtain ⟨b, rfl⟩ := const_of_lt_seed (hlt.trans (konst_lt_seed a 0))
  have hba : b < a := (konst_lt (M := M) b a).mp hlt
  exact not_lt.mpr (hleast b ((posCoreI_konst_iff b).mpr hc)) hba

/-- Exact `konst M` transfer of `NoCrossingW`: `NoCrossingW a ↔ NoCrossingW (konst M a)`. -/
theorem noCrossingW_konst_iff (a : Ω) : NoCrossingW a ↔ NoCrossingW (konst M a) := by
  classical
  constructor
  · intro hnc zs l hf hlen
    let F : Finset (IterUlt M) := zs.toFinset ∪ {konst M a}
    obtain ⟨g, gm, gc, gf⟩ := seed_copy F
    have hsub : ∀ y ∈ zs, y ∈ F := fun y hy => Finset.mem_union_left _ (List.mem_toFinset.mpr hy)
    have hf' : Fct (zs.map g) l := (gf zs l hsub).mp hf
    have hlen' : l + 2 ≤ (zs.map g).length := by simpa using hlen
    have hga : g (konst M a) = a :=
      gc _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)) a rfl
    rcases hnc (zs.map g) l hf' hlen' with hlt | hge
    · refine Or.inl fun y hy => ?_
      by_contra hnot
      have hge_y : konst M a ≤ y := not_lt.mp hnot
      have hgy_lt : g y < a := hlt (g y) (List.mem_map_of_mem hy)
      rcases eq_or_lt_of_le hge_y with heq | hlt_y
      · rw [← heq, hga] at hgy_lt
        exact lt_irrefl a hgy_lt
      · have hgt := gm _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)) _ (hsub y hy) hlt_y
        rw [hga] at hgt
        exact lt_asymm hgt hgy_lt
    · refine Or.inr fun y hy => ?_
      by_contra hnot
      have hlt_y : y < konst M a := not_le.mp hnot
      have hgy_ge : a ≤ g y := hge (g y) (List.mem_map_of_mem hy)
      have hlt_g := gm _ (hsub y hy) _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)) hlt_y
      rw [hga] at hlt_g
      exact not_lt.mpr hgy_ge hlt_g
  · intro hnc zs l hf hlen
    have hf' : Fct (zs.map (konst M)) l := (fact_konst (M := M) zs l).mpr hf
    have hlen' : l + 2 ≤ (zs.map (konst M)).length := by simpa using hlen
    rcases hnc (zs.map (konst M)) l hf' hlen' with hlt | hge
    · exact Or.inl fun y hy => (konst_lt (M := M) y a).mp (hlt (konst M y) (List.mem_map_of_mem hy))
    · refine Or.inr fun y hy => ?_
      by_contra hnot
      exact not_lt.mpr (hge (konst M y) (List.mem_map_of_mem hy))
        ((konst_lt (M := M) y a).mpr (not_le.mp hnot))

/-- In `IterUlt M`, the first three seeds form an `l = 1` `SubtleOmega.Fact`:
`Fact [seed 0, seed 1, seed 2] 1`. -/
theorem seed_triple_fact (M : NormalMeasure Ω) :
    Fct [seed (M := M) 0, seed (M := M) 1, seed (M := M) 2] 1 := by
  have hs01 : seed (M := M) 0 < seed (M := M) 1 := seed_strictMono M (by omega)
  have hs12 : seed (M := M) 1 < seed (M := M) 2 := seed_strictMono M (by omega)
  have e1 : JointPins.up M (seed (M := M) 0) = seed (M := M) 1 := by
    have h0 := JointPins.orbit_up M 0
    have h1 := JointPins.orbit_up M 1
    rw [← h1, ← h0]; rfl
  have e2 : JointPins.up M (seed (M := M) 1) = seed (M := M) 2 := by
    have h1 := JointPins.orbit_up M 1
    have h2 := JointPins.orbit_up M 2
    rw [← h2, ← h1]; rfl
  refine fact_of_basic (c := seed (M := M) 2) (by simp) ⟨?_, ?_, ?_⟩ ?_
  · refine ⟨?_, Nat.zero_lt_one, by simp⟩
    simp [hs01, hs12, hs01.trans hs12]
  · intro F hF
    have hF_up : ∀ p ∈ F, p < JointPins.up M (seed (M := M) 1) := by
      simpa [e2] using hF
    obtain ⟨h, hmono, hup, hlt1, hkeep⟩ := ImageMover.up_back (seed (M := M) 1) F hF_up
    refine ⟨h, hmono, ?_, ?_, ?_⟩
    · intro x hx hxlt
      have hx0 : x < seed (M := M) 0 := hxlt (seed (M := M) 0) (by simp)
      have hfix_up : JointPins.up M x = x := (JointPins.up_mover M).fix x hx0
      have hmem_up : JointPins.up M x ∈ F := by rwa [hfix_up]
      simpa [hfix_up] using hup x hmem_up
    · intro i p q hp hq hqF
      match i with
      | 0 =>
        simp at hp hq
        subst hp; subst hq
        have hmem_up : JointPins.up M (seed (M := M) 0) ∈ F := by rwa [e1]
        simpa [e1] using hup (seed (M := M) 0) hmem_up
      | _ + 1 =>
        simp at hq
    · intro ys m hlow hysF
      refine ⟨hkeep ys m hlow.1 hysF, fun d hd => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
      exact (hlt1 y (hysF y hy)).trans hs12
  · intro h13 _; omega
  · intro hsuit; simp [Suitable] at hsuit

/-- **Unbounded triple reach in any measured well-order `Ω`:**
there exist `a < b` in `Ω` such that `{c : Ω | Fact [a, b, c] 1} ∈ M.U`
(hence `∀ z : Ω, ∃ c > z, Fact [a, b, c] 1`). -/
theorem exists_unbounded_triple_reach_of_normalMeasure (M : NormalMeasure Ω) :
    ∃ a b : Ω, a < b ∧ {c : Ω | Fct [a, b, c] 1} ∈ M.U := by
  have hf_ae : AE M {s | Fct ([seed (M := M) 0, seed (M := M) 1, seed (M := M) 2].map (val · s)) 1} :=
    (los' _ 1).mp (seed_triple_fact M)
  have hs012 : AE M {s | Fct [s 0, s 1, s 2] 1} := by
    refine (hf_ae.inter ((val_seed (M := M) 0).inter ((val_seed (M := M) 1).inter (val_seed (M := M) 2)))).mono ?_
    rintro s ⟨hf, e0, e1, e2⟩
    change Fct [s 0, s 1, s 2] 1
    have hf' : Fct [val (seed (M := M) 0) s, val (seed (M := M) 1) s, val (seed (M := M) 2) s] 1 := hf
    have h0 : val (seed (M := M) 0) s = s 0 := e0
    have h1 : val (seed (M := M) 1) s = s 1 := e1
    have h2 : val (seed (M := M) 2) s = s 2 := e2
    rwa [h0, h1, h2] at hf'
  have h1 : {a : Ω | AE M {s | Fct [a, s 0, s 1] 1}} ∈ M.U := ImageMover.slice hs012
  obtain ⟨a, ha⟩ := M.U.nonempty_of_mem h1
  have h2 : {b : Ω | AE M {s | Fct [a, b, s 0] 1}} ∈ M.U := ImageMover.slice ha
  obtain ⟨b, hab, hb⟩ := M.U.nonempty_of_mem (M.U.inter_mem (M.tail a) h2)
  have h3 : {c : Ω | AE M {s | Fct [a, b, c] 1}} ∈ M.U := ImageMover.slice hb
  refine ⟨a, b, hab, Filter.mem_of_superset h3 fun c hc => ?_⟩
  obtain ⟨_, hfc⟩ := hc.nonempty
  exact hfc

/-- **Unbounded prefix-below-`seed 0` triple in `IterUlt M`:**
there exist `a < b` in `Ω` such that for EVERY `c ≥ seed 0` in `IterUlt M`,
`Fact [konst M a, konst M b, c] 1`. -/
theorem exists_prefix_fact_at_seed_zero (M : NormalMeasure Ω) :
    ∃ a b : Ω, a < b ∧ ∀ c : IterUlt M, seed (M := M) 0 ≤ c →
      Fct [konst M a, konst M b, c] 1 := by
  obtain ⟨a, b, hab, hU⟩ := exists_unbounded_triple_reach_of_normalMeasure M
  refine ⟨a, b, hab, fun c hc => ?_⟩
  have hae : AE M {s | Fct [a, b, s 0] 1} := by
    refine ⟨1, ?_⟩
    change {x : Ω | prodMem M 0 {xs : Fin 0 → Ω |
      ∀ s : ℕ → Ω, (∀ i : Fin 1, s i = Fin.cons (α := fun _ => Ω) x xs i) →
        Fct [a, b, s 0] 1}} ∈ M.U
    refine Filter.mem_of_superset hU fun x hx => ?_
    change ∀ s : ℕ → Ω, (∀ i : Fin 1, s i = Fin.cons (α := fun _ => Ω) x Fin.elim0 i) →
      Fct [a, b, s 0] 1
    intro s hs
    have hs0 : s 0 = x := hs 0
    rw [hs0]
    exact hx
  have hf_seed0 : Fct [konst M a, konst M b, seed (M := M) 0] 1 := by
    refine (los' [konst M a, konst M b, seed (M := M) 0] 1).mpr ?_
    refine (hae.inter ((val_konst (M := M) a).inter ((val_konst (M := M) b).inter (val_seed (M := M) 0)))).mono ?_
    rintro s ⟨hf, ea, eb, e0⟩
    change Fct [val (konst M a) s, val (konst M b) s, val (seed (M := M) 0) s] 1
    have ha' : val (konst M a) s = a := ea
    have hb' : val (konst M b) s = b := eb
    have h0' : val (seed (M := M) 0) s = s 0 := e0
    rw [ha', hb', h0']
    exact hf
  have hpos0 : PosCoreI (seed (M := M) 0) := posCoreI_of_coreI (seed_coreI M)
  have hlt : ∀ y ∈ ([konst M a, konst M b] : List (IterUlt M)), y < seed (M := M) 0 := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact konst_lt_seed a 0
    · exact konst_lt_seed b 0
  simpa using fact_lift_of_posCoreI hpos0 hc hlt (by simpa using hf_seed0)

/-- **`CoreI (seed 0) ∧ ¬ NoCrossingW (seed 0)`:**
`NoCrossingW` is NOT a necessary condition for `CoreI` in general — the first seed of any
iterated ultrapower is a `CoreI` point crossed by `Fact [konst M a, konst M b, seed 0] 1`. -/
theorem seed_zero_coreI_and_not_noCrossingW (M : NormalMeasure Ω) :
    CoreI (seed (M := M) 0) ∧ ¬ NoCrossingW (seed (M := M) 0) := by
  refine ⟨seed_coreI M, fun hnc => ?_⟩
  obtain ⟨a, b, -, hfact⟩ := exists_prefix_fact_at_seed_zero M
  rcases hnc [konst M a, konst M b, seed (M := M) 0] 1 (hfact (seed (M := M) 0) le_rfl) (by simp) with hlt | hge
  · exact lt_irrefl (seed (M := M) 0) (hlt (seed (M := M) 0) (by simp))
  · exact not_lt.mpr (hge (konst M a) (by simp)) (konst_lt_seed a 0)

end IterUltTransferAndSeedZero

/-! ### 4. `R1Calculator` kernel checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 ONote.zero
private def oOmegaPowOmegaEnd : ONote := ONote.oadd oOmega 1 oOmegaAdd1
private def oOmegaPowOmegaAdd1 : ONote := ONote.oadd oOmegaAdd1 1 ONote.zero
private def oOmegaPowOmegaAdd1End : ONote :=
  ONote.oadd oOmegaAdd1 1 (ONote.oadd oOne 1 (ONote.oadd ONote.zero 2 ONote.zero))

theorem r1_endpoint_omega :
    endpoint oOmega = oOmegaAdd1 := by decide

theorem r1_endpoint_omega_pow_omega :
    endpoint oOmegaPowOmega = oOmegaPowOmegaEnd := by decide

theorem r1_endpoint_omega_pow_omega_add_one :
    endpoint oOmegaPowOmegaAdd1 = oOmegaPowOmegaAdd1End := by decide

theorem r1_intervalCheck_omega_pow_omega :
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaEnd, by decide⟩ = true := by decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreLiftAndInvariance

#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.refl_lift_of_posCoreI
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.fact_lift_of_posCoreI
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.fact_tail_iff_of_posCoreI
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.fact_triple_tail_iff_of_posCoreI
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.exists_crossing_triple_posCoreI_iff
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.botI_initial
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.covers_iff_initial
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.posCovers_iff_initial
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.posCoreI_iff_initial
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.next_initial
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.posNext_initial
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.stageOneI_initial
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.posStageOneI_initial
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.leastCoreI_initial
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.leastPosCoreI_initial
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.stageOneI_eq_leastCoreI_iff_initial
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.posStageOneI_eq_leastPosCoreI_iff_initial
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.noCrossingW_bwd_initial
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.reg_of_normalMeasure
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.covers_konst_iff
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.posCovers_konst_iff
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.posCoreI_konst_iff
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.next_konst
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.posNext_konst
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.least_posCore_konst
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.noCrossingW_konst_iff
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.seed_triple_fact
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.exists_unbounded_triple_reach_of_normalMeasure
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.exists_prefix_fact_at_seed_zero
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.seed_zero_coreI_and_not_noCrossingW
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.r1_endpoint_omega
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.r1_endpoint_omega_pow_omega
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.r1_endpoint_omega_pow_omega_add_one
#print axioms LogicUnity.CrossRepo.ImageCoreLiftAndInvariance.r1_intervalCheck_omega_pow_omega
