import LogicUnity.CrossRepo.ImageCoreSignedRestart
import LogicUnity.CrossRepo.ImageCorePosStageOne
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`I`-Side): Successor Non-Movement in `SubtleOmega.Fact`,
# Two-Sided Pinning & Reset-Insertion Reduction on `ImageCore`, Exact `[ω, ω + 1, ω + 2]` Pinning,
# and Stage-1 Toy-Model Separation

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side `S_I = C_I` /
`Covers S_I S_I` and positive `S_I^+ = C_I^+` / `PosCovers S_I^+ S_I^+`).

All results are unconditional in ZFC (no normal measure, no large-cardinal hypothesis).

## Main results

1. **Successor Non-Movement & Covering-Preservation Laws of `SubtleOmega.Fact` (ZFC, any well-order `Ω`):**
   - `fact_of_length_eq_succ`: every strictly increasing list of length `l + 1` (`0 < l`) is a
     trivial `Fact`.
   - `exists_lt_head_of_fact`: no nontrivial `Fact zs l` (`l + 2 ≤ zs.length`) has a minimal head.
   - `not_covBy_head_of_fact`: no nontrivial `Fact zs l` (`l + 2 ≤ zs.length`) has a successor
     head (`∀ r, ¬ (r ⋖ zs[0])`).
   - `covBy_shift_of_fact`: if `Fact zs l`, `i + l + 2 < zs.length`, and `zs[i] ⋖ zs[i + 1]`,
     then `zs[i + l] ⋖ zs[i + 1 + l]`.
   - `isSuccLimit_head_of_fact_ordinal` & `isSuccLimit_head_triple_ordinal`: on `Ordinal.{u}`,
     every nontrivial `Fact zs l` (in particular every `Fact [a, b, c] 1`) has a limit ordinal head.

2. **`I`-Side Two-Sided Pinning (`LowerPinPosI`, `UpperPinPosI`, `LowerPinSignedI`, `UpperPinSignedI`)
   and `Fact`-Maximal Upper Pins (ZFC, any `Reg` well-order `Ω`):**
   - `posCovers_succ_of_twoSidedPin` & `covers_succ_of_twoSidedPin`: if `q ⋖ p` and `q` is
     two-sided pinned below `B`, then `PosCovers q B → PosCovers p B` (resp. `Covers q B → Covers p B`).
   - `lowerPinPosI_of_covBy`: every successor `r ⋖ q` is automatically a positive (and signed)
     lower pin.
   - `upperPinPosI_of_factTopMax`, `upperPinPosI_of_tripleMidMax`, `upperPinSignedI_of_negFactTopMax`:
     concrete positive and signed upper-pin suppliers from maximal `Fact` tops, maximal triple
     middles, and negative-fact tops.
   - `not_twoSidedPin_at_stageOneI_threshold`, `not_upperPinSignedI_of_covBy_at_stageOneI_threshold`,
     `not_twoSidedPin_at_posStageOneI_threshold`: at any strict gap `S_I < C_I` (or `S_I^+ < C_I^+`),
     the least failing parameter's predecessor `q` (`q ⋖ p`) is never two-sided pinned (and if
     `r ⋖ q`, `q` is not upper-pinned).
   - `stageOneI_eq_leastCoreI_of_twoSidedPin_or_signedRelCutAt`: `S_I = C_I` follows if every
     `q < S_I` with `Covers q S_I` is either two-sided signed pinned below `S_I` or lies strictly
     below a `SignedRelCutAt reg D` cut with `LimitOfTopsI reg D`.

3. **Exact Successor-Insertion / Reset-Preservation Reduction on `I` (ZFC, any well-order `Ω`):**
   - `resetAt q f x := if x = q then q else f x`.
   - `succInsert_pos_of_reset` & `succInsert_signed_of_reset`: at `r ⋖ q ⋖ p` with `q < B`,
     `PosCovers p B` (resp. `Covers p B`) reduces exactly to reset-preservation (resp.
     reset-preservation & reflection) on nontrivial `Fact`s `ys ⊆ F` containing `q` (which
     automatically satisfy `ys[0] < q` by Section 1).

4. **Exact Calibration `Fact [ω, b, c] 1 ↔ b = ω + 1 ∧ c = ω + 2` on `Ordinal.{0}` & Concrete
   Positive Two-Sided Pinning at `ω + 1` and `ω + 2` (ZFC):**
   - `fact_omega_succ_triple`, `fact_omega_triple_iff`.
   - `twoSidedPin_omega_add_one` & `twoSidedPin_omega_add_two`.

5. **Stage-1 Toy-Model Separation on `Ordinal.{0}` (ZFC):**
   - Explicit `Shape`-valid `toyR : Data Ordinal.{0}` with
     `nextR toyR 0 = ω + ω`, `posNextR toyR 0 = ω + ω`,
     `¬ PosCoversR toyR (ω + 1) (ω + ω)`, `CoreR toyR (ω + ω + ω)`, and
     `∀ b, PosCoreR toyR b → ω + ω + ω ≤ b`, giving
     `S_R^+ = S_R = ω + ω < ω + ω + ω = C_R^+ = C_R`.
   - Proves that purely `Copy`/`PosCopy`/order-theoretic axioms on `ImageCore` cannot close
     `S_I = C_I` or `S_I^+ = C_I^+`; any proof must use the internal structure of `SubtleOmega.Fact`.

6. **`R1Calculator` kernel checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCoreSuccessorPins

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
open LogicUnity.CrossRepo.ImageCorePosStageOne
open LogicUnity.CrossRepo.ImageCoreSignedRestart
open Ordinal
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact
local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape

/-! ### 1. Successor Non-Movement & Covering-Preservation Laws of `SubtleOmega.Fact` -/

section FactSuccessorLaws

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Every strictly increasing list of length `l + 1` with `0 < l` is a trivial `Fact`. -/
theorem fact_of_length_eq_succ {ys : List Ω} {l : ℕ}
    (hpw : ys.Pairwise (· < ·)) (hl : 0 < l) (hlen : ys.length = l + 1) :
    Fct ys l := by
  have hne : ys ≠ [] := by intro h; simp [h] at hlen
  have he : ys.getLast? = some (ys.getLast hne) := List.getLast?_eq_some_getLast hne
  refine fact_of_basic he ⟨⟨hpw, hl, by omega⟩, ?_, ?_⟩ ?_
  · intro F _
    refine ⟨id, fun _ _ _ _ h => h, fun _ _ _ => rfl, ?_, fun zs m hz _ => by simpa using hz⟩
    intro i a b _ hb _
    have hi := (List.getElem?_eq_some_iff.mp hb).1
    simp only [List.length_dropLast] at hi
    omega
  · intro hl3 hlen6
    omega
  · rintro ⟨h1, h2⟩
    omega

/-- No nontrivial `Fact zs l` (`l + 2 ≤ zs.length`) can have a minimum element as its head `zs[0]`. -/
theorem exists_lt_head_of_fact {zs : List Ω} {l : ℕ}
    (hf : Fct zs l) (hlen : l + 2 ≤ zs.length) :
    ∃ x : Ω, x < zs[0]'(by omega) := by
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  let c := zs.getLast hne
  have he : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
  have hrefl := (fact_unfold he hf).1.2.1
  have hc_eq : c = zs[zs.length - 1]'(by omega) := List.getLast_eq_getElem hne
  have h0l : zs[0]'(by omega) < zs[l]'(by omega) :=
    List.pairwise_iff_getElem.mp hsh.1 0 l (by omega) (by omega) hsh.2.1
  have hlc : zs[l]'(by omega) < c := by
    rw [hc_eq]
    exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) (by omega) (by omega) (by omega)
  let F : Finset Ω := {zs[0]'(by omega), zs[l]'(by omega)}
  have hFlt : ∀ y ∈ F, y < c := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact h0l.trans hlc
    · rw [Finset.mem_singleton.mp hy]; exact hlc
  obtain ⟨h, hmono, -, hpin, -⟩ := hrefl F hFlt
  have h0_eq : zs.dropLast[0]? = some (zs[0]'(by omega)) := by
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_dropLast]
  have hl_eq : zs.dropLast[0 + l]? = some (zs[l]'(by omega)) := by
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_dropLast]
    simp
  have hhl : h (zs[l]'(by omega)) = zs[0]'(by omega) :=
    hpin 0 (zs[0]'(by omega)) (zs[l]'(by omega)) h0_eq hl_eq (by simp [F])
  have hlt : h (zs[0]'(by omega)) < h (zs[l]'(by omega)) :=
    hmono _ (by simp [F]) _ (by simp [F]) h0l
  rw [hhl] at hlt
  exact ⟨_, hlt⟩

/-- **Successor Head Non-Movement:** no nontrivial `Fact zs l` (`l + 2 ≤ zs.length`) can have
an immediate predecessor below its head `zs[0]`. -/
theorem not_covBy_head_of_fact {zs : List Ω} {l : ℕ}
    (hf : Fct zs l) (hlen : l + 2 ≤ zs.length) (r : Ω) :
    ¬ (r ⋖ zs[0]'(by omega)) := by
  intro hcov
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  let c := zs.getLast hne
  have he : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
  have hrefl := (fact_unfold he hf).1.2.1
  have hc_eq : c = zs[zs.length - 1]'(by omega) := List.getLast_eq_getElem hne
  have h0l : zs[0]'(by omega) < zs[l]'(by omega) :=
    List.pairwise_iff_getElem.mp hsh.1 0 l (by omega) (by omega) hsh.2.1
  have hlc : zs[l]'(by omega) < c := by
    rw [hc_eq]
    exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) (by omega) (by omega) (by omega)
  let F : Finset Ω := {r, zs[0]'(by omega), zs[l]'(by omega)}
  have hFlt : ∀ y ∈ F, y < c := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hcov.1.trans (h0l.trans hlc)
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact h0l.trans hlc
      · rw [Finset.mem_singleton.mp hy]; exact hlc
  obtain ⟨h, hmono, hfix, hpin, -⟩ := hrefl F hFlt
  have hr_low : ∀ z ∈ zs.dropLast, r < z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    have hi_len : i < zs.length := by simp only [List.length_dropLast] at hi; omega
    rw [List.getElem_dropLast]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact hcov.1
    · exact hcov.1.trans (List.pairwise_iff_getElem.mp hsh.1 0 i (by omega) hi_len hipos)
  have hhr : h r = r := hfix r (by simp [F]) hr_low
  have h0_eq : zs.dropLast[0]? = some (zs[0]'(by omega)) := by
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_dropLast]
  have hl_eq : zs.dropLast[0 + l]? = some (zs[l]'(by omega)) := by
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_dropLast]
    simp
  have hhl : h (zs[l]'(by omega)) = zs[0]'(by omega) :=
    hpin 0 (zs[0]'(by omega)) (zs[l]'(by omega)) h0_eq hl_eq (by simp [F])
  have h1 : r < h (zs[0]'(by omega)) := by
    rw [← hhr]
    exact hmono _ (by simp [F]) _ (by simp [F]) hcov.1
  have h2 : h (zs[0]'(by omega)) < zs[0]'(by omega) := by
    have hlt : h (zs[0]'(by omega)) < h (zs[l]'(by omega)) :=
      hmono _ (by simp [F]) _ (by simp [F]) h0l
    rwa [hhl] at hlt
  exact hcov.2 h1 h2

/-- **Covering-Preservation under `+ l` Shift:** if `Fact zs l`, `i + l + 2 < zs.length`, and
`zs[i] ⋖ zs[i + 1]`, then `zs[i + l] ⋖ zs[i + 1 + l]`. -/
theorem covBy_shift_of_fact {zs : List Ω} {l i : ℕ}
    (hf : Fct zs l) (hi : i + l + 2 < zs.length)
    (hcov : zs[i]'(by omega) ⋖ zs[i + 1]'(by omega)) :
    zs[i + l]'(by omega) ⋖ zs[i + 1 + l]'(by omega) := by
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hi
  let c := zs.getLast hne
  have he : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
  have hrefl := (fact_unfold he hf).1.2.1
  have hc_eq : c = zs[zs.length - 1]'(by omega) := List.getLast_eq_getElem hne
  have hlt : zs[i + l]'(by omega) < zs[i + 1 + l]'(by omega) :=
    List.pairwise_iff_getElem.mp hsh.1 (i + l) (i + 1 + l) (by omega) (by omega) (by omega)
  refine ⟨hlt, fun u hu1 hu2 => ?_⟩
  have htop : zs[i + 1 + l]'(by omega) < c := by
    rw [hc_eq]
    exact List.pairwise_iff_getElem.mp hsh.1 (i + 1 + l) (zs.length - 1) (by omega) (by omega) (by omega)
  let F : Finset Ω := {zs[i + l]'(by omega), u, zs[i + 1 + l]'(by omega)}
  have hFlt : ∀ y ∈ F, y < c := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hlt.trans htop
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hu2.trans htop
      · rw [Finset.mem_singleton.mp hy]; exact htop
  obtain ⟨h, hmono, -, hpin, -⟩ := hrefl F hFlt
  have hi_eq : zs.dropLast[i]? = some (zs[i]'(by omega)) := by
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_dropLast]
  have hi1_eq : zs.dropLast[i + 1]? = some (zs[i + 1]'(by omega)) := by
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_dropLast]
  have hil_eq : zs.dropLast[i + l]? = some (zs[i + l]'(by omega)) := by
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_dropLast]
  have hi1l_eq : zs.dropLast[(i + 1) + l]? = some (zs[i + 1 + l]'(by omega)) := by
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_dropLast]
  have hh1 : h (zs[i + l]'(by omega)) = zs[i]'(by omega) :=
    hpin i _ _ hi_eq hil_eq (by simp [F])
  have hh2 : h (zs[i + 1 + l]'(by omega)) = zs[i + 1]'(by omega) :=
    hpin (i + 1) _ _ hi1_eq hi1l_eq (by simp [F])
  have h1 : zs[i]'(by omega) < h u := by
    rw [← hh1]; exact hmono _ (by simp [F]) _ (by simp [F]) hu1
  have h2 : h u < zs[i + 1]'(by omega) := by
    rw [← hh2]; exact hmono _ (by simp [F]) _ (by simp [F]) hu2
  exact hcov.2 h1 h2

/-- Specialization of `not_covBy_head_of_fact` to triples `Fact [a, b, c] 1`. -/
theorem not_covBy_head_triple {a b c r : Ω} (hf : Fct [a, b, c] 1) : ¬ (r ⋖ a) :=
  not_covBy_head_of_fact hf (by simp) r

/-- On `Ordinal.{u}`, every nontrivial `Fact zs l` (`l + 2 ≤ zs.length`) has a limit ordinal head. -/
theorem isSuccLimit_head_of_fact_ordinal {zs : List Ordinal.{u}} {l : ℕ}
    (hf : Fct zs l) (hlen : l + 2 ≤ zs.length) :
    Order.IsSuccLimit (zs[0]'(by omega)) := by
  refine ⟨?_, ?_⟩
  · intro hmin
    obtain ⟨x, hx⟩ := exists_lt_head_of_fact hf hlen
    exact not_lt_of_ge (hmin hx.le) hx
  · intro r hcov
    exact not_covBy_head_of_fact hf hlen r hcov

/-- On `Ordinal.{u}`, every `Fact [a, b, c] 1` has `Order.IsSuccLimit a`. -/
theorem isSuccLimit_head_triple_ordinal {a b c : Ordinal.{u}} (hf : Fct [a, b, c] 1) :
    Order.IsSuccLimit a :=
  isSuccLimit_head_of_fact_ordinal hf (by simp)

end FactSuccessorLaws

/-! ### 2. `I`-Side Two-Sided Pinning & `Fact`-Maximal Upper Pins -/

section TwoSidedPinI

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Positive lower pin at `q` below `B`: some finite set `F ∋ q` forces `q ≤ h q` on every
`PosCopy q F h` bounded below `B`. -/
def LowerPinPosI (B q : Ω) : Prop :=
  ∃ F : Finset Ω, q ∈ F ∧ ∀ h, PosCopy q F h → (∀ x ∈ F, h x < B) → q ≤ h q

/-- Positive upper pin at `q` below `B`: some finite set `F ∋ q` forces `h q ≤ q` on every
`PosCopy q F h` bounded below `B`. -/
def UpperPinPosI (B q : Ω) : Prop :=
  ∃ F : Finset Ω, q ∈ F ∧ ∀ h, PosCopy q F h → (∀ x ∈ F, h x < B) → h q ≤ q

/-- Signed lower pin at `q` below `B`. -/
def LowerPinSignedI (B q : Ω) : Prop :=
  ∃ F : Finset Ω, q ∈ F ∧ ∀ h, Copy q F h → (∀ x ∈ F, h x < B) → q ≤ h q

/-- Signed upper pin at `q` below `B`. -/
def UpperPinSignedI (B q : Ω) : Prop :=
  ∃ F : Finset Ω, q ∈ F ∧ ∀ h, Copy q F h → (∀ x ∈ F, h x < B) → h q ≤ q

theorem LowerPinPosI.toSigned {B q : Ω} (h : LowerPinPosI B q) : LowerPinSignedI B q :=
  let ⟨F, hq, hF⟩ := h
  ⟨F, hq, fun g cg hlt => hF g (posCopy_of_copy cg) hlt⟩

theorem UpperPinPosI.toSigned {B q : Ω} (h : UpperPinPosI B q) : UpperPinSignedI B q :=
  let ⟨F, hq, hF⟩ := h
  ⟨F, hq, fun g cg hlt => hF g (posCopy_of_copy cg) hlt⟩

/-- **Positive Two-Sided Pinning Law on `I`:** if `q ⋖ p`, `PosCovers q B`, and `q` is both a
positive lower pin and a positive upper pin below `B`, then `PosCovers p B`. -/
theorem posCovers_succ_of_twoSidedPin {B q p : Ω} (hcov : q ⋖ p)
    (hq : PosCovers q B) (hlow : LowerPinPosI B q) (hup : UpperPinPosI B q) :
    PosCovers p B := by
  classical
  obtain ⟨FL, hqL, hFL⟩ := hlow
  obtain ⟨FU, hqU, hFU⟩ := hup
  intro F
  let G : Finset Ω := F ∪ FL ∪ FU
  obtain ⟨h, ch, hlt⟩ := hq G
  have hle1 : q ≤ h q :=
    hFL h (posCopy_mono_subset ch (fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
      (fun x hx => hlt x (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
  have hle2 : h q ≤ q :=
    hFU h (posCopy_mono_subset ch (fun x hx => Finset.mem_union_right _ hx))
      (fun x hx => hlt x (Finset.mem_union_right _ hx))
  have hhq : h q = q := le_antisymm hle2 hle1
  have hFsub : F ⊆ G := fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  refine ⟨h, ⟨fun x hx y hy hxy => ch.1 x (hFsub hx) y (hFsub hy) hxy, ?_,
    fun ys m hys hf => ch.2.2 ys m (fun y hy => hFsub (hys y hy)) hf⟩,
    fun x hx => hlt x (hFsub hx)⟩
  intro x hx hxp
  have hxq : x ≤ q := by
    by_contra hnot
    exact hcov.2 (not_le.mp hnot) hxp
  rcases hxq.lt_or_eq with hltq | rfl
  · exact ch.2.1 x (hFsub hx) hltq
  · exact hhq

/-- **Signed Two-Sided Pinning Law on `I`:** if `q ⋖ p`, `Covers q B`, and `q` is both a
signed lower pin and a signed upper pin below `B`, then `Covers p B`. -/
theorem covers_succ_of_twoSidedPin {B q p : Ω} (hcov : q ⋖ p)
    (hq : Covers q B) (hlow : LowerPinSignedI B q) (hup : UpperPinSignedI B q) :
    Covers p B := by
  classical
  obtain ⟨FL, hqL, hFL⟩ := hlow
  obtain ⟨FU, hqU, hFU⟩ := hup
  intro F
  let G : Finset Ω := F ∪ FL ∪ FU
  obtain ⟨h, ch, hlt⟩ := hq G
  have hle1 : q ≤ h q :=
    hFL h (copy_mono_subset ch (fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
      (fun x hx => hlt x (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
  have hle2 : h q ≤ q :=
    hFU h (copy_mono_subset ch (fun x hx => Finset.mem_union_right _ hx))
      (fun x hx => hlt x (Finset.mem_union_right _ hx))
  have hhq : h q = q := le_antisymm hle2 hle1
  have hFsub : F ⊆ G := fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  refine ⟨h, ⟨fun x hx y hy hxy => ch.1 x (hFsub hx) y (hFsub hy) hxy, ?_,
    fun ys m hys => ch.2.2 ys m (fun y hy => hFsub (hys y hy))⟩,
    fun x hx => hlt x (hFsub hx)⟩
  intro x hx hxp
  have hxq : x ≤ q := by
    by_contra hnot
    exact hcov.2 (not_le.mp hnot) hxp
  rcases hxq.lt_or_eq with hltq | rfl
  · exact ch.2.1 x (hFsub hx) hltq
  · exact hhq

/-- Every successor `r ⋖ q` is automatically a positive (and hence signed) lower pin below any `B`. -/
theorem lowerPinPosI_of_covBy (B : Ω) {r q : Ω} (hcov : r ⋖ q) : LowerPinPosI B q := by
  refine ⟨{r, q}, by simp, fun h ch _ => ?_⟩
  have hhr : h r = r := ch.2.1 r (by simp) hcov.1
  have hlt : r < h q := by
    rw [← hhr]
    exact ch.1 r (by simp) q (by simp) hcov.1
  by_contra hnot
  exact hcov.2 hlt (not_le.mp hnot)

/-- **Positive `Fact`-Top Maximum Upper Pin:** if `q` is the greatest top `< B` of `Fact (xs ++ [·]) l`
with `xs ⊆ Iio q`, then `UpperPinPosI B q`. -/
theorem upperPinPosI_of_factTopMax {B q : Ω} {xs : List Ω} {l : ℕ}
    (hxs : ∀ x ∈ xs, x < q) (hf : Fct (xs ++ [q]) l)
    (hmax : ∀ c < B, Fct (xs ++ [c]) l → c ≤ q) :
    UpperPinPosI B q := by
  classical
  let F : Finset Ω := insert q xs.toFinset
  refine ⟨F, Finset.mem_insert_self q _, fun h ch hlt => ?_⟩
  have hsub : ∀ y ∈ xs ++ [q], y ∈ F := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hy)
    · rw [List.mem_singleton.mp hy]; exact Finset.mem_insert_self _ _
  have hmap : (xs ++ [q]).map h = xs ++ [h q] := by
    rw [List.map_append, List.map_singleton]
    congr 1
    calc xs.map h = xs.map id :=
          List.map_congr_left fun x hx => ch.2.1 x (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)) (hxs x hx)
      _ = xs := List.map_id xs
  have hf' : Fct (xs ++ [h q]) l := by
    rw [← hmap]
    exact ch.2.2 (xs ++ [q]) l hsub hf
  exact hmax (h q) (hlt q (Finset.mem_insert_self _ _)) hf'

/-- **Positive Triple-Middle Maximum Upper Pin:** if `Fact [a, q, c] 1` with `a < q`, and every
`Fact [a, b', c'] 1` with `c' < B` has `b' ≤ q`, then `UpperPinPosI B q`. -/
theorem upperPinPosI_of_tripleMidMax {B a q c : Ω}
    (haq : a < q) (hf : Fct [a, q, c] 1)
    (hmax : ∀ b' c', c' < B → Fct [a, b', c'] 1 → b' ≤ q) :
    UpperPinPosI B q := by
  let F : Finset Ω := {a, q, c}
  refine ⟨F, by simp [F], fun h ch hlt => ?_⟩
  have hsub : ∀ y ∈ ([a, q, c] : List Ω), y ∈ F := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> simp [F]
  have hha : h a = a := ch.2.1 a (by simp [F]) haq
  have hf' : Fct [a, h q, h c] 1 := by
    have := ch.2.2 [a, q, c] 1 hsub hf
    simpa [hha] using this
  exact hmax (h q) (h c) (hlt c (by simp [F])) hf'

/-- **Signed Negative-Fact Upper Pin:** if `¬ Fact (xs ++ [q]) l` (`xs ⊆ Iio q`) while every
`c ∈ (q, B)` satisfies `Fact (xs ++ [c]) l`, then `UpperPinSignedI B q`. -/
theorem upperPinSignedI_of_negFactTopMax {B q : Ω} {xs : List Ω} {l : ℕ}
    (hxs : ∀ x ∈ xs, x < q) (hnf : ¬ Fct (xs ++ [q]) l)
    (hpos : ∀ c < B, q < c → Fct (xs ++ [c]) l) :
    UpperPinSignedI B q := by
  classical
  let F : Finset Ω := insert q xs.toFinset
  refine ⟨F, Finset.mem_insert_self q _, fun h ch hlt => ?_⟩
  have hsub : ∀ y ∈ xs ++ [q], y ∈ F := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hy)
    · rw [List.mem_singleton.mp hy]; exact Finset.mem_insert_self _ _
  have hmap : (xs ++ [q]).map h = xs ++ [h q] := by
    rw [List.map_append, List.map_singleton]
    congr 1
    calc xs.map h = xs.map id :=
          List.map_congr_left fun x hx => ch.2.1 x (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)) (hxs x hx)
      _ = xs := List.map_id xs
  by_contra hnot
  have hqlt : q < h q := not_le.mp hnot
  have hf' : Fct (xs ++ [h q]) l := hpos (h q) (hlt q (Finset.mem_insert_self _ _)) hqlt
  rw [← hmap] at hf'
  exact hnf ((ch.2.2 (xs ++ [q]) l hsub).mpr hf')

/-- At any strict stage-1 gap `S_I < C_I`, the threshold predecessor `q` (`q ⋖ p < S_I`) is
never two-sided signed pinned below `S_I`. -/
theorem not_twoSidedPin_at_stageOneI_threshold (reg : Reg Ω) {q p : Ω}
    (hcov : q ⋖ p) (hq : Covers q (stageOneI reg)) (hnp : ¬ Covers p (stageOneI reg)) :
    ¬ (LowerPinSignedI (stageOneI reg) q ∧ UpperPinSignedI (stageOneI reg) q) := by
  rintro ⟨hlow, hup⟩
  exact hnp (covers_succ_of_twoSidedPin hcov hq hlow hup)

/-- If the threshold predecessor `q` at a strict gap `S_I < C_I` is itself a successor (`r ⋖ q`),
then `q` is not a signed upper pin below `S_I`. -/
theorem not_upperPinSignedI_of_covBy_at_stageOneI_threshold (reg : Reg Ω) {r q p : Ω}
    (hrq : r ⋖ q) (hqp : q ⋖ p) (hq : Covers q (stageOneI reg))
    (hnp : ¬ Covers p (stageOneI reg)) :
    ¬ UpperPinSignedI (stageOneI reg) q := fun hup =>
  hnp (covers_succ_of_twoSidedPin hqp hq (lowerPinPosI_of_covBy (stageOneI reg) hrq).toSigned hup)

/-- At any strict positive stage-1 gap `S_I^+ < C_I^+`, the threshold predecessor `q` (`q ⋖ p`)
is never two-sided positively pinned below `S_I^+`. -/
theorem not_twoSidedPin_at_posStageOneI_threshold (reg : Reg Ω) {q p : Ω}
    (hcov : q ⋖ p) (hq : PosCovers q (posStageOneI reg))
    (hnp : ¬ PosCovers p (posStageOneI reg)) :
    ¬ (LowerPinPosI (posStageOneI reg) q ∧ UpperPinPosI (posStageOneI reg) q) := by
  rintro ⟨hlow, hup⟩
  exact hnp (posCovers_succ_of_twoSidedPin hcov hq hlow hup)

/-- **Combined Two-Sided Pin / Signed Restart Collapse Criterion on `I`:**
`S_I = C_I` holds if every `q < S_I` with `Covers q S_I` is either two-sided signed pinned
below `S_I`, or lies strictly below a `SignedRelCutAt reg D` cut satisfying `LimitOfTopsI reg D`. -/
theorem stageOneI_eq_leastCoreI_of_twoSidedPin_or_signedRelCutAt (reg : Reg Ω)
    (h : ∀ q < stageOneI reg, Covers q (stageOneI reg) →
      (LowerPinSignedI (stageOneI reg) q ∧ UpperPinSignedI (stageOneI reg) q) ∨
      ∃ D, q < D ∧ SignedRelCutAt reg D ∧ LimitOfTopsI reg D) :
    stageOneI reg = leastCoreI reg := by
  by_contra hne
  have hlt : stageOneI reg < leastCoreI reg :=
    lt_of_le_of_ne (stageOneI_le_leastCoreI reg) hne
  obtain ⟨q, p, hqp, hpS, hcovq, hncovp, -⟩ :=
    exists_least_failing_param_covBy_of_stageOneI_lt_leastCoreI reg hlt
  have hqS : q < stageOneI reg := hqp.1.trans hpS
  rcases h q hqS hcovq with ⟨hlow, hup⟩ | ⟨D, hqD, hcut, hlim⟩
  · exact hncovp (covers_succ_of_twoSidedPin hqp hcovq hlow hup)
  · have hcovD : Covers D (stageOneI reg) := covers_stageOneI_of_signedRelCutAt reg hcut hlim
    have hpD : p ≤ D := by
      by_contra hnot
      exact hqp.2 hqD (not_le.mp hnot)
    exact hncovp (hcovD.mono_left hpD)

end TwoSidedPinI

/-! ### 3. Exact Successor-Insertion / Reset-Preservation Reduction on `I` -/

section SuccessorInsertionI

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Reset a copy `f` at a single point `q`: keep `q` fixed and act by `f` everywhere else. -/
def resetAt [DecidableEq Ω] (q : Ω) (f : Ω → Ω) (x : Ω) : Ω :=
  if x = q then q else f x

theorem resetAt_strictMono_fix_bound [DecidableEq Ω] {B q p : Ω} {F : Finset Ω} {f : Ω → Ω}
    (hqp : q ⋖ p) (hqB : q < B) (hqle : q ≤ f q)
    (hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y)
    (hfix : ∀ x ∈ F, x < q → f x = x)
    (hbound : ∀ x ∈ F, f x < B) :
    (∀ x ∈ F, ∀ y ∈ F, x < y → resetAt q f x < resetAt q f y) ∧
    (∀ x ∈ F, x < p → resetAt q f x = x) ∧
    (∀ x ∈ F, resetAt q f x < B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [resetAt]
    split_ifs with h1 h2 h2
    · subst h1; subst h2; exact (lt_irrefl _ hxy).elim
    · subst h1
      exact hqle.trans_lt (hmono x hx y hy hxy)
    · subst h2
      rw [hfix x hx hxy]
      exact hxy
    · exact hmono x hx y hy hxy
  · intro x hx hxp
    have hxq : x ≤ q := by
      by_contra hnot
      exact hqp.2 (not_le.mp hnot) hxp
    simp only [resetAt]
    rcases hxq.lt_or_eq with hlt | rfl
    · rw [if_neg hlt.ne]
      exact hfix x hx hlt
    · rw [if_pos rfl]
  · intro x hx
    simp only [resetAt]
    split_ifs
    · exact hqB
    · exact hbound x hx

/-- **Positive Successor-Insertion Reduction on `I`:**
at a successor `r ⋖ q ⋖ p` with `q < B`, `PosCovers p B` holds if every finite `F ⊇ {r, q}`
admits a `PosCopy q F f` below `B` whose reset `resetAt q f` preserves nontrivial `Fact`s
(`l + 2 ≤ ys.length`) containing `q` (which automatically satisfy `ys[0] < q` by
`not_covBy_head_of_fact`). -/
theorem succInsert_pos_of_reset [DecidableEq Ω] {B r q p : Ω}
    (hrq : r ⋖ q) (hqp : q ⋖ p) (hqB : q < B)
    (hreset : ∀ F : Finset Ω, r ∈ F → q ∈ F →
      ∃ f : Ω → Ω, PosCopy q F f ∧ (∀ x ∈ F, f x < B) ∧
        ∀ ys l, (∀ y ∈ ys, y ∈ F) → q ∈ ys → l + 2 ≤ ys.length →
          Fct ys l → Fct (ys.map (resetAt q f)) l) :
    PosCovers p B := by
  intro F
  let G : Finset Ω := insert r (insert q F)
  obtain ⟨f, cf, hbound, hkeep⟩ := hreset G (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hfr : f r = r := cf.2.1 r (Finset.mem_insert_self _ _) hrq.1
  have hqle : q ≤ f q := by
    by_contra hnot
    have h1 : r < f q := by
      rw [← hfr]
      exact cf.1 r (Finset.mem_insert_self _ _) q
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hrq.1
    exact hrq.2 h1 (not_le.mp hnot)
  obtain ⟨gmono, gfix, gbound⟩ :=
    resetAt_strictMono_fix_bound hqp hqB hqle cf.1 cf.2.1 hbound
  have hFsub : F ⊆ G := fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  refine ⟨resetAt q f, ⟨fun x hx y hy hxy => gmono x (hFsub hx) y (hFsub hy) hxy,
    fun x hx hxp => gfix x (hFsub hx) hxp, ?_⟩, fun x hx => gbound x (hFsub hx)⟩
  intro ys l hys hf
  have hysG : ∀ y ∈ ys, y ∈ G := fun y hy => hFsub (hys y hy)
  by_cases hqys : q ∈ ys
  · have hsh := fact_shape hf
    by_cases hlen : l + 2 ≤ ys.length
    · exact hkeep ys l hysG hqys hlen hf
    · have hlt := hsh.2.2
      have heq : ys.length = l + 1 := by omega
      have hpw' : (ys.map (resetAt q f)).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact hsh.1.imp_of_mem fun {a b} ha hb hab => gmono a (hysG a ha) b (hysG b hb) hab
      exact fact_of_length_eq_succ hpw' hsh.2.1 (by simp [heq])
  · have hmap : ys.map (resetAt q f) = ys.map f :=
      List.map_congr_left fun y hy => by
        simp only [resetAt]
        exact if_neg (fun (hyq : y = q) => hqys (hyq ▸ hy))
    rw [hmap]
    exact cf.2.2 ys l hysG hf

/-- **Signed Successor-Insertion Reduction on `I`:**
at a successor `r ⋖ q ⋖ p` with `q < B`, `Covers p B` holds if every finite `F ⊇ {r, q}`
admits a signed `Copy q F f` below `B` whose reset `resetAt q f` preserves and reflects
nontrivial `Fact`s (`l + 2 ≤ ys.length`) containing `q`. -/
theorem succInsert_signed_of_reset [DecidableEq Ω] {B r q p : Ω}
    (hrq : r ⋖ q) (hqp : q ⋖ p) (hqB : q < B)
    (hreset : ∀ F : Finset Ω, r ∈ F → q ∈ F →
      ∃ f : Ω → Ω, Copy q F f ∧ (∀ x ∈ F, f x < B) ∧
        ∀ ys l, (∀ y ∈ ys, y ∈ F) → q ∈ ys → l + 2 ≤ ys.length →
          (Fct ys l ↔ Fct (ys.map (resetAt q f)) l)) :
    Covers p B := by
  intro F
  let G : Finset Ω := insert r (insert q F)
  obtain ⟨f, cf, hbound, hkeep⟩ := hreset G (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hfr : f r = r := cf.2.1 r (Finset.mem_insert_self _ _) hrq.1
  have hqle : q ≤ f q := by
    by_contra hnot
    have h1 : r < f q := by
      rw [← hfr]
      exact cf.1 r (Finset.mem_insert_self _ _) q
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hrq.1
    exact hrq.2 h1 (not_le.mp hnot)
  obtain ⟨gmono, gfix, gbound⟩ :=
    resetAt_strictMono_fix_bound hqp hqB hqle cf.1 cf.2.1 hbound
  have hFsub : F ⊆ G := fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  refine ⟨resetAt q f, ⟨fun x hx y hy hxy => gmono x (hFsub hx) y (hFsub hy) hxy,
    fun x hx hxp => gfix x (hFsub hx) hxp, ?_⟩, fun x hx => gbound x (hFsub hx)⟩
  intro ys l hys
  have hysG : ∀ y ∈ ys, y ∈ G := fun y hy => hFsub (hys y hy)
  by_cases hqys : q ∈ ys
  · by_cases hlen : l + 2 ≤ ys.length
    · exact hkeep ys l hysG hqys hlen
    · constructor
      · intro hf
        have hsh := fact_shape hf
        have hlt := hsh.2.2
        have heq : ys.length = l + 1 := by omega
        have hpw' : (ys.map (resetAt q f)).Pairwise (· < ·) := by
          rw [List.pairwise_map]
          exact hsh.1.imp_of_mem fun {a b} ha hb hab => gmono a (hysG a ha) b (hysG b hb) hab
        exact fact_of_length_eq_succ hpw' hsh.2.1 (by simp [heq])
      · intro hf'
        have hsh' := fact_shape hf'
        have hlt := hsh'.2.2
        simp only [List.length_map] at hlt
        have heq : ys.length = l + 1 := by omega
        have hpw : ys.Pairwise (· < ·) := by
          have hpm := List.pairwise_map.mp hsh'.1
          refine hpm.imp_of_mem fun {a b} ha hb hab => ?_
          by_contra hle
          rcases (not_lt.mp hle).lt_or_eq with hba | rfl
          · exact lt_asymm hab (gmono b (hysG b hb) a (hysG a ha) hba)
          · exact lt_irrefl _ hab
        exact fact_of_length_eq_succ hpw hsh'.2.1 heq
  · have hmap : ys.map (resetAt q f) = ys.map f :=
      List.map_congr_left fun y hy => by
        simp only [resetAt]
        exact if_neg (fun (hyq : y = q) => hqys (hyq ▸ hy))
    rw [hmap]
    exact cf.2.2 ys l hysG

end SuccessorInsertionI

/-! ### 4. Exact Calibration `Fact [ω, b, c] 1 ↔ b = ω + 1 ∧ c = ω + 2` on `Ordinal.{0}` -/

section OmegaTripleExact

private abbrev O := Ordinal.{0}

/-- On `Ordinal.{0}`, `Fact [ω, ω + 1, ω + 2] 1` holds unconditionally in ZFC. -/
theorem fact_omega_succ_triple : Fct ([(ω : O), (ω : O) + 1, (ω : O) + 2]) 1 := by
  classical
  have h01 : (ω : O) < (ω : O) + 1 := lt_add_one _
  have h12 : (ω : O) + 1 < (ω : O) + 2 := by
    rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc]
    exact lt_add_one _
  have hpw : ([(ω : O), (ω : O) + 1, (ω : O) + 2]).Pairwise (· < ·) := by
    simp [h01, h12, h01.trans h12]
  have he : ([(ω : O), (ω : O) + 1, (ω : O) + 2]).getLast? = some ((ω : O) + 2) := rfl
  refine fact_of_basic he ⟨⟨hpw, by omega, by simp⟩, ?_, by intro h; omega⟩ ?_
  · intro F hFlt
    -- Bound all finite elements of `F` strictly below some natural number `m`
    have hfin : ∀ G : Finset O, ∃ m : ℕ, ∀ x ∈ G, x < (ω : O) → x < (m : O) := by
      intro G
      induction G using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert a s _ ih =>
        obtain ⟨m, hm⟩ := ih
        by_cases ha : a < (ω : O)
        · obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp ha
          refine ⟨max m (k + 1), fun x hx hxω => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Nat.cast_lt.mpr (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _))
          · exact (hm x hxs hxω).trans_le (Nat.cast_le.mpr (le_max_left _ _))
        · refine ⟨m, fun x hx hxω => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact (ha hxω).elim
          · exact hm x hxs hxω
    obtain ⟨m, hm⟩ := hfin F
    let h : O → O := fun x => if x < (ω : O) then x else if x = (ω : O) then (m : O) else (ω : O)
    have hcases : ∀ x ∈ F, x < (ω : O) ∨ x = (ω : O) ∨ x = (ω : O) + 1 := by
      intro x hx
      have hx2 : x < (ω : O) + 2 := hFlt x hx
      by_cases hxω : x < (ω : O)
      · exact Or.inl hxω
      · right
        have hωx : (ω : O) ≤ x := not_lt.mp hxω
        rcases hωx.eq_or_lt with rfl | hωlt
        · exact Or.inl rfl
        · right
          have h1le : (ω : O) + 1 ≤ x := Order.succ_le_of_lt hωlt
          have hxle : x ≤ (ω : O) + 1 := by
            have hcov : ((ω : O) + 1) ⋖ (ω : O) + 2 := by
              rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc]
              exact Order.covBy_add_one _
            by_contra hnot
            exact hcov.2 (not_le.mp hnot) hx2
          exact le_antisymm hxle h1le
    have hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y := by
      intro x hx y hy hxy
      rcases hcases x hx with hxω | rfl | rfl
      · rcases hcases y hy with hyω | rfl | rfl
        · simpa [h, hxω, hyω] using hxy
        · simp only [h, if_pos hxω, if_neg (lt_irrefl (ω : O)), ↓reduceIte]
          exact hm x hx hxω
        · simp only [h, if_pos hxω, if_neg (not_lt_of_ge h01.le), if_neg h01.ne']
          exact hxω
      · rcases hcases y hy with hyω | rfl | rfl
        · exact (not_lt_of_ge hyω.le hxy).elim
        · exact (lt_irrefl _ hxy).elim
        · simp only [h, if_neg (lt_irrefl (ω : O)), ↓reduceIte,
            if_neg (not_lt_of_ge h01.le), if_neg h01.ne']
          exact Ordinal.natCast_lt_omega0 m
      · rcases hcases y hy with hyω | rfl | rfl
        · exact (not_lt_of_ge (hyω.trans h01).le hxy).elim
        · exact (not_lt_of_ge h01.le hxy).elim
        · exact (lt_irrefl _ hxy).elim
    have hlt_top : ∀ x ∈ F, h x < (ω : O) + 2 := by
      intro x hx
      rcases hcases x hx with hxω | rfl | rfl
      · simp only [h, if_pos hxω]
        exact hxω.trans (h01.trans h12)
      · simp only [h, if_neg (lt_irrefl (ω : O)), ↓reduceIte]
        exact (Ordinal.natCast_lt_omega0 m).trans (h01.trans h12)
      · simp only [h, if_neg (not_lt_of_ge h01.le), if_neg h01.ne']
        exact h01.trans h12
    refine ⟨h, hmono, ?_, ?_, ?_⟩
    · intro x hx hlow
      have hxω : x < (ω : O) := hlow (ω : O) (by simp)
      simp [h, hxω]
    · intro i a b ha hb hbF
      have hdrop : ([(ω : O), (ω : O) + 1, (ω : O) + 2]).dropLast = [(ω : O), (ω : O) + 1] := rfl
      rw [hdrop] at ha hb
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hb
        subst ha; subst hb
        simp [h, not_lt_of_ge h01.le, h01.ne']
      · simp only [List.getElem?_cons_succ] at hb
        have hlen_b := (List.getElem?_eq_some_iff.mp hb).1
        simp only [List.length_nil] at hlen_b
        omega
    · intro ys k ⟨hyf, _⟩ hysF
      have hsh := fact_shape hyf
      have hkpos := hsh.2.1
      have hklt := hsh.2.2
      have htriv : ¬ (k + 2 ≤ ys.length) := by
        intro hlen
        have hhead : (ω : O) ≤ ys[0]'(by omega) := omega_le_head_of_fact_nontrivial hyf hlen
        have h0 : ys[0]'(by omega) < ys[1]'(by omega) :=
          List.pairwise_iff_getElem.mp hsh.1 0 1 (by omega) (by omega) (by omega)
        have h1 : ys[1]'(by omega) < ys[2]'(by omega) :=
          List.pairwise_iff_getElem.mp hsh.1 1 2 (by omega) (by omega) (by omega)
        have h2mem : ys[2]'(by omega) ∈ F := hysF _ (List.getElem_mem _)
        rcases hcases _ h2mem with h2ω | h2eq | h2eq
        · exact not_lt_of_ge hhead ((h0.trans h1).trans h2ω)
        · exact not_lt_of_ge hhead ((h0.trans h1).trans_eq h2eq)
        · have h1mem : ys[1]'(by omega) ∈ F := hysF _ (List.getElem_mem _)
          rcases hcases _ h1mem with h1ω | h1eq | h1eq
          · exact not_lt_of_ge hhead (h0.trans h1ω)
          · exact not_lt_of_ge hhead (h0.trans_eq h1eq)
          · exact lt_irrefl _ (h1.trans_eq (h2eq.trans h1eq.symm))
      have heq : ys.length = k + 1 := by omega
      have hpw' : (ys.map h).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact hsh.1.imp_of_mem fun {a b} ha hb hab => hmono a (hysF a ha) b (hysF b hb) hab
      refine ⟨fact_of_length_eq_succ hpw' hsh.2.1 (by simp [heq]), fun d hd => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
      exact hlt_top x (hysF x hx)
  · rintro ⟨-, h2⟩
    omega

/-- **Exact Calibration of `[ω, b, c]` in `SubtleOmega.Fact` on `Ordinal.{0}`:**
`Fact [ω, b, c] 1 ↔ b = ω + 1 ∧ c = ω + 2`. -/
theorem fact_omega_triple_iff (b c : O) :
    Fct ([(ω : O), b, c]) 1 ↔ b = (ω : O) + 1 ∧ c = (ω : O) + 2 := by
  constructor
  · intro hf
    have hsh := fact_shape hf
    have hωb : (ω : O) < b := List.pairwise_iff_getElem.mp hsh.1 0 1 (by simp) (by simp) (by omega)
    have hbc : b < c := List.pairwise_iff_getElem.mp hsh.1 1 2 (by simp) (by simp) (by omega)
    have h1le : (ω : O) + 1 ≤ b := Order.succ_le_of_lt hωb
    have h2le : (ω : O) + 2 ≤ c := by
      have h1lt : (ω : O) + 1 < c := h1le.trans_lt hbc
      rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc]
      exact Order.succ_le_of_lt h1lt
    have hc_le : c ≤ (ω : O) + 2 := by
      by_contra hnot
      have h2lt : (ω : O) + 2 < c := not_le.mp hnot
      have h01 : (ω : O) < (ω : O) + 1 := lt_add_one _
      have h12 : (ω : O) + 1 < (ω : O) + 2 := by
        rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc]; exact lt_add_one _
      have he : ([(ω : O), b, c]).getLast? = some c := rfl
      have hrefl := (fact_unfold he hf).1.2.1
      let F : Finset O := {(ω : O), (ω : O) + 1, (ω : O) + 2, b}
      have hFlt : ∀ x ∈ F, x < c := by
        intro x hx
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hωb.trans hbc
        · exact h12.trans h2lt
        · exact h2lt
        · exact hbc
      obtain ⟨h, hmono, -, hpin, hkeep⟩ := hrefl F hFlt
      have hhb : h b = (ω : O) :=
        hpin 0 (ω : O) b rfl rfl (by simp [F])
      have hωlt : h (ω : O) < (ω : O) := by
        have hlt := hmono (ω : O) (by simp [F]) b (by simp [F]) hωb
        rwa [hhb] at hlt
      have hsub : ∀ y ∈ ([(ω : O), (ω : O) + 1, (ω : O) + 2] : List O), y ∈ F := by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp [F]
      have hbelow : BelowR Fct c [(ω : O), (ω : O) + 1, (ω : O) + 2] 1 :=
        ⟨fact_omega_succ_triple, fun d hd => by
          have : d = (ω : O) + 2 := Option.some.inj hd.symm
          exact this ▸ h2lt⟩
      have hf' : Fct [h (ω : O), h ((ω : O) + 1), h ((ω : O) + 2)] 1 :=
        (hkeep [(ω : O), (ω : O) + 1, (ω : O) + 2] 1 hbelow hsub).1
      have hge := omega_le_head_of_fact_nontrivial hf' (by simp)
      exact not_lt_of_ge hge hωlt
    have hc_eq : c = (ω : O) + 2 := le_antisymm hc_le h2le
    have hb_le : b ≤ (ω : O) + 1 := by
      have hcov : ((ω : O) + 1) ⋖ (ω : O) + 2 := by
        rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc]
        exact Order.covBy_add_one _
      by_contra hnot
      exact hcov.2 (not_le.mp hnot) (hc_eq ▸ hbc)
    exact ⟨le_antisymm hb_le h1le, hc_eq⟩
  · rintro ⟨rfl, rfl⟩
    exact fact_omega_succ_triple

/-- Positive two-sided pinning at `ω + 1` below any `B > ω + 2`. -/
theorem twoSidedPin_omega_add_one {B : O} :
    LowerPinPosI B ((ω : O) + 1) ∧ UpperPinPosI B ((ω : O) + 1) := by
  refine ⟨lowerPinPosI_of_covBy B (Order.covBy_add_one (ω : O)), ?_⟩
  exact upperPinPosI_of_tripleMidMax (lt_add_one (ω : O)) fact_omega_succ_triple
    fun b' c' _ hf' => ((fact_omega_triple_iff b' c').mp hf').1.le

/-- Positive two-sided pinning at `ω + 2` below any `B > ω + 2`. -/
theorem twoSidedPin_omega_add_two {B : O} :
    LowerPinPosI B ((ω : O) + 2) ∧ UpperPinPosI B ((ω : O) + 2) := by
  have hcov : ((ω : O) + 1) ⋖ (ω : O) + 2 := by
    rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc]
    exact Order.covBy_add_one _
  refine ⟨lowerPinPosI_of_covBy B hcov, ?_⟩
  refine upperPinPosI_of_factTopMax (xs := [(ω : O), (ω : O) + 1]) (l := 1) ?_
    fact_omega_succ_triple fun c' _ hf' => ((fact_omega_triple_iff ((ω : O) + 1) c').mp hf').2.le
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact (lt_add_one (ω : O)).trans hcov.1
  · exact hcov.1

end OmegaTripleExact

/-! ### 5. Stage-1 Toy-Model Separation on `Ordinal.{0}` (`S_R^+ = S_R = ω + ω < ω + ω + ω = C_R^+ = C_R`) -/

section ToyModelSeparation

private lemma ord_add_lt_add_left {a b c : O} (h : b < c) : a + b < a + c :=
  (add_lt_add_iff_left a).mpr h

private lemma ord_add_le_add_left {a b c : O} (h : b ≤ c) : a + b ≤ a + c :=
  (add_le_add_iff_left a).mpr h

private lemma ord_lt_add_of_pos_right (a : O) {b : O} (hb : 0 < b) : a < a + b := by
  simpa using ord_add_lt_add_left (a := a) hb

private lemma ord_natCast_pos {n : ℕ} (hn : 0 < n) : (0 : O) < (n : O) := by
  simpa using (Nat.cast_lt (α := O)).mpr hn

/-- Signed copy relative to an arbitrary predicate `R : Data Ω`. -/
def CopyR {Ω : Type u} [LinearOrder Ω] (R : Data Ω) (a : Ω) (F : Finset Ω) (h : Ω → Ω) : Prop :=
  (∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q) ∧
  (∀ p ∈ F, p < a → h p = p) ∧
  ∀ ys m, (∀ y ∈ ys, y ∈ F) → (R ys m ↔ R (ys.map h) m)

/-- Positive copy relative to an arbitrary predicate `R : Data Ω`. -/
def PosCopyR {Ω : Type u} [LinearOrder Ω] (R : Data Ω) (a : Ω) (F : Finset Ω) (h : Ω → Ω) : Prop :=
  (∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q) ∧
  (∀ p ∈ F, p < a → h p = p) ∧
  ∀ ys m, (∀ y ∈ ys, y ∈ F) → R ys m → R (ys.map h) m

def CoversR {Ω : Type u} [LinearOrder Ω] (R : Data Ω) (a b : Ω) : Prop :=
  ∀ F : Finset Ω, ∃ h, CopyR R a F h ∧ ∀ p ∈ F, h p < b

def PosCoversR {Ω : Type u} [LinearOrder Ω] (R : Data Ω) (a b : Ω) : Prop :=
  ∀ F : Finset Ω, ∃ h, PosCopyR R a F h ∧ ∀ p ∈ F, h p < b

def CoreR {Ω : Type u} [LinearOrder Ω] (R : Data Ω) (a : Ω) : Prop := CoversR R a a
def PosCoreR {Ω : Type u} [LinearOrder Ω] (R : Data Ω) (a : Ω) : Prop := PosCoversR R a a

theorem posCoversR_of_coversR {Ω : Type u} [LinearOrder Ω] {R : Data Ω} {a b : Ω}
    (h : CoversR R a b) : PosCoversR R a b := fun F =>
  let ⟨g, cg, hb⟩ := h F
  ⟨g, ⟨cg.1, cg.2.1, fun ys m hys hr => (cg.2.2 ys m hys).mp hr⟩, hb⟩

/-- Explicit `Shape`-valid toy predicate on `Ordinal.{0}`:
`[0, ω, ω + ω]` and `[0, n + 1, ω + (n + 1)]` at `l = 1`. -/
def toyR : Data O := fun ys l =>
  l = 1 ∧ (ys = [0, (ω : O), (ω : O) + (ω : O)] ∨
    ∃ n : ℕ, ys = [0, ((n + 1 : ℕ) : O), (ω : O) + ((n + 1 : ℕ) : O)])

theorem toyR_shape {ys : List O} {l : ℕ} (h : toyR ys l) : Shape ys l := by
  rcases h with ⟨rfl, rfl | ⟨n, rfl⟩⟩
  · refine ⟨?_, by omega, by simp⟩
    have h1 : (0 : O) < (ω : O) := Ordinal.omega0_pos
    have h2 : (ω : O) < (ω : O) + (ω : O) := ord_lt_add_of_pos_right _ Ordinal.omega0_pos
    simp [h1, h2, h1.trans h2]
  · refine ⟨?_, by omega, by simp⟩
    have h1 : (0 : O) < ((n + 1 : ℕ) : O) := ord_natCast_pos (Nat.succ_pos n)
    have h2 : ((n + 1 : ℕ) : O) < (ω : O) + ((n + 1 : ℕ) : O) :=
      (Ordinal.natCast_lt_omega0 (n + 1)).trans_le le_self_add
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨h1, h1.trans h2⟩, h2, fun _ h => h.elim⟩

private lemma lt_omega_add_omega_cases {x : O} (hx : x < (ω : O) + (ω : O)) :
    x < (ω : O) ∨ ∃ n : ℕ, x = (ω : O) + (n : O) := by
  by_cases hxω : x < (ω : O)
  · exact Or.inl hxω
  · right
    have hle : (ω : O) ≤ x := not_lt.mp hxω
    have hsub : x - (ω : O) < (ω : O) := by
      have := Ordinal.add_sub_cancel_of_le hle
      by_contra hnot
      have hge : (ω : O) ≤ x - (ω : O) := not_lt.mp hnot
      have : (ω : O) + (ω : O) ≤ x := by
        calc (ω : O) + (ω : O) ≤ (ω : O) + (x - (ω : O)) := ord_add_le_add_left hge
          _ = x := this
      exact not_lt_of_ge this hx
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hsub
    exact ⟨n, by rw [← hn, Ordinal.add_sub_cancel_of_le hle]⟩

/-- Stage 1 of `toyR` is at most `ω + ω`: `CoversR toyR 0 (ω + ω)`. -/
theorem coversR_toyR_zero : CoversR toyR 0 ((ω : O) + (ω : O)) := by
  classical
  intro F
  -- Find `k ≥ 1` strictly above every finite `n` such that `n ∈ F` or `ω + n ∈ F`
  have hk_ex : ∃ k : ℕ, 1 ≤ k ∧
      (∀ n : ℕ, (n : O) ∈ F → n < k) ∧
      (∀ n : ℕ, (ω : O) + (n : O) ∈ F → n < k) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, le_rfl, by simp, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨k, hk1, h1, h2⟩ := ih
      by_cases ha1 : a < (ω : O)
      · obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp ha1
        refine ⟨max k (m + 1), hk1.trans (le_max_left _ _), fun n hn => ?_, fun n hn => ?_⟩
        · rcases Finset.mem_insert.mp hn with hnm | hns
          · have : n = m := Nat.cast_injective hnm
            subst this; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
          · exact (h1 n hns).trans_le (le_max_left _ _)
        · rcases Finset.mem_insert.mp hn with hnm | hns
          · exact (not_lt_of_ge (le_self_add (a := (ω : O)) (b := (n : O)))
              (hnm ▸ Ordinal.natCast_lt_omega0 m)).elim
          · exact (h2 n hns).trans_le (le_max_left _ _)
      · by_cases ha2 : a < (ω : O) + (ω : O)
        · rcases lt_omega_add_omega_cases ha2 with haω | ⟨m, rfl⟩
          · exact (ha1 haω).elim
          · refine ⟨max k (m + 1), hk1.trans (le_max_left _ _), fun n hn => ?_, fun n hn => ?_⟩
            · rcases Finset.mem_insert.mp hn with hnm | hns
              · exact (not_lt_of_ge (le_self_add (a := (ω : O)) (b := (m : O)))
                  (hnm.symm ▸ Ordinal.natCast_lt_omega0 n)).elim
              · exact (h1 n hns).trans_le (le_max_left _ _)
            · rcases Finset.mem_insert.mp hn with hnm | hns
              · have : (n : O) = (m : O) := add_left_cancel hnm
                have : n = m := Nat.cast_injective this
                subst this; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
              · exact (h2 n hns).trans_le (le_max_left _ _)
        · refine ⟨k, hk1, fun n hn => ?_, fun n hn => ?_⟩
          · rcases Finset.mem_insert.mp hn with rfl | hns
            · exact (ha1 (Ordinal.natCast_lt_omega0 n)).elim
            · exact h1 n hns
          · rcases Finset.mem_insert.mp hn with rfl | hns
            · exact (ha2 (ord_add_lt_add_left (Ordinal.natCast_lt_omega0 n))).elim
            · exact h2 n hns
  obtain ⟨k, hk1, hk_fin, hk_mid⟩ := hk_ex
  let hiList : List O := (F.filter (fun x => (ω : O) + (ω : O) < x)).sort (· ≤ ·)
  let h : O → O := fun x =>
    if x < (ω : O) then x
    else if x = (ω : O) then (k : O)
    else if x < (ω : O) + (ω : O) then x
    else if x = (ω : O) + (ω : O) then (ω : O) + (k : O)
    else (ω : O) + ((k + 1 + hiList.idxOf x : ℕ) : O)
  have hlt_b : ∀ x ∈ F, h x < (ω : O) + (ω : O) := by
    intro x hx
    simp only [h]
    split_ifs with h1 h2 h3 h4
    · exact h1.trans (ord_lt_add_of_pos_right _ Ordinal.omega0_pos)
    · exact (Ordinal.natCast_lt_omega0 k).trans (ord_lt_add_of_pos_right _ Ordinal.omega0_pos)
    · exact h3
    · exact ord_add_lt_add_left (Ordinal.natCast_lt_omega0 k)
    · exact ord_add_lt_add_left (Ordinal.natCast_lt_omega0 _)
  have hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y := by
    intro x hx y hy hxy
    have hidx_mono : ∀ a ∈ F, ∀ b ∈ F, (ω : O) + (ω : O) < a → a < b →
        hiList.idxOf a < hiList.idxOf b := by
      intro a ha b hb ha_hi hab
      have hamem : a ∈ hiList := (Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨ha, ha_hi⟩)
      have hbmem : b ∈ hiList := (Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨hb, ha_hi.trans hab⟩)
      have hpw : hiList.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
      by_contra hnot
      have hle := not_lt.mp hnot
      have hia : hiList.idxOf a < hiList.length := List.idxOf_lt_length_of_mem hamem
      have hib : hiList.idxOf b < hiList.length := List.idxOf_lt_length_of_mem hbmem
      rcases hle.eq_or_lt with heq | hlt
      · have : b = a := by
          rw [← List.getElem_idxOf hib, ← List.getElem_idxOf hia]; congr 1
        exact hab.ne' this
      · have := List.pairwise_iff_getElem.mp hpw _ _ hib hia hlt
        rw [List.getElem_idxOf hib, List.getElem_idxOf hia] at this
        exact lt_asymm hab this
    have hfin_lt_k : ∀ z ∈ F, z < (ω : O) → z < (k : O) := by
      intro z hz hzω
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hzω
      exact Nat.cast_lt.mpr (hk_fin m hz)
    have hmid_lt_k : ∀ z ∈ F, ¬ (z < (ω : O)) → z < (ω : O) + (ω : O) → z < (ω : O) + (k : O) := by
      intro z hz hzω hz2
      rcases lt_omega_add_omega_cases hz2 with h | ⟨m, rfl⟩
      · exact (hzω h).elim
      · exact ord_add_lt_add_left (Nat.cast_lt.mpr (hk_mid m hz))
    have hreg : ∀ z : O,
        (z < (ω : O) ∧ h z = z) ∨
        (z = (ω : O) ∧ h z = (k : O)) ∨
        ((ω : O) < z ∧ z < (ω : O) + (ω : O) ∧ h z = z) ∨
        (z = (ω : O) + (ω : O) ∧ h z = (ω : O) + (k : O)) ∨
        ((ω : O) + (ω : O) < z ∧ h z = (ω : O) + ((k + 1 + hiList.idxOf z : ℕ) : O)) := by
      intro z
      by_cases h1 : z < (ω : O)
      · exact Or.inl ⟨h1, by simp [h, h1]⟩
      · by_cases h2 : z = (ω : O)
        · exact Or.inr (Or.inl ⟨h2, by simp [h, h2]⟩)
        · have hωz : (ω : O) < z := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
          by_cases h3 : z < (ω : O) + (ω : O)
          · exact Or.inr (Or.inr (Or.inl ⟨hωz, h3, by simp [h, h1, h2, h3]⟩))
          · by_cases h4 : z = (ω : O) + (ω : O)
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, by simp [h, h4]⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr
                ⟨lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4), by simp [h, h1, h2, h3, h4]⟩)))
    have hω_lt_2ω : (ω : O) < (ω : O) + (ω : O) := ord_lt_add_of_pos_right _ Ordinal.omega0_pos
    rcases hreg x with ⟨hx1, hxe⟩ | ⟨rfl, hxe⟩ | ⟨hx1, hx2, hxe⟩ | ⟨rfl, hxe⟩ | ⟨hx1, hxe⟩
    · rcases hreg y with ⟨hy1, hye⟩ | ⟨rfl, hye⟩ | ⟨hy1, hy2, hye⟩ | ⟨rfl, hye⟩ | ⟨hy1, hye⟩
      · rw [hxe, hye]; exact hxy
      · rw [hxe, hye]; exact hfin_lt_k x hx hx1
      · rw [hxe, hye]; exact hx1.trans hy1
      · rw [hxe, hye]; exact hx1.trans_le le_self_add
      · rw [hxe, hye]; exact hx1.trans_le le_self_add
    · rcases hreg y with ⟨hy1, _⟩ | ⟨heq, _⟩ | ⟨hy1, hy2, hye⟩ | ⟨rfl, hye⟩ | ⟨hy1, hye⟩
      · exact (not_lt_of_ge hy1.le hxy).elim
      · exact (lt_irrefl _ (heq ▸ hxy)).elim
      · rw [hxe, hye]; exact (Ordinal.natCast_lt_omega0 k).trans hy1
      · rw [hxe, hye]; exact (Ordinal.natCast_lt_omega0 k).trans_le le_self_add
      · rw [hxe, hye]; exact (Ordinal.natCast_lt_omega0 k).trans_le le_self_add
    · rcases hreg y with ⟨hy1, _⟩ | ⟨rfl, _⟩ | ⟨hy1, hy2, hye⟩ | ⟨rfl, hye⟩ | ⟨hy1, hye⟩
      · exact (not_lt_of_ge (hy1.trans hx1).le hxy).elim
      · exact (not_lt_of_ge hx1.le hxy).elim
      · rw [hxe, hye]; exact hxy
      · rw [hxe, hye]; exact hmid_lt_k x hx (not_lt_of_ge hx1.le) hx2
      · rw [hxe, hye]
        exact (hmid_lt_k x hx (not_lt_of_ge hx1.le) hx2).trans
          (ord_add_lt_add_left (Nat.cast_lt.mpr (by omega)))
    · rcases hreg y with ⟨hy1, _⟩ | ⟨rfl, _⟩ | ⟨_, hy2, _⟩ | ⟨heq, _⟩ | ⟨hy1, hye⟩
      · exact (not_lt_of_ge (hy1.trans hω_lt_2ω).le hxy).elim
      · exact (not_lt_of_ge hω_lt_2ω.le hxy).elim
      · exact (not_lt_of_ge hy2.le hxy).elim
      · exact (lt_irrefl _ (heq ▸ hxy)).elim
      · rw [hxe, hye]; exact ord_add_lt_add_left (Nat.cast_lt.mpr (by omega))
    · rcases hreg y with ⟨hy1, _⟩ | ⟨rfl, _⟩ | ⟨_, hy2, _⟩ | ⟨rfl, _⟩ | ⟨hy1, hye⟩
      · exact (not_lt_of_ge ((hy1.trans hω_lt_2ω).trans hx1).le hxy).elim
      · exact (not_lt_of_ge (hω_lt_2ω.trans hx1).le hxy).elim
      · exact (not_lt_of_ge (hy2.trans hx1).le hxy).elim
      · exact (not_lt_of_ge hx1.le hxy).elim
      · rw [hxe, hye]
        have hidx := hidx_mono x hx y hy hx1 hxy
        exact ord_add_lt_add_left (Nat.cast_lt.mpr (by omega))
  refine ⟨h, ⟨hmono, fun p _ hp0 => (not_lt_zero hp0).elim, ?_⟩, hlt_b⟩
  intro ys m hys
  constructor
  · rintro ⟨rfl, rfl | ⟨n, rfl⟩⟩
    · refine ⟨rfl, Or.inr ⟨k - 1, ?_⟩⟩
      have h0 : h 0 = 0 := by simp [h, Ordinal.omega0_pos]
      have hω : h (ω : O) = (k : O) := by simp [h]
      have h2ω : h ((ω : O) + (ω : O)) = (ω : O) + (k : O) := by
        have hnot1 : ¬ ((ω : O) + (ω : O) < (ω : O)) := not_lt_of_ge le_self_add
        have hne : (ω : O) + (ω : O) ≠ (ω : O) := (ord_lt_add_of_pos_right _ Ordinal.omega0_pos).ne'
        simp [h, hnot1, hne]
      have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
      simp [h0, hω, h2ω, hk_eq]
    · refine ⟨rfl, Or.inr ⟨n, ?_⟩⟩
      have h0 : h 0 = 0 := by simp [h, Ordinal.omega0_pos]
      have hn : h ((n + 1 : ℕ) : O) = ((n + 1 : ℕ) : O) := by
        dsimp [h]; rw [if_pos (Ordinal.natCast_lt_omega0 (n + 1))]
      have hωn : h ((ω : O) + ((n + 1 : ℕ) : O)) = (ω : O) + ((n + 1 : ℕ) : O) := by
        have hnot1 : ¬ ((ω : O) + ((n + 1 : ℕ) : O) < (ω : O)) := not_lt_of_ge le_self_add
        have hne : (ω : O) + ((n + 1 : ℕ) : O) ≠ (ω : O) :=
          (ord_lt_add_of_pos_right _ (ord_natCast_pos (Nat.succ_pos n))).ne'
        have hlt2 : (ω : O) + ((n + 1 : ℕ) : O) < (ω : O) + (ω : O) :=
          ord_add_lt_add_left (Ordinal.natCast_lt_omega0 (n + 1))
        dsimp [h]; rw [if_neg hnot1, if_neg hne, if_pos hlt2]
      simp only [List.map_cons, List.map_nil, h0, hn, hωn]
  · rintro ⟨rfl, hm_eq | ⟨n, hm_eq⟩⟩
    · -- Impossible since `h(F) ⊆ Iio (ω + ω)`
      have hmem : (ω : O) + (ω : O) ∈ ys.map h := by rw [hm_eq]; simp
      obtain ⟨z, hz, hzeq⟩ := List.mem_map.mp hmem
      exact (lt_irrefl _ (hzeq ▸ hlt_b z (hys z hz))).elim
    · -- `ys.map h = [0, n + 1, ω + (n + 1)]`, so `ys = [a, b, c]`
      have hlen3 : ys.length = 3 := by
        have := congrArg List.length hm_eq
        simpa using this
      match ys, hlen3 with
      | [a, b, c], _ =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm_eq
        obtain ⟨ha0, hbn, hcωn⟩ := hm_eq
        have haF : a ∈ F := hys a (by simp)
        have hbF : b ∈ F := hys b (by simp)
        have hcF : c ∈ F := hys c (by simp)
        have ha_eq : a = 0 := by
          simp only [h] at ha0
          split_ifs at ha0 with h1 h2 h3 h4
          · exact ha0
          · exact ((ord_natCast_pos hk1).ne' ha0).elim
          · exact (not_lt_of_ge (not_lt.mp h1) (ha0 ▸ Ordinal.omega0_pos)).elim
          · exact ((Ordinal.omega0_pos.trans_le le_self_add).ne' ha0).elim
          · exact ((Ordinal.omega0_pos.trans_le le_self_add).ne' ha0).elim
        -- Analyze `b` from `h b = n + 1`
        have hb_cases : (b = ((n + 1 : ℕ) : O) ∧ n + 1 < k) ∨ (b = (ω : O) ∧ n + 1 = k) := by
          simp only [h] at hbn
          split_ifs at hbn with h1 h2 h3 h4
          · left
            refine ⟨hbn, hk_fin (n + 1) (hbn ▸ hbF)⟩
          · right
            exact ⟨h2, Nat.cast_injective hbn.symm⟩
          · exact (not_lt_of_ge (not_lt.mp h1) (hbn ▸ Ordinal.natCast_lt_omega0 (n + 1))).elim
          · exact (not_lt_of_ge (le_self_add (a := (ω : O)) (b := (k : O)))
              (hbn ▸ Ordinal.natCast_lt_omega0 (n + 1))).elim
          · exact (not_lt_of_ge (le_self_add (a := (ω : O)) (b := ((k + 1 + hiList.idxOf b : ℕ) : O)))
              (hbn ▸ Ordinal.natCast_lt_omega0 (n + 1))).elim
        -- Analyze `c` from `h c = ω + (n + 1)`
        have hc_cases : (c = (ω : O) + ((n + 1 : ℕ) : O) ∧ n + 1 < k) ∨
            (c = (ω : O) + (ω : O) ∧ n + 1 = k) ∨
            (k + 1 ≤ n + 1) := by
          simp only [h] at hcωn
          split_ifs at hcωn with h1 h2 h3 h4
          · exact (not_lt_of_ge (le_self_add (a := (ω : O)) (b := ((n + 1 : ℕ) : O))) (hcωn ▸ h1)).elim
          · exact (not_lt_of_ge (le_self_add (a := (ω : O)) (b := ((n + 1 : ℕ) : O)))
              (hcωn ▸ Ordinal.natCast_lt_omega0 k)).elim
          · left
            exact ⟨hcωn, hk_mid (n + 1) (hcωn ▸ hcF)⟩
          · right; left
            exact ⟨h4, Nat.cast_injective (add_left_cancel hcωn.symm)⟩
          · right; right
            have : k + 1 + hiList.idxOf c = n + 1 := Nat.cast_injective (add_left_cancel hcωn)
            omega
        rcases hb_cases with ⟨rfl, hnk⟩ | ⟨rfl, hnk⟩
        · rcases hc_cases with ⟨rfl, -⟩ | ⟨-, heq⟩ | hge
          · exact ⟨rfl, Or.inr ⟨n, by simp [ha_eq]⟩⟩
          · omega
          · omega
        · rcases hc_cases with ⟨-, hlt⟩ | ⟨rfl, -⟩ | hge
          · omega
          · exact ⟨rfl, Or.inl (by simp [ha_eq])⟩
          · omega

/-- No `b < ω + ω` satisfies `PosCoversR toyR 0 b`. -/
theorem not_posCoversR_toyR_zero_of_lt {b : O} (hb : b < (ω : O) + (ω : O)) :
    ¬ PosCoversR toyR 0 b := by
  intro hcov
  -- Pick `n : ℕ` with `b ≤ ω + n`
  have hex : ∃ n : ℕ, b ≤ (ω : O) + (n : O) := by
    rcases lt_omega_add_omega_cases hb with hbω | ⟨n, rfl⟩
    · exact ⟨0, hbω.le.trans le_self_add⟩
    · exact ⟨n, le_rfl⟩
  obtain ⟨n, hbn⟩ := hex
  let F : Finset O :=
    insert ((ω : O) + ((n + 1 : ℕ) : O)) ((Finset.range (n + 2)).image (Nat.cast : ℕ → O))
  obtain ⟨h, ch, hlt⟩ := hcov F
  have h0_mem : (0 : O) ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), Nat.cast_zero⟩)
  have hn1_mem : ((n + 1 : ℕ) : O) ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  have hωn_mem : (ω : O) + ((n + 1 : ℕ) : O) ∈ F := Finset.mem_insert_self _ _
  have hle_nat : ∀ j ≤ n + 1, (j : O) ≤ h (j : O) := by
    intro j hj
    induction j with
    | zero => exact zero_le
    | succ j ih =>
      have hj1 := ih (Nat.le_of_succ_le hj)
      have hjm : (j : O) ∈ F :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      have hj1m : ((j + 1 : ℕ) : O) ∈ F :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      have hltj : (j : O) < h ((j + 1 : ℕ) : O) :=
        hj1.trans_lt (ch.1 _ hjm _ hj1m (Nat.cast_lt.mpr (Nat.lt_succ_self j)))
      simpa [Nat.cast_add, Nat.cast_one] using Order.succ_le_of_lt hltj
  have hn1_le : ((n + 1 : ℕ) : O) ≤ h ((n + 1 : ℕ) : O) := hle_nat (n + 1) le_rfl
  have hsub : ∀ y ∈ ([0, ((n + 1 : ℕ) : O), (ω : O) + ((n + 1 : ℕ) : O)] : List O), y ∈ F := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact h0_mem
    · exact hn1_mem
    · exact hωn_mem
  have hr : toyR [h 0, h ((n + 1 : ℕ) : O), h ((ω : O) + ((n + 1 : ℕ) : O))] 1 :=
    ch.2.2 [0, ((n + 1 : ℕ) : O), (ω : O) + ((n + 1 : ℕ) : O)] 1 hsub ⟨rfl, Or.inr ⟨n, rfl⟩⟩
  have htop_lt : h ((ω : O) + ((n + 1 : ℕ) : O)) < (ω : O) + (n : O) :=
    (hlt _ hωn_mem).trans_le hbn
  rcases hr with ⟨-, heq | ⟨m, heq⟩⟩
  · simp only [List.cons.injEq, and_true] at heq
    have : (ω : O) + (ω : O) < (ω : O) + (n : O) := heq.2.2 ▸ htop_lt
    exact not_lt_of_ge (ord_add_le_add_left (Ordinal.natCast_lt_omega0 n).le) this
  · simp only [List.cons.injEq, and_true] at heq
    have hm_ge : n + 1 ≤ m + 1 := Nat.cast_le.mp (heq.2.1 ▸ hn1_le)
    have hlt_m : (ω : O) + ((m + 1 : ℕ) : O) < (ω : O) + (n : O) := heq.2.2 ▸ htop_lt
    have : m + 1 < n := Nat.cast_lt.mp ((add_lt_add_iff_left (ω : O)).mp hlt_m)
    omega

/-- Fixing `ω` breaks coverage below `ω + ω` even for positive copies:
`¬ PosCoversR toyR (ω + 1) (ω + ω)`. -/
theorem not_posCoversR_toyR_omega_succ : ¬ PosCoversR toyR ((ω : O) + 1) ((ω : O) + (ω : O)) := by
  intro hcov
  let F : Finset O := {0, (ω : O), (ω : O) + (ω : O)}
  obtain ⟨h, ch, hlt⟩ := hcov F
  have h0 : h 0 = 0 := ch.2.1 0 (by simp [F]) (Ordinal.omega0_pos.trans (lt_add_one _))
  have hω : h (ω : O) = (ω : O) := ch.2.1 (ω : O) (by simp [F]) (lt_add_one _)
  have hsub : ∀ y ∈ ([0, (ω : O), (ω : O) + (ω : O)] : List O), y ∈ F := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> simp [F]
  have hr : toyR [0, (ω : O), h ((ω : O) + (ω : O))] 1 := by
    have := ch.2.2 [0, (ω : O), (ω : O) + (ω : O)] 1 hsub ⟨rfl, Or.inl rfl⟩
    simpa [h0, hω] using this
  rcases hr with ⟨-, heq | ⟨n, heq⟩⟩
  · simp only [List.cons.injEq, and_true] at heq
    exact (lt_irrefl _ (heq.2.2 ▸ hlt ((ω : O) + (ω : O)) (by simp [F]))).elim
  · simp only [List.cons.injEq, and_true] at heq
    exact (Ordinal.natCast_lt_omega0 (n + 1)).ne' heq.2.1

/-- `ω + ω + ω` is a signed (hence positive) core point of `toyR`. -/
theorem coreR_toyR_omega_mul_three : CoreR toyR ((ω : O) + (ω : O) + (ω : O)) := by
  classical
  intro F
  let B : O := (ω : O) + (ω : O) + (ω : O)
  let lowFin := F.filter (fun x => x < B)
  -- Pick `m : ℕ` strictly above every `n` with `ω + ω + n ∈ F`
  have hm_ex : ∃ m : ℕ, ∀ x ∈ F, x < B → x < (ω : O) + (ω : O) + (m : O) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨m, hm⟩ := ih
      by_cases ha : a < B
      · by_cases ha2 : a < (ω : O) + (ω : O)
        · refine ⟨max m 1, fun x hx hxB => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact ha2.trans_le le_self_add
          · exact (hm x hxs hxB).trans_le (ord_add_le_add_left (Nat.cast_le.mpr (le_max_left _ _)))
        · have hle : (ω : O) + (ω : O) ≤ a := not_lt.mp ha2
          have hsub : a - ((ω : O) + (ω : O)) < (ω : O) := by
            by_contra hnot
            have hge := not_lt.mp hnot
            have : B ≤ a := by
              calc B = (ω : O) + (ω : O) + (ω : O) := rfl
                _ ≤ (ω : O) + (ω : O) + (a - ((ω : O) + (ω : O))) := ord_add_le_add_left hge
                _ = a := Ordinal.add_sub_cancel_of_le hle
            exact not_lt_of_ge this ha
          obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hsub
          have haeq : a = (ω : O) + (ω : O) + (k : O) := by
            rw [← hk, Ordinal.add_sub_cancel_of_le hle]
          refine ⟨max m (k + 1), fun x hx hxB => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · rw [haeq]
            exact ord_add_lt_add_left (Nat.cast_lt.mpr (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)))
          · exact (hm x hxs hxB).trans_le (ord_add_le_add_left (Nat.cast_le.mpr (le_max_left _ _)))
      · refine ⟨m, fun x hx hxB => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact (ha hxB).elim
        · exact hm x hxs hxB
  obtain ⟨m, hm⟩ := hm_ex
  let hiList : List O := (F.filter (fun x => B ≤ x)).sort (· ≤ ·)
  let h : O → O := fun x =>
    if x < B then x else (ω : O) + (ω : O) + ((m + 1 + hiList.idxOf x : ℕ) : O)
  have hlt_B : ∀ x ∈ F, h x < B := by
    intro x hx
    simp only [h]
    split_ifs with hxB
    · exact hxB
    · exact ord_add_lt_add_left (Ordinal.natCast_lt_omega0 _)
  have hmono : ∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y := by
    intro x hx y hy hxy
    simp only [h]
    split_ifs with hxB hyB hyB
    · exact hxy
    · exact (hm x hx hxB).trans (ord_add_lt_add_left (Nat.cast_lt.mpr (by omega)))
    · exact (not_lt_of_ge (not_lt.mp hxB) (hxy.trans hyB)).elim
    · have hxmem : x ∈ hiList := (Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨hx, not_lt.mp hxB⟩)
      have hymem : y ∈ hiList := (Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨hy, not_lt.mp hyB⟩)
      have hpw : hiList.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
      have hidx : hiList.idxOf x < hiList.idxOf y := by
        by_contra hnot
        have hix := List.idxOf_lt_length_of_mem hxmem
        have hiy := List.idxOf_lt_length_of_mem hymem
        rcases (not_lt.mp hnot).eq_or_lt with heq | hlt
        · have : y = x := by rw [← List.getElem_idxOf hiy, ← List.getElem_idxOf hix]; congr 1
          exact hxy.ne' this
        · have := List.pairwise_iff_getElem.mp hpw _ _ hiy hix hlt
          rw [List.getElem_idxOf hiy, List.getElem_idxOf hix] at this
          exact lt_asymm hxy this
      exact ord_add_lt_add_left (Nat.cast_lt.mpr (by omega))
  have htoy_lt : ∀ ys l, toyR ys l → ∀ y ∈ ys, y < B := by
    intro ys l hr y hy
    have h2B : (ω : O) + (ω : O) < B := ord_lt_add_of_pos_right _ Ordinal.omega0_pos
    rcases hr with ⟨-, rfl | ⟨n, rfl⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact Ordinal.omega0_pos.trans ((ord_lt_add_of_pos_right _ Ordinal.omega0_pos).trans h2B)
      · exact (ord_lt_add_of_pos_right _ Ordinal.omega0_pos).trans h2B
      · exact h2B
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact Ordinal.omega0_pos.trans ((ord_lt_add_of_pos_right _ Ordinal.omega0_pos).trans h2B)
      · exact (Ordinal.natCast_lt_omega0 _).trans ((ord_lt_add_of_pos_right _ Ordinal.omega0_pos).trans h2B)
      · exact (ord_add_lt_add_left (Ordinal.natCast_lt_omega0 _)).trans h2B
  refine ⟨h, ⟨hmono, fun p _ hpB => by dsimp [h]; rw [if_pos hpB], ?_⟩, hlt_B⟩
  intro ys l hys
  constructor
  · intro hr
    have hmap : ys.map h = ys := by
      calc ys.map h = ys.map id := List.map_congr_left fun y hy => by dsimp [h]; rw [if_pos (htoy_lt ys l hr y hy)]
        _ = ys := List.map_id ys
    rw [hmap]; exact hr
  · intro hr'
    have hmap : ys.map h = ys := by
      calc ys.map h = ys.map id := List.map_congr_left fun y hy => ?_
        _ = ys := List.map_id ys
      by_cases hyB : y < B
      · dsimp [h]; rw [if_pos hyB]
      · exfalso
        have hhy : h y = (ω : O) + (ω : O) + ((m + 1 + hiList.idxOf y : ℕ) : O) := by dsimp [h]; rw [if_neg hyB]
        have hmem : h y ∈ ys.map h := List.mem_map_of_mem hy
        have hle2 : (ω : O) + (ω : O) < h y := by
          rw [hhy]
          exact ord_lt_add_of_pos_right _ (ord_natCast_pos (by omega))
        rcases hr' with ⟨-, heq | ⟨n, heq⟩⟩
        · rw [heq] at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h0 | hω | h2ω
          · exact not_lt_zero (h0 ▸ (Ordinal.omega0_pos.trans ((ord_lt_add_of_pos_right _ Ordinal.omega0_pos).trans hle2)))
          · exact not_lt_of_ge le_self_add (hω ▸ hle2)
          · exact lt_irrefl _ (h2ω ▸ hle2)
        · rw [heq] at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h0 | hn | hωn
          · exact not_lt_zero (h0 ▸ (Ordinal.omega0_pos.trans ((ord_lt_add_of_pos_right _ Ordinal.omega0_pos).trans hle2)))
          · exact not_lt_of_ge ((Ordinal.natCast_lt_omega0 _).le.trans le_self_add) (hn ▸ hle2)
          · exact not_lt_of_ge (ord_add_lt_add_left (Ordinal.natCast_lt_omega0 _)).le (hωn ▸ hle2)
    rw [hmap] at hr'; exact hr'

/-- Every positive core point of `toyR` is at least `ω + ω + ω`. -/
theorem omega_mul_three_le_of_posCoreR_toyR {b : O} (hb : PosCoreR toyR b) :
    (ω : O) + (ω : O) + (ω : O) ≤ b := by
  by_contra hnot
  have hlt : b < (ω : O) + (ω : O) + (ω : O) := not_le.mp hnot
  by_cases hb2 : b < (ω : O) + (ω : O)
  · exact not_posCoversR_toyR_zero_of_lt hb2 fun F =>
      let ⟨h, ch, hltb⟩ := hb F
      ⟨h, ⟨ch.1, fun p _ hp0 => (not_lt_zero hp0).elim, ch.2.2⟩, hltb⟩
  · rcases (not_lt.mp hb2).eq_or_lt with rfl | h2lt
    · exact not_posCoversR_toyR_omega_succ fun F =>
        let ⟨h, ch, hltb⟩ := hb F
        ⟨h, ⟨ch.1, fun p hp hp1 => ch.2.1 p hp (hp1.trans (ord_add_lt_add_left Ordinal.one_lt_omega0)),
          ch.2.2⟩, hltb⟩
    · -- `ω + ω < b < ω + ω + ω`, so `b = ω + ω + k` for some `k ≥ 1`, impossible for a `PosCoreR`
      have hsub : b - ((ω : O) + (ω : O)) < (ω : O) := by
        by_contra hnot2
        have hge := not_lt.mp hnot2
        have : (ω : O) + (ω : O) + (ω : O) ≤ b := by
          calc (ω : O) + (ω : O) + (ω : O)
              ≤ (ω : O) + (ω : O) + (b - ((ω : O) + (ω : O))) := ord_add_le_add_left hge
            _ = b := Ordinal.add_sub_cancel_of_le h2lt.le
        exact not_lt_of_ge this hlt
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hsub
      have hbeq : b = (ω : O) + (ω : O) + (k : O) := by
        rw [← hk, Ordinal.add_sub_cancel_of_le h2lt.le]
      have hkpos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, Nat.cast_zero, add_zero] at hbeq
        exact h2lt.ne' hbeq
      let F : Finset O := {(ω : O) + (ω : O) + ((k - 1 : ℕ) : O), b}
      obtain ⟨h, ch, hltb⟩ := hb F
      have hprev_lt : (ω : O) + (ω : O) + ((k - 1 : ℕ) : O) < b := by
        rw [hbeq]
        exact ord_add_lt_add_left (Nat.cast_lt.mpr (by omega))
      have hfix : h ((ω : O) + (ω : O) + ((k - 1 : ℕ) : O)) =
          (ω : O) + (ω : O) + ((k - 1 : ℕ) : O) :=
        ch.2.1 _ (by simp [F]) hprev_lt
      have hcov : ((ω : O) + (ω : O) + ((k - 1 : ℕ) : O)) ⋖ b := by
        rw [hbeq, show (k : O) = ((k - 1 : ℕ) : O) + 1 by norm_cast; omega, ← add_assoc]
        exact Order.covBy_add_one _
      have h1 : (ω : O) + (ω : O) + ((k - 1 : ℕ) : O) < h b := by
        rw [← hfix]
        exact ch.1 _ (by simp [F]) _ (by simp [F]) hprev_lt
      exact hcov.2 h1 (hltb b (by simp [F]))

/-- **Toy-Model Stage-1 Separation Theorem (ZFC):**
The `Shape`-valid predicate `toyR` on `Ordinal.{0}` has stage-1 bound exactly `ω + ω` (both
signed and positive) and least core point exactly `ω + ω + ω` (both signed and positive), so
`S_R^+ = S_R = ω + ω < ω + ω + ω = C_R^+ = C_R`. -/
theorem toyR_stageOne_lt_leastCore :
    CoversR toyR 0 ((ω : O) + (ω : O)) ∧
    PosCoversR toyR 0 ((ω : O) + (ω : O)) ∧
    (∀ b < (ω : O) + (ω : O), ¬ PosCoversR toyR 0 b) ∧
    ¬ PosCoversR toyR ((ω : O) + 1) ((ω : O) + (ω : O)) ∧
    CoreR toyR ((ω : O) + (ω : O) + (ω : O)) ∧
    (∀ b, PosCoreR toyR b → (ω : O) + (ω : O) + (ω : O) ≤ b) :=
  ⟨coversR_toyR_zero, posCoversR_of_coversR coversR_toyR_zero,
   fun _ hb => not_posCoversR_toyR_zero_of_lt hb,
   not_posCoversR_toyR_omega_succ,
   coreR_toyR_omega_mul_three,
   fun _ hb => omega_mul_three_le_of_posCoreR_toyR hb⟩

end ToyModelSeparation

/-! ### 6. `R1Calculator` Kernel Checks Below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def o1 : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oOmega : ONote := ONote.oadd o1 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd o1 1 o1
private def oOmegaAdd2 : ONote := ONote.oadd o1 1 (ONote.oadd ONote.zero 2 ONote.zero)
private def oOmegaAdd3 : ONote := ONote.oadd o1 1 (ONote.oadd ONote.zero 3 ONote.zero)
private def oOmegaMul2 : ONote := ONote.oadd o1 2 ONote.zero
private def oOmegaMul2Add1 : ONote := ONote.oadd o1 2 o1
private def oOmegaMul2Add2 : ONote := ONote.oadd o1 2 (ONote.oadd ONote.zero 2 ONote.zero)
private def oOmegaMul3 : ONote := ONote.oadd o1 3 ONote.zero
private def oOmegaMul3Add1 : ONote := ONote.oadd o1 3 o1
private def oOmegaMul3Add2 : ONote := ONote.oadd o1 3 (ONote.oadd ONote.zero 2 ONote.zero)

/-- Kernel-verified `R1Calculator` checks at the concrete landmarks of Sections 4 and 5:
`ω`, `ω + 1`, `ω + 2`, `ω · 2`, and `ω · 3`. -/
theorem r1check_successor_pins_and_toy_landmarks :
    endpoint oOmega = oOmegaAdd1 ∧
    endpoint oOmegaAdd1 = oOmegaAdd1 ∧
    endpoint oOmegaAdd2 = oOmegaAdd2 ∧
    endpoint oOmegaMul2 = oOmegaMul2Add1 ∧
    endpoint oOmegaMul3 = oOmegaMul3Add1 ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd2, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaAdd1, by decide⟩ ⟨oOmegaAdd2, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaMul2, by decide⟩ ⟨oOmegaMul2Add1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaMul2, by decide⟩ ⟨oOmegaMul2Add2, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaMul3, by decide⟩ ⟨oOmegaMul3Add1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaMul3, by decide⟩ ⟨oOmegaMul3Add2, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreSuccessorPins

#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.fact_of_length_eq_succ
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.exists_lt_head_of_fact
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.not_covBy_head_of_fact
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.covBy_shift_of_fact
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.not_covBy_head_triple
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.isSuccLimit_head_of_fact_ordinal
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.isSuccLimit_head_triple_ordinal
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.posCovers_succ_of_twoSidedPin
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.covers_succ_of_twoSidedPin
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.lowerPinPosI_of_covBy
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.upperPinPosI_of_factTopMax
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.upperPinPosI_of_tripleMidMax
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.upperPinSignedI_of_negFactTopMax
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.not_twoSidedPin_at_stageOneI_threshold
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.not_upperPinSignedI_of_covBy_at_stageOneI_threshold
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.not_twoSidedPin_at_posStageOneI_threshold
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.stageOneI_eq_leastCoreI_of_twoSidedPin_or_signedRelCutAt
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.resetAt_strictMono_fix_bound
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.succInsert_pos_of_reset
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.succInsert_signed_of_reset
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.fact_omega_succ_triple
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.fact_omega_triple_iff
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.twoSidedPin_omega_add_one
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.twoSidedPin_omega_add_two
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.toyR_shape
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.coversR_toyR_zero
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.not_posCoversR_toyR_zero_of_lt
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.not_posCoversR_toyR_omega_succ
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.coreR_toyR_omega_mul_three
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.omega_mul_three_le_of_posCoreR_toyR
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.toyR_stageOne_lt_leastCore
#print axioms LogicUnity.CrossRepo.ImageCoreSuccessorPins.r1check_successor_pins_and_toy_landmarks
