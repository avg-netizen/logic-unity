import LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers
import LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega
import R1Calculator.Correctness

/-! # Universal `NoCrossing`-Shift Isomorphism and Unconditional ZFC `Covers (ω^(ω+1)) S_I`

Addresses `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `I`-side)
unconditionally in ZFC (no normal measure, no large-cardinal hypotheses), pushing the
unconditional ZFC stage-1 invariance frontier on `I` from `ω^ω + ω + 4` to `ω^(ω + 1)`:

1. **Universal `NoCrossing`-Shift Isomorphism Theorem (`fact_map_add_iff_of_noCrossing_succ`)**:
   For EVERY ordinal `D₀ : Ordinal.{0}` such that `NoCrossing (D₀ + 1)`, every `zs : List Ordinal.{0}`,
   and every `l : ℕ`:
   `SubtleOmega.Fact (zs.map ((D₀ + 1) + ·)) l ↔ SubtleOmega.Fact zs l`.
   This holds uniformly for ALL ordinals in `Ordinal.{0}` (with no `< ω^ω` or `< ε₀` restriction),
   and applies to all `SubtleOmega.Fact` clauses (shape, `Refl`, pointer, and coinductive `Image`).

2. **Additive closure of `NoCrossing` and `Copy 0`-pinning blocks**:
   - `noCrossing_add_of_succ`: `NoCrossing (D₀ + 1) → NoCrossing E → NoCrossing ((D₀ + 1) + E)`.
   - `pinningBlock_add_of_succ`: if `NoCrossing (D₀ + 1)`, `P_D` pins `[D₀ + 1, ∞)` under `Copy 0`,
     and `P_E` pins `e₀` under `Copy 0`, then `P_D ∪ P_E.image ((D₀ + 1) + ·)` pins
     `(D₀ + 1) + e₀` under `Copy 0`.
   - `noCrossing_of_cofinal` & `covers_stageOneI_of_cofinal`: general limit-ordinal closure of
     `NoCrossing` and `ImageCore.Covers _ S_I`.

3. **Uniform `k`-fold iteration of `D = ω^ω + ω + 4` and limit `ω^(ω + 1)`**:
   - `noCrossing_omega_pow_omega_mul_add_four`: for every `k : ℕ`,
     `NoCrossing (ω^ω * (k + 1) + ω + 4)`.
   - `omega_pow_omega_mul_add_three_le_copy_zero`: finite pinning block `iterBlock k` pins
     `ω^ω * (k + 1) + ω + 3` under every `Copy 0`.
   - `covers_omega_pow_omega_mul_add_four_stageOneI`: for every `k : ℕ`,
     `ImageCore.Covers (ω^ω * (k + 1) + ω + 4) S_I` and `ω^ω * (k + 1) + ω + 3 < S_I`.
   - `noCrossing_omega_pow_omega_add_one`: `NoCrossing (ω^(ω + 1))`.
   - `omega_pow_omega_add_one_le_stageOneI`: `ω^(ω + 1) ≤ S_I`.
   - `covers_omega_pow_omega_add_one_stageOneI`: `ImageCore.Covers (ω^(ω + 1)) S_I`.
   - `next_eq_stageOneI_of_le_omega_pow_omega_add_one`: `∀ p ≤ ω^(ω + 1), ImageCore.next p = S_I`.
   - `exists_omega_pow_omega_add_one_le_failing_threshold_of_not_covers_stageOneI`.

4. **`R1Calculator` kernel checks (`by decide`)** at `ω^ω · 2` and `ω^(ω + 1)`.
-/

namespace LogicUnity.CrossRepo.ImageCoreNoCrossingShift

open Ordinal Order
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers
open LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega

set_option linter.unusedSectionVars false

private abbrev O := Ordinal.{0}
local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape

/-! ### 1. Basic list and ordinal-shift helpers -/

section ShiftHelpers

private lemma add_strictMono (D : O) : StrictMono (D + ·) :=
  fun _ _ h => (add_lt_add_iff_left D).mpr h

private lemma add_injective (D : O) : Function.Injective (D + ·) :=
  (add_strictMono D).injective

private lemma sub_lt_of_ge_of_lt_add {D y top : O} (hD : D ≤ y) (hlt : y < D + top) :
    y - D < top := by
  have h1 : D + (y - D) < D + top := by rwa [Ordinal.add_sub_cancel_of_le hD]
  exact (add_lt_add_iff_left D).mp h1

private lemma sub_lt_sub_of_ge_of_lt {D x y : O} (hD : D ≤ x) (hxy : x < y) :
    x - D < y - D := by
  have hDy : D ≤ y := hD.trans hxy.le
  have h1 : D + (x - D) < D + (y - D) := by
    rw [Ordinal.add_sub_cancel_of_le hD, Ordinal.add_sub_cancel_of_le hDy]
    exact hxy
  exact (add_lt_add_iff_left D).mp h1

private lemma map_add_sub_cancel (D : O) (xs : List O) :
    (xs.map (D + ·)).map (· - D) = xs := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id xs]
  exact List.map_congr_left fun x _ => by simp [Ordinal.add_sub_cancel]

private lemma map_sub_add_cancel {D : O} {xs : List O} (hge : ∀ x ∈ xs, D ≤ x) :
    (xs.map (· - D)).map (D + ·) = xs := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id xs]
  exact List.map_congr_left fun x hx => by
    simp [Ordinal.add_sub_cancel_of_le (hge x hx)]

private lemma getLast?_map_add (D : O) {xs : List O} {c : O} (hc : xs.getLast? = some c) :
    (xs.map (D + ·)).getLast? = some (D + c) := by
  rw [List.getLast?_map, hc, Option.map_some]

private lemma shape_map_add_iff (D : O) (zs : List O) (l : ℕ) :
    Shape (zs.map (D + ·)) l ↔ Shape zs l := by
  unfold ReflectionCompletion.ShapedFacts.Shape
  rw [List.pairwise_map, List.length_map]
  simp [add_lt_add_iff_left]

private lemma suitable_map_add_iff (D : O) (zs : List O) (l : ℕ) :
    Suitable (zs.map (D + ·)) l ↔ Suitable zs l := by
  simp [Suitable]

private lemma kList_map (f : O → O) (xs us ys : List O) (l k : ℕ) :
    (kList xs us ys l k).map f = kList (xs.map f) (us.map f) (ys.map f) l k := by
  simp [kList, List.map_append, List.map_take, List.map_drop, List.map_dropLast]

private lemma fList_map (f : O → O) (xs us ys : List O) (l : ℕ) :
    (fList xs us ys l).map f = fList (xs.map f) (us.map f) (ys.map f) l := by
  simp [fList, List.map_append, List.map_take, List.map_drop, List.map_dropLast]

private lemma getLast?_fList_of_suitable {xs us ys : List O} {l : ℕ} {top : O}
    (hs : Suitable xs l) (htop : xs.getLast? = some top) :
    (fList xs us ys l).getLast? = some top := by
  have h2l : 2 * l < xs.length := by rw [hs.1]; omega
  have hne : xs.drop (2 * l) ≠ [] := by
    intro h
    have hlen : (xs.drop (2 * l)).length = 0 := by simp [h]
    rw [List.length_drop, hs.1] at hlen
    omega
  rw [fList, List.getLast?_append_of_ne_nil _ hne, List.getLast?_drop, if_neg (by omega)]
  exact htop

private lemma pairwise_lt_ge_head {xs : List O} (hpw : xs.Pairwise (· < ·))
    {x : O} (hx : xs[0]? = some x) : ∀ y ∈ xs, x ≤ y := by
  cases xs with
  | nil => simp at hx
  | cons a as =>
    simp at hx
    subst hx
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hpw).1 y hmem).le

private lemma one_lt_top_of_nontrivial_fact {zs : List O} {l : ℕ} {top : O}
    (hf : SubtleOmega.Fact zs l) (hlen : l + 2 ≤ zs.length) (htop : zs.getLast? = some top) :
    (1 : O) < top := by
  have hsh := fact_shape hf
  have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have htop_eq : zs.getLast hne = top := by
    rw [List.getLast?_eq_some_getLast hne] at htop
    exact Option.some.inj htop
  have h0_lt_top : zs[0]'(by omega) < top := by
    rw [← htop_eq, List.getLast_eq_getElem hne]
    exact List.pairwise_iff_getElem.mp hsh.1 0 (zs.length - 1) (by omega) (by omega) (by omega)
  have h1_lt_w : (1 : O) < ω := by simp [Ordinal.one_lt_omega0]
  have hw_le_0 : (ω : O) ≤ zs[0]'(by omega) := by
    rw [Ordinal.omega0_le]
    intro n
    induction n with
    | zero => exact zero_le
    | succ n ih =>
      have hlt : (n : O) < zs[0]'(by omega) := by
        rcases ih.eq_or_lt with heq | hlt
        · exfalso
          cases n with
          | zero => exact hlim.1 (fun y _ => heq ▸ zero_le)
          | succ m =>
            have hsucc : Order.succ (m : O) = zs[0]'(by omega) := by
              rw [← heq, Order.succ_eq_add_one, Nat.cast_succ]
            exact hlim.2 _ (hsucc ▸ Order.covBy_succ _)
        · exact hlt
      have hsucc : ((n + 1 : ℕ) : O) = Order.succ (n : O) := by
        rw [Nat.cast_succ, Order.succ_eq_add_one]
      exact (hsucc ▸ hlim.succ_lt hlt).le
  exact h1_lt_w.trans_le hw_le_0 |>.trans h0_lt_top

end ShiftHelpers

/-! ### 2. Universal `NoCrossing`-Shift Isomorphism Theorem -/

section NoCrossingShift

/-- Lifting `Refl` across `D + ·` given `NoCrossing D`, `1 < top`, and the shift equivalence below `top`. -/
private theorem refl_map_add_of_refl {D top : O} (hnc : NoCrossing D) (h1top : (1 : O) < top)
    (ih : ∀ d < top, ∀ ys m, ys.getLast? = some d →
      (SubtleOmega.Fact (ys.map (D + ·)) m ↔ SubtleOmega.Fact ys m))
    {xs : List O} {l : ℕ}
    (hrefl : Refl (BelowR SubtleOmega.Fact top) xs top l) :
    Refl (BelowR SubtleOmega.Fact (D + top)) (xs.map (D + ·)) (D + top) l := by
  classical
  intro F hlow
  let Fhi : Finset O := (F.filter (D ≤ ·)).image (· - D)
  let Fhi' : Finset O := Fhi ∪ {0, 1}
  have hlow' : ∀ x ∈ Fhi', x < top := by
    intro x hx
    simp only [Fhi', Fhi, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨y, ⟨hyF, hDy⟩, rfl⟩ | rfl | rfl
    · exact sub_lt_of_ge_of_lt_add hDy (hlow y hyF)
    · exact zero_lt_one.trans h1top
    · exact h1top
  obtain ⟨h, hmono, hfix, hpin, hkeep⟩ := hrefl Fhi' hlow'
  have hlt_top : ∀ x ∈ Fhi', h x < top := by
    intro x hx
    rcases eq_or_lt_of_le (zero_le : (0 : O) ≤ x) with hx0 | hxpos
    · rw [← hx0]
      have h01 : BelowR SubtleOmega.Fact top [0, 1] 1 := by
        refine ⟨fact_of_len_eq_succ (by simp) Nat.zero_lt_one rfl, ?_⟩
        intro d hd; simp at hd; subst hd; exact h1top
      have h01' := hkeep [0, 1] 1 h01 (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> simp [Fhi'])
      have hh1_lt : h 1 < top := h01'.2 (h 1) (by simp)
      have hh0_lt : h 0 < h 1 := hmono 0 (by simp [Fhi']) 1 (by simp [Fhi']) zero_lt_one
      exact hh0_lt.trans hh1_lt
    · have h0x : BelowR SubtleOmega.Fact top [0, x] 1 := by
        refine ⟨fact_of_len_eq_succ (by simp [hxpos]) Nat.zero_lt_one rfl, ?_⟩
        intro d hd; simp at hd; subst hd; exact hlow' x hx
      have h0x' := hkeep [0, x] 1 h0x (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · simp [Fhi']
        · exact hx)
      exact h0x'.2 (h x) (by simp)
  let f : O → O := fun y => if y < D then y else D + h (y - D)
  have hmem_Fhi' : ∀ y ∈ F, D ≤ y → y - D ∈ Fhi' := fun y hy hDy =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hDy⟩, rfl⟩)
  have hf_mono : ∀ y ∈ F, ∀ z ∈ F, y < z → f y < f z := by
    intro y hy z hz hyz
    by_cases hyD : y < D
    · by_cases hzD : z < D
      · simp [f, hyD, hzD, hyz]
      · simp only [f, hyD, hzD, ↓reduceIte]
        exact hyD.trans_le le_self_add
    · have hzD : ¬ z < D := fun hlt => hyD (hyz.trans hlt)
      simp only [f, hyD, hzD, ↓reduceIte]
      have hDy : D ≤ y := not_lt.mp hyD
      have hDz : D ≤ z := not_lt.mp hzD
      exact (add_lt_add_iff_left D).mpr
        (hmono _ (hmem_Fhi' y hy hDy) _ (hmem_Fhi' z hz hDz) (sub_lt_sub_of_ge_of_lt hDy hyz))
  refine ⟨f, hf_mono, ?_, ?_, ?_⟩
  · intro y hy hlt_all
    by_cases hyD : y < D
    · simp [f, hyD]
    · have hDy : D ≤ y := not_lt.mp hyD
      simp only [f, hyD, ↓reduceIte]
      have hsub_lt : ∀ z ∈ xs, y - D < z := fun z hz => by
        have h1 : y < D + z := hlt_all (D + z) (List.mem_map_of_mem hz)
        exact sub_lt_of_ge_of_lt_add hDy h1
      rw [hfix (y - D) (hmem_Fhi' y hy hDy) hsub_lt, Ordinal.add_sub_cancel_of_le hDy]
  · intro i a' b' ha' hb' hb'F
    rw [List.getElem?_map] at ha' hb'
    cases ha : xs[i]? with
    | none => simp [ha] at ha'
    | some a =>
      cases hb : xs[i + l]? with
      | none => simp [hb] at hb'
      | some b =>
        simp [ha] at ha'
        simp [hb] at hb'
        subst ha' hb'
        have hDb : D ≤ D + b := le_self_add
        have hnotlt : ¬ D + b < D := not_lt.mpr hDb
        simp only [f, hnotlt, ↓reduceIte, Ordinal.add_sub_cancel]
        have hb_mem : b ∈ Fhi' := by
          simpa [Ordinal.add_sub_cancel] using hmem_Fhi' (D + b) hb'F hDb
        rw [hpin i a b ha hb hb_mem]
  · intro ys m ⟨hfy, hylt⟩ hyF
    have hsh := fact_shape hfy
    by_cases htriv : ys.length = m + 1
    · refine ⟨fact_of_len_eq_succ
        (List.pairwise_map.mpr (hsh.1.imp_of_mem fun {u v} hu hv huv =>
          hf_mono u (hyF u hu) v (hyF v hv) huv))
        hsh.2.1 (by simp [htriv]), ?_⟩
      intro d hd
      rw [List.getLast?_map] at hd
      cases hyl : ys.getLast? with
      | none => simp [hyl] at hd
      | some y =>
        simp [hyl] at hd
        subst hd
        have hy_mem : y ∈ F := hyF y (List.mem_of_getLast? hyl)
        by_cases hyD : y < D
        · simp only [f, hyD, ↓reduceIte]
          exact hyD.trans_le le_self_add
        · have hDy : D ≤ y := not_lt.mp hyD
          simp only [f, hyD, ↓reduceIte]
          exact (add_lt_add_iff_left D).mpr (hlt_top (y - D) (hmem_Fhi' y hy_mem hDy))
    · have hlen2 : m + 2 ≤ ys.length := by have := hsh.2.2; omega
      have hne : ys ≠ [] := by intro h; simp [h] at hlen2
      by_cases h0D : ys[0]'(by omega) < D
      · have hall : ∀ y ∈ ys, y < D := hnc ys m hfy hlen2 h0D
        have hmap : ys.map f = ys := by
          conv_rhs => rw [← List.map_id ys]
          exact List.map_congr_left fun y hy => by simp [f, hall y hy]
        rw [hmap]
        exact ⟨hfy, hylt⟩
      · have hD0 : D ≤ ys[0]'(by omega) := not_lt.mp h0D
        have hall_ge : ∀ y ∈ ys, D ≤ y := fun y hy =>
          hD0.trans (pairwise_lt_ge_head hsh.1 (List.getElem?_eq_getElem (by omega)) y hy)
        let ys' : List O := ys.map (· - D)
        have hys_eq : ys'.map (D + ·) = ys := map_sub_add_cancel hall_ge
        have hys'_mem : ∀ x ∈ ys', x ∈ Fhi' := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact hmem_Fhi' y (hyF y hy) (hall_ge y hy)
        let d := ys.getLast hne
        have hd_eq : ys.getLast? = some d := List.getLast?_eq_some_getLast hne
        have hd_ge : D ≤ d := hall_ge d (List.getLast_mem hne)
        have hd_lt : d < D + top := hylt d hd_eq
        have hd'_lt : d - D < top := sub_lt_of_ge_of_lt_add hd_ge hd_lt
        have hys'_last : ys'.getLast? = some (d - D) := by
          rw [List.getLast?_map, hd_eq, Option.map_some]
        have hfy' : SubtleOmega.Fact ys' m := by
          rw [← ih (d - D) hd'_lt ys' m hys'_last, hys_eq]
          exact hfy
        have hbelow' : BelowR SubtleOmega.Fact top ys' m := by
          refine ⟨hfy', fun d' hd' => ?_⟩
          rw [hys'_last] at hd'; cases hd'; exact hd'_lt
        have hkept := hkeep ys' m hbelow' hys'_mem
        have hmap_eq : ys.map f = (ys'.map h).map (D + ·) := by
          simp only [ys', List.map_map]
          refine List.map_congr_left fun y hy => ?_
          have hnotlt : ¬ y < D := not_lt.mpr (hall_ge y hy)
          simp [f, hnotlt]
        have hkept_last : (ys'.map h).getLast? = some (h (d - D)) := by
          rw [List.getLast?_map, hys'_last, Option.map_some]
        have hhd'_lt : h (d - D) < top := hkept.2 _ hkept_last
        rw [hmap_eq]
        refine ⟨(ih (h (d - D)) hhd'_lt (ys'.map h) m hkept_last).mpr hkept.1, ?_⟩
        intro e he
        rw [getLast?_map_add D hkept_last] at he
        cases he
        exact (add_lt_add_iff_left D).mpr hhd'_lt

/-- Projecting `Refl` down across `(D₀ + 1) + ·` using the fixed point `D₀` and the shift equivalence below `top`. -/
private theorem refl_of_refl_map_add {D₀ top : O}
    (ih : ∀ d < top, ∀ ys m, ys.getLast? = some d →
      (SubtleOmega.Fact (ys.map ((D₀ + 1) + ·)) m ↔ SubtleOmega.Fact ys m))
    {xs : List O} {l : ℕ}
    (hrefl : Refl (BelowR SubtleOmega.Fact ((D₀ + 1) + top)) (xs.map ((D₀ + 1) + ·)) ((D₀ + 1) + top) l) :
    Refl (BelowR SubtleOmega.Fact top) xs top l := by
  classical
  let D : O := D₀ + 1
  intro G hlow
  let F : Finset O := insert D₀ (G.image (D + ·))
  have hD₀_lt_D : D₀ < D := lt_add_one D₀
  have hlowF : ∀ y ∈ F, y < D + top := by
    intro y hy
    simp only [F, Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨x, hx, rfl⟩
    · exact hD₀_lt_D.trans_le le_self_add
    · exact (add_lt_add_iff_left D).mpr (hlow x hx)
  obtain ⟨f, fmono, ffix, fpin, fkeep⟩ := hrefl F hlowF
  have hfD₀ : f D₀ = D₀ := by
    apply ffix D₀ (by simp [F])
    intro z' hz'
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hz'
    exact hD₀_lt_D.trans_le le_self_add
  have hf_ge : ∀ x ∈ G, D ≤ f (D + x) := by
    intro x hx
    have hlt : D₀ < f (D + x) := by
      rw [← hfD₀]
      exact fmono D₀ (by simp [F]) (D + x) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
        (hD₀_lt_D.trans_le le_self_add)
    rw [show D = Order.succ D₀ from (Order.succ_eq_add_one D₀).symm]
    exact Order.succ_le_of_lt hlt
  let h : O → O := fun x => f (D + x) - D
  have hD_add_h : ∀ x ∈ G, D + h x = f (D + x) := fun x hx =>
    Ordinal.add_sub_cancel_of_le (hf_ge x hx)
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have h1 : D + h x < D + h y := by
      rw [hD_add_h x hx, hD_add_h y hy]
      exact fmono (D + x) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
        (D + y) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy))
        ((add_lt_add_iff_left D).mpr hxy)
    exact (add_lt_add_iff_left D).mp h1
  · intro x hx hlt_all
    have hfx : f (D + x) = D + x := by
      apply ffix (D + x) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
      intro z' hz'
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
      exact (add_lt_add_iff_left D).mpr (hlt_all z hz)
    simp [h, hfx, Ordinal.add_sub_cancel]
  · intro i a b ha hb hbG
    have ha' : (xs.map (D + ·))[i]? = some (D + a) := by
      rw [List.getElem?_map, ha, Option.map_some]
    have hb' : (xs.map (D + ·))[i + l]? = some (D + b) := by
      rw [List.getElem?_map, hb, Option.map_some]
    have hfb : f (D + b) = D + a :=
      fpin i (D + a) (D + b) ha' hb' (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hbG))
    simp [h, hfb, Ordinal.add_sub_cancel]
  · intro ys m ⟨hfy, hylt⟩ hyG
    have hsh := fact_shape hfy
    have hne : ys ≠ [] := by intro h0; have := hsh.2.2; simp [h0] at this
    let d := ys.getLast hne
    have hd_eq : ys.getLast? = some d := List.getLast?_eq_some_getLast hne
    have hd_lt : d < top := hylt d hd_eq
    have hfy_shift : SubtleOmega.Fact (ys.map (D + ·)) m := (ih d hd_lt ys m hd_eq).mpr hfy
    have hbelow_shift : BelowR SubtleOmega.Fact (D + top) (ys.map (D + ·)) m := by
      refine ⟨hfy_shift, fun e he => ?_⟩
      rw [getLast?_map_add D hd_eq] at he
      cases he
      exact (add_lt_add_iff_left D).mpr hd_lt
    have hinF : ∀ y ∈ ys.map (D + ·), y ∈ F := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hyG x hx))
    have hkept := fkeep (ys.map (D + ·)) m hbelow_shift hinF
    have hmap_eq : (ys.map (D + ·)).map f = (ys.map h).map (D + ·) := by
      simp only [List.map_map]
      refine List.map_congr_left fun x hx => ?_
      simp [hD_add_h x (hyG x hx)]
    rw [hmap_eq] at hkept
    have hh_last : (ys.map h).getLast? = some (h d) := by
      rw [List.getLast?_map, hd_eq, Option.map_some]
    have hhd_lt : h d < top := by
      have h1 : D + h d < D + top := hkept.2 (D + h d) (getLast?_map_add D hh_last)
      exact (add_lt_add_iff_left D).mp h1
    refine ⟨(ih (h d) hhd_lt (ys.map h) m hh_last).mp hkept.1, fun e he => ?_⟩
    rw [hh_last] at he; cases he; exact hhd_lt

/-- **Universal `NoCrossing`-Shift Isomorphism Theorem (unconditional in ZFC):**
For EVERY ordinal `D₀ : Ordinal.{0}` with `NoCrossing (D₀ + 1)`, every `zs : List Ordinal.{0}`,
and every `l : ℕ`:
`SubtleOmega.Fact (zs.map ((D₀ + 1) + ·)) l ↔ SubtleOmega.Fact zs l`. -/
theorem fact_map_add_iff_of_noCrossing_succ {D₀ : O} (hnc : NoCrossing (D₀ + 1)) :
    ∀ (zs : List O) (l : ℕ),
      SubtleOmega.Fact (zs.map ((D₀ + 1) + ·)) l ↔ SubtleOmega.Fact zs l := by
  let D : O := D₀ + 1
  have hmain : ∀ top : O, ∀ zs l, zs.getLast? = some top →
      (SubtleOmega.Fact (zs.map (D + ·)) l ↔ SubtleOmega.Fact zs l) := by
    intro top
    induction top using WellFoundedLT.induction with
    | ind top ih =>
      intro zs l htop
      constructor
      · -- (⇒) Fact (zs.map (D + ·)) l → Fact zs l, by coinduction at top
        intro hf_shift
        let H : Set (List O × ℕ) :=
          {q | q.1.getLast? = some top ∧ SubtleOmega.Fact (q.1.map (D + ·)) q.2}
        refine coinduct top H ?_ (zs, l) ⟨htop, hf_shift⟩
        rintro ⟨ws, m⟩ ⟨hwtop, hwf⟩
        have hwtop' : (ws.map (D + ·)).getLast? = some (D + top) := getLast?_map_add D hwtop
        obtain ⟨⟨hsh', hrefl', hptr'⟩, himg'⟩ := fact_unfold hwtop' hwf
        refine ⟨hwtop, ⟨(shape_map_add_iff D ws m).mp hsh', ?_, ?_⟩, ?_⟩
        · have hrefl_eq : (ws.map (D + ·)).dropLast = ws.dropLast.map (D + ·) :=
            List.map_dropLast.symm
          rw [hrefl_eq] at hrefl'
          exact refl_of_refl_map_add ih hrefl'
        · intro hm3 hlen6
          have ⟨hpsh', hprefl'⟩ := hptr' hm3 (by simpa using hlen6)
          have hdrop_eq : (ws.map (D + ·)).drop 3 = (ws.drop 3).map (D + ·) :=
            List.map_drop.symm
          rw [hdrop_eq] at hpsh' hprefl'
          refine ⟨(shape_map_add_iff D (ws.drop 3) 1).mp hpsh', ?_⟩
          rw [← List.map_dropLast] at hprefl'
          exact refl_of_refl_map_add ih hprefl'
        · intro hsuit us hreq
          have hsuit' : Suitable (ws.map (D + ·)) m := (suitable_map_add_iff D ws m).mpr hsuit
          have hreq' : ReqAt (ws.map (D + ·)) m (us.map (D + ·)) := by
            refine ⟨by simpa using hreq.1,
              List.pairwise_map.mpr (hreq.2.1.imp fun h => (add_lt_add_iff_left D).mpr h), ?_⟩
            intro u' hu'
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
            constructor
            · intro x' hx'
              rw [← List.map_take] at hx'
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
              exact (add_lt_add_iff_left D).mpr ((hreq.2.2 u hu).1 x hx)
            · intro x' hx'
              rw [← List.map_drop] at hx'
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
              exact (add_lt_add_iff_left D).mpr ((hreq.2.2 u hu).2 x hx)
          obtain ⟨ys', hans', hf_next'⟩ := himg' hsuit' (us.map (D + ·)) hreq'
          have hys'_ge : ∀ y' ∈ ys', D ≤ y' := by
            intro y' hy'
            have h0_lt : 0 < ws.dropLast.length := by
              rw [List.length_dropLast, hsuit.1]; have := hsuit.2; omega
            have hmem0 : D + ws.dropLast[0] ∈ (ws.map (D + ·)).dropLast := by
              rw [← List.map_dropLast]
              exact List.mem_map_of_mem (List.getElem_mem h0_lt)
            exact le_self_add.trans ((hans'.2.2.1 y' hy').1 _ hmem0).le
          let ys : List O := ys'.map (· - D)
          have hys_map : ys.map (D + ·) = ys' := map_sub_add_cancel hys'_ge
          refine ⟨ys, ⟨by simp [ys, hans'.1], ?_, ?_, ?_⟩, ?_⟩
          · have hpw := hans'.2.1
            rw [← hys_map, List.pairwise_map] at hpw
            exact hpw.imp fun h => (add_lt_add_iff_left D).mp h
          · intro y hy
            have hy' : D + y ∈ ys' := hys_map ▸ List.mem_map_of_mem hy
            constructor
            · intro x hx
              have hx' : D + x ∈ (ws.map (D + ·)).dropLast := by
                rw [← List.map_dropLast]; exact List.mem_map_of_mem hx
              exact (add_lt_add_iff_left D).mp ((hans'.2.2.1 _ hy').1 _ hx')
            · intro x hx
              have hx' : D + x ∈ (ws.map (D + ·)).drop (2 * m) := by
                rw [← List.map_drop]; exact List.mem_map_of_mem hx
              exact (add_lt_add_iff_left D).mp ((hans'.2.2.1 _ hy').2 _ hx')
          · intro k hk
            have hk' : k < (us.map (D + ·)).length := by simpa using hk
            have hlowk := hans'.2.2.2 k hk'
            rw [← hys_map, ← kList_map] at hlowk
            have hshk := fact_shape hlowk.1
            have hnek : kList ws us ys m k ≠ [] := by
              intro h0
              have := hshk.2.2
              simp [h0] at this
            let dk := (kList ws us ys m k).getLast hnek
            have hdk_eq : (kList ws us ys m k).getLast? = some dk :=
              List.getLast?_eq_some_getLast hnek
            have hdk_lt : dk < top :=
              (add_lt_add_iff_left D).mp (hlowk.2 (D + dk) (getLast?_map_add D hdk_eq))
            refine ⟨(ih dk hdk_lt _ (m + k + 1) hdk_eq).mp hlowk.1, fun e he => ?_⟩
            rw [hdk_eq] at he; cases he; exact hdk_lt
          · refine ⟨getLast?_fList_of_suitable hsuit hwtop, ?_⟩
            rw [fList_map, hys_map]
            simpa using hf_next'
      · -- (⇐) Fact zs l → Fact (zs.map (D + ·)) l
        intro hf
        have hsh := fact_shape hf
        by_cases htriv : zs.length = l + 1
        · exact fact_of_len_eq_succ ((shape_map_add_iff D zs l).mpr hsh).1 hsh.2.1
            (by simp [htriv])
        · have hlen2 : l + 2 ≤ zs.length := by have := hsh.2.2; omega
          let G : Set (List O × ℕ) :=
            {q | ∃ ws, q.1 = ws.map (D + ·) ∧ ws.getLast? = some top ∧
              q.2 + 2 ≤ ws.length ∧ SubtleOmega.Fact ws q.2}
          refine coinduct (D + top) G ?_ (zs.map (D + ·), l) ⟨zs, rfl, htop, hlen2, hf⟩
          rintro ⟨ws', m⟩ ⟨ws, rfl, hwtop, hwlen2, hwf⟩
          have h1top : (1 : O) < top := one_lt_top_of_nontrivial_fact hwf hwlen2 hwtop
          obtain ⟨⟨hshw, hreflw, hptrw⟩, himgw⟩ := fact_unfold hwtop hwf
          refine ⟨getLast?_map_add D hwtop, ⟨(shape_map_add_iff D ws m).mpr hshw, ?_, ?_⟩, ?_⟩
          · rw [← List.map_dropLast]
            exact refl_map_add_of_refl hnc h1top ih hreflw
          · intro hm3 hlen6
            have hlen6' : ws.length = 6 := by simpa using hlen6
            have ⟨hpsh, hprefl⟩ := hptrw hm3 hlen6'
            rw [← List.map_drop]
            refine ⟨(shape_map_add_iff D (ws.drop 3) 1).mpr hpsh, ?_⟩
            rw [← List.map_dropLast]
            exact refl_map_add_of_refl hnc h1top ih hprefl
          · intro hsuit' us' hreq'
            have hsuit : Suitable ws m := (suitable_map_add_iff D ws m).mp hsuit'
            have hus'_ge : ∀ u' ∈ us', D ≤ u' := by
              intro u' hu'
              have h0_lt : 0 < (ws.take m).length := by
                rw [List.length_take, hsuit.1]; have := hsuit.2; omega
              have hmem0 : D + (ws.take m)[0] ∈ (ws.map (D + ·)).take m := by
                rw [← List.map_take]
                exact List.mem_map_of_mem (List.getElem_mem h0_lt)
              exact le_self_add.trans ((hreq'.2.2 u' hu').1 _ hmem0).le
            let us : List O := us'.map (· - D)
            have hus_map : us.map (D + ·) = us' := map_sub_add_cancel hus'_ge
            have hreq : ReqAt ws m us := by
              refine ⟨by simpa [us] using hreq'.1, ?_, ?_⟩
              · have hpw := hreq'.2.1
                rw [← hus_map, List.pairwise_map] at hpw
                exact hpw.imp fun h => (add_lt_add_iff_left D).mp h
              · intro u hu
                have hu' : D + u ∈ us' := hus_map ▸ List.mem_map_of_mem hu
                constructor
                · intro x hx
                  have hx' : D + x ∈ (ws.map (D + ·)).take m := by
                    rw [← List.map_take]; exact List.mem_map_of_mem hx
                  exact (add_lt_add_iff_left D).mp ((hreq'.2.2 _ hu').1 _ hx')
                · intro x hx
                  have hx' : D + x ∈ (ws.map (D + ·)).drop m := by
                    rw [← List.map_drop]; exact List.mem_map_of_mem hx
                  exact (add_lt_add_iff_left D).mp ((hreq'.2.2 _ hu').2 _ hx')
            obtain ⟨ys, hans, hf_next⟩ := himgw hsuit us hreq
            refine ⟨ys.map (D + ·), ⟨by simp [us, hans.1],
              List.pairwise_map.mpr (hans.2.1.imp fun h => (add_lt_add_iff_left D).mpr h),
              ?_, ?_⟩, ?_⟩
            · intro y' hy'
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
              constructor
              · intro x' hx'
                rw [← List.map_dropLast] at hx'
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
                exact (add_lt_add_iff_left D).mpr ((hans.2.2.1 y hy).1 x hx)
              · intro x' hx'
                rw [← List.map_drop] at hx'
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
                exact (add_lt_add_iff_left D).mpr ((hans.2.2.1 y hy).2 x hx)
            · intro k hk'
              have hk : k < us.length := by simpa [us] using hk'
              have hlowk := hans.2.2.2 k hk
              have hshk := fact_shape hlowk.1
              have hnek : kList ws us ys m k ≠ [] := by
                intro h0; have := hshk.2.2; simp [h0] at this
              let dk := (kList ws us ys m k).getLast hnek
              have hdk_eq : (kList ws us ys m k).getLast? = some dk :=
                List.getLast?_eq_some_getLast hnek
              have hdk_lt : dk < top := hlowk.2 dk hdk_eq
              rw [← hus_map, ← kList_map]
              refine ⟨(ih dk hdk_lt _ (m + k + 1) hdk_eq).mpr hlowk.1, fun e he => ?_⟩
              rw [getLast?_map_add D hdk_eq] at he; cases he
              exact (add_lt_add_iff_left D).mpr hdk_lt
            · refine ⟨fList ws us ys m, ?_, getLast?_fList_of_suitable hsuit hwtop, ?_, ?_⟩
              · rw [fList_map, hus_map]
              · have hlen_next : (fList ws us ys m).length = 2 * (m + us.length) + 1 := by
                  simp [fList, hsuit.1, hans.1]; omega
                have hm2 := hsuit.2
                simp only [us, List.length_map] at hlen_next ⊢
                omega
              · simpa [us] using hf_next
  intro zs l
  cases htop : zs.getLast? with
  | none =>
    have hnil : zs = [] := List.getLast?_eq_none_iff.mp htop
    subst hnil
    constructor <;> intro hf <;>
      · have := (fact_shape hf).2.2; simp at this
  | some top =>
    exact hmain top zs l htop

end NoCrossingShift

/-! ### 3. Additive and cofinal closure of `NoCrossing`, pinning blocks, and `Covers _ S_I` -/

section ClosureLaws

/-- **Additive closure of `NoCrossing`:** if `NoCrossing (D₀ + 1)` and `NoCrossing E`,
then `NoCrossing ((D₀ + 1) + E)`. -/
theorem noCrossing_add_of_succ {D₀ E : O}
    (hD : NoCrossing (D₀ + 1)) (hE : NoCrossing E) :
    NoCrossing ((D₀ + 1) + E) := by
  let D : O := D₀ + 1
  intro zs l hf hlen h0 z hz
  by_cases hz0D : zs[0]'(by omega) < D
  · exact (hD zs l hf hlen hz0D z hz).trans_le le_self_add
  · have hD0 : D ≤ zs[0]'(by omega) := not_lt.mp hz0D
    have hsh := fact_shape hf
    have hall_ge : ∀ y ∈ zs, D ≤ y := fun y hy =>
      hD0.trans (pairwise_lt_ge_head hsh.1 (List.getElem?_eq_getElem (by omega)) y hy)
    let zs' : List O := zs.map (· - D)
    have hzs_eq : zs'.map (D + ·) = zs := map_sub_add_cancel hall_ge
    have hf' : SubtleOmega.Fact zs' l := by
      rw [← fact_map_add_iff_of_noCrossing_succ hD, hzs_eq]
      exact hf
    have hlen' : l + 2 ≤ zs'.length := by simp [zs', hlen]
    have h0' : zs'[0]'(by omega) < E := by
      simp only [zs', List.getElem_map]
      exact sub_lt_of_ge_of_lt_add hD0 h0
    have hz'_lt : z - D < E := hE zs' l hf' hlen' h0' (z - D) (List.mem_map_of_mem hz)
    have hz_eq : D + (z - D) = z := Ordinal.add_sub_cancel_of_le (hall_ge z hz)
    rw [← hz_eq]
    exact (add_lt_add_iff_left D).mpr hz'_lt

/-- **Additive closure of `Copy 0`-pinning blocks:**
if `NoCrossing (D₀ + 1)`, `P_D` pins `[D₀ + 1, ∞)` under `Copy 0`, and `P_E` pins `e₀`
under `Copy 0`, then `P_D ∪ P_E.image ((D₀ + 1) + ·)` pins `(D₀ + 1) + e₀` under `Copy 0`. -/
theorem pinningBlock_add_of_succ {D₀ e₀ : O} {P_D P_E : Finset O}
    (hD : NoCrossing (D₀ + 1))
    (hpinD : ∀ (F : Finset O) (g : O → O), P_D ⊆ F →
      ImageCore.Copy (0 : O) F g → ∀ q ∈ F, D₀ + 1 ≤ q → D₀ + 1 ≤ g q)
    (hpinE : ∀ (G : Finset O) (h : O → O), P_E ⊆ G →
      ImageCore.Copy (0 : O) G h → e₀ ≤ h e₀)
    (he₀_mem : e₀ ∈ P_E) :
    ∀ (F : Finset O) (g : O → O),
      P_D ∪ P_E.image ((D₀ + 1) + ·) ⊆ F →
      ImageCore.Copy (0 : O) F g →
      (D₀ + 1) + e₀ ≤ g ((D₀ + 1) + e₀) := by
  let D : O := D₀ + 1
  intro F g hsub cg
  have hsubD : P_D ⊆ F := Finset.subset_union_left.trans hsub
  have hmem_img : ∀ x ∈ P_E, D + x ∈ F := fun x hx =>
    hsub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  have hg_ge : ∀ x ∈ P_E, D ≤ g (D + x) := fun x hx =>
    hpinD F g hsubD cg (D + x) (hmem_img x hx) le_self_add
  let h : O → O := fun x => g (D + x) - D
  have hD_add_h : ∀ x ∈ P_E, D + h x = g (D + x) := fun x hx =>
    Ordinal.add_sub_cancel_of_le (hg_ge x hx)
  have ch : ImageCore.Copy (0 : O) P_E h := by
    refine ⟨?_, fun _ _ hp => absurd hp (not_lt_of_ge zero_le), ?_⟩
    · intro x hx y hy hxy
      have h1 : D + h x < D + h y := by
        rw [hD_add_h x hx, hD_add_h y hy]
        exact cg.1 (D + x) (hmem_img x hx) (D + y) (hmem_img y hy)
          ((add_lt_add_iff_left D).mpr hxy)
      exact (add_lt_add_iff_left D).mp h1
    · intro ys m hys
      have hys_img : ∀ y ∈ ys.map (D + ·), y ∈ F := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact hmem_img x (hys x hx)
      have hmap_eq : (ys.map (D + ·)).map g = (ys.map h).map (D + ·) := by
        simp only [List.map_map]
        exact List.map_congr_left fun x hx => by simp [hD_add_h x (hys x hx)]
      calc SubtleOmega.Fact ys m
          ↔ SubtleOmega.Fact (ys.map (D + ·)) m :=
            (fact_map_add_iff_of_noCrossing_succ hD ys m).symm
        _ ↔ SubtleOmega.Fact ((ys.map (D + ·)).map g) m :=
            cg.2.2 (ys.map (D + ·)) m hys_img
        _ ↔ SubtleOmega.Fact ((ys.map h).map (D + ·)) m := by
            rw [hmap_eq]
        _ ↔ SubtleOmega.Fact (ys.map h) m :=
            fact_map_add_iff_of_noCrossing_succ hD (ys.map h) m
  have he₀_le : e₀ ≤ h e₀ := hpinE P_E h (Finset.Subset.refl _) ch
  calc D + e₀ ≤ D + h e₀ := (add_le_add_iff_left D).mpr he₀_le
    _ = g (D + e₀) := hD_add_h e₀ he₀_mem

/-- **Limit / cofinal closure of `NoCrossing`**: if `NoCrossing` holds cofinally below `α`,
then `NoCrossing α`. -/
theorem noCrossing_of_cofinal {α : O}
    (hcof : ∀ β < α, ∃ γ, β < γ ∧ γ ≤ α ∧ NoCrossing γ) :
    NoCrossing α := by
  intro zs l hf hlen h0 z hz
  obtain ⟨γ, h0γ, hγα, hncγ⟩ := hcof (zs[0]'(by omega)) h0
  exact (hncγ zs l hf hlen h0γ z hz).trans_le hγα

/-- **Limit / cofinal closure of `Covers _ S_I`**: if `Covers γ S_I` holds cofinally below `α`,
then `Covers α S_I`. -/
theorem covers_stageOneI_of_cofinal {α : O}
    (hcof : ∀ β < α, ∃ γ, β < γ ∧ ImageCore.Covers γ stageOneI) :
    ImageCore.Covers α stageOneI := by
  classical
  intro F
  let Flo := F.filter (· < α)
  rcases Flo.eq_empty_or_nonempty with hemp | hne
  · have hcov0 : ImageCore.Covers (0 : O) stageOneI :=
      (ImageCore.next_spec ImageCore.reg_ordinal (by simp : (Set.Iio (0 : O)).Countable)).2.1
    obtain ⟨h, ch, hlt⟩ := hcov0 F
    refine ⟨h, ⟨ch.1, fun p hp hpα => ?_, ch.2.2⟩, hlt⟩
    have : p ∈ Flo := Finset.mem_filter.mpr ⟨hp, hpα⟩
    rw [hemp] at this
    exact (Finset.notMem_empty p this).elim
  · let m := Flo.max' hne
    have hm_lt : m < α := (Finset.mem_filter.mp (Finset.max'_mem Flo hne)).2
    obtain ⟨γ, hmγ, hcovγ⟩ := hcof m hm_lt
    obtain ⟨h, ch, hlt⟩ := hcovγ F
    refine ⟨h, ⟨ch.1, fun p hp hpα => ?_, ch.2.2⟩, hlt⟩
    have hpm : p ≤ m := Finset.le_max' Flo p (Finset.mem_filter.mpr ⟨hp, hpα⟩)
    exact ch.2.1 p hp (hpm.trans_lt hmγ)

end ClosureLaws

/-! ### 4. Uniform `k`-fold iteration of `D = ω^ω + ω + 4` and limit `ω^(ω + 1)` -/

section OmegaPowOmegaSucc

private noncomputable abbrev A : O := (ω : O) ^ (ω : O)
private noncomputable abbrev D₀ : O := A + ω + 3
private noncomputable abbrev D : O := D₀ + 1

private lemma D_eq_add_four : D = A + ω + 4 := by
  simp only [D, D₀, add_assoc]
  norm_num

private lemma omega_add_four_lt_A : (ω : O) + 4 < A := by
  have h1 : (ω : O) < A := by
    simpa [Ordinal.opow_one] using
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono Ordinal.one_lt_omega0
  have h2 : (4 : O) < A :=
    (Ordinal.natCast_lt_omega0 4).trans h1
  exact Ordinal.isPrincipal_add_omega0_opow (ω : O) h1 h2

private lemma D_add_A_mul_succ (k : ℕ) :
    D + (A * ((k + 1 : ℕ) : O) + ω + 3) = A * ((k + 2 : ℕ) : O) + ω + 3 := by
  have h1 : ((ω : O) + 4) + A = A := by
    apply le_antisymm _ le_add_self
    refine le_of_forall_lt fun y hy => ?_
    by_cases hlt : y < (ω : O) + 4
    · exact hlt.trans omega_add_four_lt_A
    · have hge : (ω : O) + 4 ≤ y := not_lt.mp hlt
      have hsub_lt : y - ((ω : O) + 4) < A := sub_lt_of_ge_of_lt_add hge hy
      rw [← Ordinal.add_sub_cancel_of_le hge]
      exact Ordinal.isPrincipal_add_omega0_opow (ω : O) omega_add_four_lt_A hsub_lt
  have hmul_split : A * ((k + 1 : ℕ) : O) = A + A * (k : O) := by
    calc A * ((k + 1 : ℕ) : O)
        = A * ((1 + k : ℕ) : O) := by rw [Nat.add_comm]
      _ = A * ((1 : O) + (k : O)) := by rw [Nat.cast_add, Nat.cast_one]
      _ = A + A * (k : O) := by rw [mul_add, mul_one]
  have hmul_next : A + A * ((k + 1 : ℕ) : O) = A * ((k + 2 : ℕ) : O) := by
    calc A + A * ((k + 1 : ℕ) : O)
        = A * ((1 : O) + ((k + 1 : ℕ) : O)) := by rw [mul_add, mul_one]
      _ = A * ((1 + (k + 1) : ℕ) : O) := by simp [Nat.cast_add]
      _ = A * ((k + 2 : ℕ) : O) := by rw [show 1 + (k + 1) = k + 2 by omega]
  calc D + (A * ((k + 1 : ℕ) : O) + ω + 3)
      = (A + ((ω : O) + 4)) + (A + A * (k : O) + ω + 3) := by
        rw [D_eq_add_four, add_assoc A ω 4, hmul_split]
    _ = A + ((((ω : O) + 4) + A) + A * (k : O) + ω + 3) := by
        simp only [add_assoc]
    _ = A + (A + A * (k : O) + ω + 3) := by rw [h1]
    _ = (A + A * ((k + 1 : ℕ) : O)) + ω + 3 := by
        rw [hmul_split]; simp only [add_assoc]
    _ = A * ((k + 2 : ℕ) : O) + ω + 3 := by rw [hmul_next]

private lemma D_add_A_mul_succ_four (k : ℕ) :
    D + (A * ((k + 1 : ℕ) : O) + ω + 4) = A * ((k + 2 : ℕ) : O) + ω + 4 := by
  have h4 : (4 : O) = 3 + 1 := by norm_num
  rw [h4, ← add_assoc (A * ((k + 1 : ℕ) : O) + ω), ← add_assoc D, D_add_A_mul_succ k, add_assoc]

private lemma noCrossing_D : NoCrossing D := by
  rw [D_eq_add_four]
  exact noCrossing_omega_pow_omega_add_omega_four

private lemma pin_D : ∀ (F : Finset O) (g : O → O), omegaPowOmegaBlock ⊆ F →
    ImageCore.Copy (0 : O) F g → ∀ q ∈ F, D ≤ q → D ≤ g q := by
  intro F g hsub cg q hq hqge
  have h3 := (omega_pow_omega_add_three_le_copy_zero hsub cg).2.2
  have hlt : D₀ < g q :=
    h3.trans_lt (cg.1 D₀ (hsub (by simp [omegaPowOmegaBlock, D₀, A])) q hq
      ((lt_add_one D₀).trans_le hqge))
  rw [show D = Order.succ D₀ from (Order.succ_eq_add_one D₀).symm]
  exact Order.succ_le_of_lt hlt

/-- Finite pinning block for `ω^ω * (k + 1) + ω + 3`, obtained by `k`-fold shift of
`omegaPowOmegaBlock` along `D = ω^ω + ω + 4`. -/
noncomputable def iterBlock : ℕ → Finset O
  | 0 => omegaPowOmegaBlock
  | k + 1 => omegaPowOmegaBlock ∪ (iterBlock k).image (D + ·)

private lemma mem_iterBlock (k : ℕ) :
    A * ((k + 1 : ℕ) : O) + ω + 3 ∈ iterBlock k := by
  induction k with
  | zero =>
    simp [iterBlock, omegaPowOmegaBlock, A]
  | succ k ih =>
    rw [← D_add_A_mul_succ k]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ih)

/-- **Uniform `NoCrossing` at every finite multiple of `ω^ω`:**
for every `k : ℕ`, `NoCrossing (ω^ω * (k + 1) + ω + 4)`. -/
theorem noCrossing_omega_pow_omega_mul_add_four (k : ℕ) :
    NoCrossing (A * ((k + 1 : ℕ) : O) + ω + 4) := by
  induction k with
  | zero =>
    simpa [A] using noCrossing_omega_pow_omega_add_omega_four
  | succ k ih =>
    rw [← D_add_A_mul_succ_four k]
    exact noCrossing_add_of_succ noCrossing_D ih

/-- **Uniform `Copy 0`-pinning at every finite multiple of `ω^ω`:**
for every `k : ℕ`, every `Copy 0` of a finite set containing `iterBlock k` satisfies
`ω^ω * (k + 1) + ω + 3 ≤ g (ω^ω * (k + 1) + ω + 3)`. -/
theorem omega_pow_omega_mul_add_three_le_copy_zero (k : ℕ) :
    ∀ (F : Finset O) (g : O → O), iterBlock k ⊆ F →
      ImageCore.Copy (0 : O) F g →
      A * ((k + 1 : ℕ) : O) + ω + 3 ≤ g (A * ((k + 1 : ℕ) : O) + ω + 3) := by
  induction k with
  | zero =>
    intro F g hsub cg
    simpa [iterBlock, A] using (omega_pow_omega_add_three_le_copy_zero hsub cg).2.2
  | succ k ih =>
    intro F g hsub cg
    rw [← D_add_A_mul_succ k]
    exact pinningBlock_add_of_succ noCrossing_D pin_D ih (mem_iterBlock k) F g hsub cg

/-- **Unconditional ZFC lower bound for every `k : ℕ`:** `ω^ω * (k + 1) + ω + 3 < S_I`. -/
theorem omega_pow_omega_mul_add_three_lt_stageOneI (k : ℕ) :
    A * ((k + 1 : ℕ) : O) + ω + 3 < stageOneI := by
  have hcov0 : ImageCore.Covers (0 : O) stageOneI :=
    (ImageCore.next_spec ImageCore.reg_ordinal (by simp : (Set.Iio (0 : O)).Countable)).2.1
  obtain ⟨g, cg, hglt⟩ := hcov0 (iterBlock k)
  exact (omega_pow_omega_mul_add_three_le_copy_zero k _ _ (Finset.Subset.refl _) cg).trans_lt
    (hglt _ (mem_iterBlock k))

/-- **Unconditional ZFC lower bound for every `k : ℕ`:** `ω^ω * (k + 1) + ω + 4 ≤ S_I`. -/
theorem omega_pow_omega_mul_add_four_le_stageOneI (k : ℕ) :
    A * ((k + 1 : ℕ) : O) + ω + 4 ≤ stageOneI := by
  rw [show (4 : O) = 3 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one]
  exact Order.succ_le_of_lt (omega_pow_omega_mul_add_three_lt_stageOneI k)

/-- **Uniform Stage-1 Coverage for every `k : ℕ`:** `Covers (ω^ω * (k + 1) + ω + 4) S_I`. -/
theorem covers_omega_pow_omega_mul_add_four_stageOneI (k : ℕ) :
    ImageCore.Covers (A * ((k + 1 : ℕ) : O) + ω + 4) stageOneI := by
  refine covers_stageOneI_of_noCrossing_pinnedBlock
    (omega_pow_omega_mul_add_four_le_stageOneI k)
    (noCrossing_omega_pow_omega_mul_add_four k)
    (iterBlock k) ?_
  intro F g hsub cg q hq hqge
  have h3 := omega_pow_omega_mul_add_three_le_copy_zero k F g hsub cg
  have h34 : A * ((k + 1 : ℕ) : O) + ω + 3 < A * ((k + 1 : ℕ) : O) + ω + 4 :=
    add_lt_add_right (by norm_num : (3 : O) < 4) _
  have hlt : A * ((k + 1 : ℕ) : O) + ω + 3 < g q :=
    h3.trans_lt (cg.1 _ (hsub (mem_iterBlock k)) q hq (h34.trans_le hqge))
  rw [show (4 : O) = 3 + 1 by norm_num, ← add_assoc, ← Order.succ_eq_add_one]
  exact Order.succ_le_of_lt hlt

private lemma A_mul_omega_eq : A * (ω : O) = (ω : O) ^ ((ω : O) + 1) := by
  rw [Ordinal.opow_add, Ordinal.opow_one]

private lemma A_mul_succ_add_four_lt_pow_succ (k : ℕ) :
    A * ((k + 1 : ℕ) : O) + ω + 4 < (ω : O) ^ ((ω : O) + 1) := by
  rw [← A_mul_omega_eq]
  have h1 : A * ((k + 1 : ℕ) : O) + ω + 4 < A * ((k + 1 : ℕ) : O) + A := by
    rw [add_assoc]
    exact (add_lt_add_iff_left _).mpr omega_add_four_lt_A
  have h2 : A * ((k + 1 : ℕ) : O) + A = A * ((k + 2 : ℕ) : O) := by
    calc A * ((k + 1 : ℕ) : O) + A
        = A * (((k + 1 : ℕ) : O) + 1) := by rw [mul_add, mul_one]
      _ = A * (((k + 1) + 1 : ℕ) : O) := by simp [Nat.cast_add]
      _ = A * ((k + 2 : ℕ) : O) := by rw [show (k + 1) + 1 = k + 2 by omega]
  have h3 : A * ((k + 2 : ℕ) : O) < A * (ω : O) :=
    (Ordinal.isNormal_mul_right (Ordinal.opow_pos (ω : O) Ordinal.omega0_pos)).strictMono
      (Ordinal.natCast_lt_omega0 (k + 2))
  exact (h2 ▸ h1).trans h3

private lemma exists_iter_above_lt_omega_pow_omega_add_one {β : O}
    (hβ : β < (ω : O) ^ ((ω : O) + 1)) :
    ∃ k : ℕ, β < A * ((k + 1 : ℕ) : O) + ω + 4 := by
  rw [← A_mul_omega_eq] at hβ
  obtain ⟨c, hc_lt, hβc⟩ :=
    ((Ordinal.isNormal_mul_right (Ordinal.opow_pos (ω : O) Ordinal.omega0_pos)).lt_iff_exists_lt
      Ordinal.isSuccLimit_omega0).mp hβ
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hc_lt
  refine ⟨k, hβc.trans ?_⟩
  have hlt1 : A * (k : O) < A * ((k + 1 : ℕ) : O) :=
    (Ordinal.isNormal_mul_right (Ordinal.opow_pos (ω : O) Ordinal.omega0_pos)).strictMono
      (Nat.cast_lt.mpr (Nat.lt_succ_self k))
  exact hlt1.trans_le (le_self_add.trans le_self_add)

/-- **Limit `NoCrossing` at `ω^(ω + 1)` (unconditional in ZFC).** -/
theorem noCrossing_omega_pow_omega_add_one :
    NoCrossing ((ω : O) ^ ((ω : O) + 1)) := by
  refine noCrossing_of_cofinal fun β hβ => ?_
  obtain ⟨k, hk⟩ := exists_iter_above_lt_omega_pow_omega_add_one hβ
  exact ⟨A * ((k + 1 : ℕ) : O) + ω + 4, hk, (A_mul_succ_add_four_lt_pow_succ k).le,
    noCrossing_omega_pow_omega_mul_add_four k⟩

/-- **Unconditional ZFC lower bound:** `ω^(ω + 1) ≤ S_I`. -/
theorem omega_pow_omega_add_one_le_stageOneI :
    (ω : O) ^ ((ω : O) + 1) ≤ stageOneI := by
  by_contra hlt
  obtain ⟨k, hk⟩ := exists_iter_above_lt_omega_pow_omega_add_one (not_le.mp hlt)
  exact not_lt_of_ge (omega_pow_omega_mul_add_four_le_stageOneI k) hk

/-- **Stage-1 Coverage at `ω^(ω + 1)` (unconditional in ZFC):** `Covers (ω^(ω + 1)) S_I`. -/
theorem covers_omega_pow_omega_add_one_stageOneI :
    ImageCore.Covers ((ω : O) ^ ((ω : O) + 1)) stageOneI := by
  refine covers_stageOneI_of_cofinal fun β hβ => ?_
  obtain ⟨k, hk⟩ := exists_iter_above_lt_omega_pow_omega_add_one hβ
  exact ⟨A * ((k + 1 : ℕ) : O) + ω + 4, hk, covers_omega_pow_omega_mul_add_four_stageOneI k⟩

/-- **Stage-1 Constancy up to `ω^(ω + 1)`:** `ImageCore.next p = S_I` for all `p ≤ ω^(ω + 1)`. -/
theorem next_eq_stageOneI_of_le_omega_pow_omega_add_one {p : O}
    (hp : p ≤ (ω : O) ^ ((ω : O) + 1)) :
    ImageCore.next p = stageOneI := by
  have hle_p : p ≤ stageOneI := hp.trans omega_pow_omega_add_one_le_stageOneI
  have hcp : (Set.Iio p).Countable :=
    (ImageCore.next_spec ImageCore.reg_ordinal
      (by simp : (Set.Iio (0 : O)).Countable)).2.2.1.mono fun y hy =>
        lt_of_lt_of_le (Set.mem_Iio.mp hy) hle_p
  have h1 : ImageCore.next p ≤ stageOneI :=
    (ImageCore.next_spec ImageCore.reg_ordinal hcp).2.2.2 stageOneI hle_p
      (ImageCore.Covers.mono_left covers_omega_pow_omega_add_one_stageOneI hp)
  have h2 : stageOneI ≤ ImageCore.next p :=
    (ImageCore.next_spec ImageCore.reg_ordinal
      (by simp : (Set.Iio (0 : O)).Countable)).2.2.2 (ImageCore.next p)
      zero_le (ImageCore.Covers.mono_left (ImageCore.next_spec ImageCore.reg_ordinal hcp).2.1 zero_le)
  exact le_antisymm h1 h2

/-- **Sharpened Least Failing Successor-Threshold on `I`:** if `S_I < C_I` (i.e. `¬ Covers S_I S_I`),
then there is a threshold `q` with `ω^(ω + 1) ≤ q < S_I`, `Covers q S_I`, and `¬ Covers (q + 1) S_I`. -/
theorem exists_omega_pow_omega_add_one_le_failing_threshold_of_not_covers_stageOneI
    (hfail : ¬ ImageCore.Covers stageOneI stageOneI) :
    ∃ q : O, (ω : O) ^ ((ω : O) + 1) ≤ q ∧ q < stageOneI ∧
      ImageCore.Covers q stageOneI ∧ ¬ ImageCore.Covers (q + 1) stageOneI := by
  obtain ⟨q, _, hq_lt, hq_cov, hq_not⟩ :=
    exists_omega_pow_omega_add_four_le_failing_threshold_of_not_covers_stageOneI hfail
  have hle : (ω : O) ^ ((ω : O) + 1) ≤ q := by
    by_contra hlt
    have hsucc_le : q + 1 ≤ (ω : O) ^ ((ω : O) + 1) := by
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt (not_le.mp hlt)
    exact hq_not (ImageCore.Covers.mono_left covers_omega_pow_omega_add_one_stageOneI hsucc_le)
  exact ⟨q, hle, hq_lt, hq_cov, hq_not⟩

end OmegaPowOmegaSucc

/-! ### 5. `R1Calculator` kernel checks at `ω^ω · 2` and `ω^(ω + 1)` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oFour : ONote := ONote.oadd ONote.zero 4 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaAdd2 : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaAdd3 : ONote := ONote.oadd oOne 1 oThree
private def oOmegaAdd4 : ONote := ONote.oadd oOne 1 oFour
private def oOmegaPowOmegaMul2 : ONote := ONote.oadd oOmega 2 ONote.zero
private def oOmegaPowOmegaMul2AddOmegaAdd1 : ONote := ONote.oadd oOmega 2 oOmegaAdd1
private def oOmegaPowOmegaMul2AddOmegaAdd3 : ONote := ONote.oadd oOmega 2 oOmegaAdd3
private def oOmegaPowOmegaMul2AddOmegaAdd4 : ONote := ONote.oadd oOmega 2 oOmegaAdd4
private def oOmegaPowOmegaSucc : ONote := ONote.oadd oOmegaAdd1 1 ONote.zero
private def oOmegaPowOmegaSuccAddOmegaAdd1 : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd1
private def oOmegaPowOmegaSuccAddOmegaAdd2 : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd2
private def oOmegaPowOmegaSuccAddOmegaAdd3 : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd3

/-- Kernel-verified `R1Calculator` checks at `ω^ω · 2` and `ω^(ω + 1)`:
- pure `R₁` has `endpoint (ω^ω · 2) = ω^ω · 2 + ω + 1` (`intervalCheck` true at `+ω+1`,
  false at `+ω+3`, `+ω+4`), whereas by the `NoCrossing`-Shift Isomorphism Theorem,
  `SubtleOmega.Fact` shifts `[ω^ω, ω^ω + ω + 2, ω^ω + ω + 3]` across `D = ω^ω + ω + 4`
  to reach `ω^ω · 2 + ω + 3` and seals at `ω^ω · 2 + ω + 4`;
- pure `R₁` has `endpoint (ω^(ω + 1)) = ω^(ω + 1) + ω + 2` (`intervalCheck` true at `+ω+1`,
  `+ω+2`, false at `+ω+3`), reflecting the extra `+1` jump at `ω^(ω + 1)`. -/
theorem r1check_omegaPowOmegaMul2_and_omegaPowOmegaSucc :
    endpoint oOmegaPowOmegaMul2 = oOmegaPowOmegaMul2AddOmegaAdd1 ∧
    intervalCheck ⟨oOmegaPowOmegaMul2, by decide⟩ ⟨oOmegaPowOmegaMul2AddOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaMul2, by decide⟩ ⟨oOmegaPowOmegaMul2AddOmegaAdd3, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaPowOmegaMul2, by decide⟩ ⟨oOmegaPowOmegaMul2AddOmegaAdd4, by decide⟩ = false ∧
    endpoint oOmegaPowOmegaSucc = oOmegaPowOmegaSuccAddOmegaAdd2 ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccAddOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccAddOmegaAdd2, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccAddOmegaAdd3, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreNoCrossingShift

#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingShift.fact_map_add_iff_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingShift.noCrossing_add_of_succ
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingShift.pinningBlock_add_of_succ
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingShift.noCrossing_of_cofinal
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingShift.covers_stageOneI_of_cofinal
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingShift.noCrossing_omega_pow_omega_mul_add_four
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingShift.omega_pow_omega_mul_add_three_le_copy_zero
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingShift.omega_pow_omega_mul_add_three_lt_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingShift.omega_pow_omega_mul_add_four_le_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingShift.covers_omega_pow_omega_mul_add_four_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingShift.noCrossing_omega_pow_omega_add_one
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingShift.omega_pow_omega_add_one_le_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingShift.covers_omega_pow_omega_add_one_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingShift.next_eq_stageOneI_of_le_omega_pow_omega_add_one
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingShift.exists_omega_pow_omega_add_one_le_failing_threshold_of_not_covers_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingShift.r1check_omegaPowOmegaMul2_and_omegaPowOmegaSucc
