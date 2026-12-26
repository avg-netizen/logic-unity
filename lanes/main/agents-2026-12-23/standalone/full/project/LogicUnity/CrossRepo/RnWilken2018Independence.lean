-- Origin: logic-unity, module LogicUnity.CrossRepo.RnWilken2018Independence; 196 of 939 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.Tactic
import LogicUnity.CrossRepo.RnCarlson313

/-! # RnWilken2018Independence

12 of the 90 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnWilken2018Independence:
`coord_le_value`, `IsDescriptivePattern`, `packFinset`, `pattern_packFinset`, `coord_packFinset_eq`,
`exists_descriptivePattern_iff_lt_coreBound`.
-/

namespace LogicUnity.CrossRepo.RnWilken2018Independence

open Classical OriginalProblems.Patterns Ordinal Proofs.N61

open Alexander313.Carlson

open scoped Ordinal

private abbrev O := Ordinal.{0}

section CoveringMonotonicity

/-- Every coordinate of the isominimal realization of `c` is `≤ value c`. -/
theorem coord_le_value {c : ℕ} (hc : pattern 2 c) (i : Fin (size c)) :
    RnCarlson313.coord c i ≤ RnCarlson313.value c := by
  let tc : Fin (size c) := ⟨size c - 1, by have := hc.1; omega⟩
  change RnCarlson313.coord c i ≤ RnCarlson313.coord c tc
  exact (RnCarlson313.coord_covers hc).1.monotone
    (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))

end CoveringMonotonicity

section DescriptivePatterns

/-- `c` is a descriptive pattern for `α` (Wilken 2018, Corollary 4.9): `c` is a valid order-2
pattern whose unique isominimal realization contains `α`. -/
def IsDescriptivePattern (c : ℕ) (α : O) : Prop :=
  pattern 2 c ∧ ∃ i : Fin (size c), RnCarlson313.coord c i = α

private def packMask (S : Finset ℕ) : ℕ :=
  S.fold (· ||| ·) 0 (fun q => (2 : ℕ) ^ q)

private lemma testBit_packMask (S : Finset ℕ) (p : ℕ) :
    (packMask S).testBit p = decide (p ∈ S) := by
  induction S using Finset.induction_on with
  | empty => simp [packMask]
  | insert a s ha ih =>
    rw [packMask, Finset.fold_insert ha]
    change ((2 : ℕ) ^ a ||| packMask s).testBit p = decide (p ∈ insert a s)
    rw [Nat.testBit_or, Nat.testBit_two_pow, ih]
    by_cases hp : p = a
    · subst hp; simp
    · simp [hp, Ne.symm hp]

/-- Pack any finite ordinal set `U` into an original order-2 natural-number code. -/
noncomputable def packFinset (U : Finset O) : ℕ :=
  let m := U.card
  let e : Fin m ≃o U := U.orderIsoOfFin rfl
  let S₁ : Finset ℕ :=
    ((Finset.univ : Finset (Fin m × Fin m)).filter
      (fun ij => Alexander313.Carlson.R1 (e ij.1).1 (e ij.2).1)).image
      (fun ij => Nat.pair 1 (Nat.pair ij.1.val ij.2.val))
  let S₂ : Finset ℕ :=
    ((Finset.univ : Finset (Fin m × Fin m)).filter
      (fun ij => Alexander313.Carlson.R2 (e ij.1).1 (e ij.2).1)).image
      (fun ij => Nat.pair 2 (Nat.pair ij.1.val ij.2.val))
  Nat.pair m (packMask (S₁ ∪ S₂))

private lemma size_packFinset (U : Finset O) : size (packFinset U) = U.card := by
  simp [packFinset, size, Nat.unpair_pair]

private lemma rel_packFinset_one (U : Finset O) (i j : Fin U.card) :
    rel (packFinset U) 1 i.val j.val ↔
      Alexander313.Carlson.R1 (U.orderIsoOfFin rfl i).1 (U.orderIsoOfFin rfl j).1 := by
  simp only [packFinset, rel, Nat.one_ne_zero, ↓reduceIte, Nat.unpair_pair,
    testBit_packMask, decide_eq_true_eq, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨⟨a, b⟩, hab, heq⟩ | ⟨⟨a, b⟩, _, heq⟩)
    · have h1 := congrArg (fun t => t.unpair.2) heq
      simp only [Nat.unpair_pair] at h1
      have ha : a = i := Fin.ext (by simpa [Nat.unpair_pair] using congrArg (fun t => t.unpair.1) h1)
      have hb : b = j := Fin.ext (by simpa [Nat.unpair_pair] using congrArg (fun t => t.unpair.2) h1)
      subst ha; subst hb; exact hab
    · have h1 := congrArg (fun t => t.unpair.1) heq
      simp [Nat.unpair_pair] at h1
  · intro h
    exact Or.inl ⟨(i, j), h, rfl⟩

private lemma rel_packFinset_two (U : Finset O) (i j : Fin U.card) :
    rel (packFinset U) 2 i.val j.val ↔
      Alexander313.Carlson.R2 (U.orderIsoOfFin rfl i).1 (U.orderIsoOfFin rfl j).1 := by
  simp only [packFinset, rel, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.unpair_pair,
    testBit_packMask, decide_eq_true_eq, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨⟨a, b⟩, _, heq⟩ | ⟨⟨a, b⟩, hab, heq⟩)
    · have h1 := congrArg (fun t => t.unpair.1) heq
      simp [Nat.unpair_pair] at h1
    · have h1 := congrArg (fun t => t.unpair.2) heq
      simp only [Nat.unpair_pair] at h1
      have ha : a = i := Fin.ext (by simpa [Nat.unpair_pair] using congrArg (fun t => t.unpair.1) h1)
      have hb : b = j := Fin.ext (by simpa [Nat.unpair_pair] using congrArg (fun t => t.unpair.2) h1)
      subst ha; subst hb; exact hab
  · intro h
    exact Or.inr ⟨(i, j), h, rfl⟩

theorem pattern_packFinset {U : Finset O} (hU : U.Nonempty) :
    pattern 2 (packFinset U) := by
  refine ⟨by rw [size_packFinset]; exact hU.card_pos, ?_⟩
  intro k hk x hx y hy z hz
  rw [size_packFinset] at hx hy hz
  let i : Fin U.card := ⟨x, hx⟩
  let j : Fin U.card := ⟨y, hy⟩
  let l : Fin U.card := ⟨z, hz⟩
  let e := U.orderIsoOfFin rfl
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · refine ⟨(rel_packFinset_one U i i).mpr (R1_refl _),
      fun h => by
        have h1 := (rel_packFinset_one U i j).mp h
        simp only [rel, ↓reduceIte]
        exact Fin.le_def.mp (e.le_iff_le.mp (R1_le h1)),
      fun h1 h2 => (rel_packFinset_one U i l).mpr
        (R1_trans ((rel_packFinset_one U i j).mp h1) ((rel_packFinset_one U j l).mp h2)),
      fun hxy hyz h1 => by
        simp only [rel, ↓reduceIte] at hxy hyz
        exact (rel_packFinset_one U i j).mpr
          (R1_between ((rel_packFinset_one U i l).mp h1)
            (e.monotone (show i ≤ j from Fin.le_def.mpr hxy))
            (e.monotone (show j ≤ l from Fin.le_def.mpr hyz)))⟩
  · refine ⟨(rel_packFinset_two U i i).mpr (R2_refl _),
      fun h => (rel_packFinset_one U i j).mpr (R2_R1 ((rel_packFinset_two U i j).mp h)),
      fun h1 h2 => (rel_packFinset_two U i l).mpr
        (R2_trans ((rel_packFinset_two U i j).mp h1) ((rel_packFinset_two U j l).mp h2)),
      fun hxy hyz h2 => (rel_packFinset_two U i j).mpr
        (R2_respects_R1 ((rel_packFinset_two U i l).mp h2)
          (R1_le ((rel_packFinset_one U i j).mp hxy))
          ((rel_packFinset_one U j l).mp hyz))⟩

/-- For any isominimal finite ordinal set `U`, `RnCarlson313.coord (packFinset U)` enumerates `U`. -/
theorem coord_packFinset_eq {U : Finset O} (hU : U.Nonempty)
    (hIso : IsominimalOrdinalSet U) (i : Fin (size (packFinset U))) :
    RnCarlson313.coord (packFinset U) i =
      (U.orderIsoOfFin rfl (Fin.cast (size_packFinset U) i)).1 := by
  let c := packFinset U
  have hc : pattern 2 c := pattern_packFinset hU
  have hsz : size c = U.card := size_packFinset U
  let e : Fin (size c) ≃o U := (Fin.castOrderIso hsz).trans (U.orderIsoOfFin rfl)
  let f : Fin (size c) → O := fun j => (e j).1
  have hf_cov : covers RnCarlson313.rows 2 c f := by
    refine ⟨fun a b hab => e.strictMono hab, ?_⟩
    intro k hk a b hrel
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact e.monotone (show a ≤ b from hrel)
    · simpa [RnCarlson313.rows, f, e] using
        (rel_packFinset_one U (Fin.cast hsz a) (Fin.cast hsz b)).mp hrel
    · simpa [RnCarlson313.rows, f, e] using
        (rel_packFinset_two U (Fin.cast hsz a) (Fin.cast hsz b)).mp hrel
  have hle_all : ∀ j : Fin (size c), RnCarlson313.coord c j ≤ f j :=
    fun j => RnCarlson313.coord_le hc hf_cov j
  let g : O → O := fun x => if hx : x ∈ U then RnCarlson313.coord c (e.symm ⟨x, hx⟩) else 0
  have hg_apply (j : Fin (size c)) : g (f j) = RnCarlson313.coord c j := by
    simp only [g, f, (e j).2, ↓reduceDIte]
    rw [e.symm_apply_apply j]
  have hIsoG : Str.IsIso (Str.ofOrdinals U) (Str.ofOrdinals (U.image g)) g := by
    refine ⟨rfl, ?_, ?_⟩
    · intro x hx y hy hxy
      let ix := e.symm ⟨x, hx⟩
      let iy := e.symm ⟨y, hy⟩
      have hx' : f ix = x := by simp [f, ix]
      have hy' : f iy = y := by simp [f, iy]
      rw [← hx', ← hy', hg_apply, hg_apply]
      exact (RnCarlson313.coord_covers hc).1 (e.symm.strictMono hxy)
    · intro x hx y hy
      let ix := e.symm ⟨x, hx⟩
      let iy := e.symm ⟨y, hy⟩
      have hx' : f ix = x := by simp [f, ix]
      have hy' : f iy = y := by simp [f, iy]
      rw [← hx', ← hy', hg_apply, hg_apply]
      have h1 := RnCarlson313.exact_rows hc ix iy
      have hr1 : rel c 1 ix iy ↔ R1 (f ix) (f iy) := by
        simpa [f, e] using rel_packFinset_one U (Fin.cast hsz ix) (Fin.cast hsz iy)
      have hr2 : rel c 2 ix iy ↔ R2 (f ix) (f iy) := by
        simpa [f, e] using rel_packFinset_two U (Fin.cast hsz ix) (Fin.cast hsz iy)
      exact ⟨hr1.symm.trans h1.1, hr2.symm.trans h1.2⟩
  have hg_le : ∀ x ∈ U, g x ≤ x := by
    intro x hx
    let ix := e.symm ⟨x, hx⟩
    have hx' : f ix = x := by simp [f, ix]
    rw [← hx', hg_apply]
    exact hle_all ix
  have hTU : U.image g = U := hIso _ g hIsoG hg_le
  have hEq : Finset.univ.image (RnCarlson313.coord c) = U := by
    rw [← hTU]
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => ⟨f j, (e j).2, hj ▸ hg_apply j⟩,
      fun ⟨z, hz, hgz⟩ => ⟨e.symm ⟨z, hz⟩, by
        have := hg_apply (e.symm ⟨z, hz⟩)
        simp only [f, OrderIso.apply_symm_apply] at this
        exact this.symm.trans hgz⟩⟩
  have hbij : Function.Bijective
      (fun j : Fin (size c) => (⟨RnCarlson313.coord c j,
        hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ : U)) := by
    refine ⟨fun a b h => (RnCarlson313.coord_covers hc).1.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    rw [← hEq] at hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨j, rfl⟩
  let e₁ : Fin (size c) ≃o U :=
    ⟨Equiv.ofBijective _ hbij, (RnCarlson313.coord_covers hc).1.le_iff_le⟩
  have hiso₁ : e₁ = e := Subsingleton.elim _ _
  exact congrArg Subtype.val (congrFun (congrArg DFunLike.coe hiso₁) i)

/-- **Wilken 2018 Corollary 4.10 (`Core(R₂)` characterization):**
the union of all isominimal realizations of valid pure order-2 patterns (`RF₂`) is exactly
the initial segment `[0, coreBound)`. -/
theorem exists_descriptivePattern_iff_lt_coreBound (α : O) :
    (∃ c : ℕ, IsDescriptivePattern c α) ↔ α < coreBound := by
  constructor
  · rintro ⟨c, hc, i, rfl⟩
    exact (coord_le_value hc i).trans_lt (RnCarlson313.value_lt_coreBound c)
  · intro hα
    obtain ⟨U, hαU, hIso⟩ := (corePoint_iff_isominimal α).mp ((corePoint_iff_lt_coreBound α).mpr hα)
    have hU : U.Nonempty := ⟨α, hαU⟩
    let c := packFinset U
    have hsz : size c = U.card := size_packFinset U
    let i : Fin (size c) := Fin.cast hsz.symm ((U.orderIsoOfFin rfl).symm ⟨α, hαU⟩)
    refine ⟨c, pattern_packFinset hU, i, ?_⟩
    rw [coord_packFinset_eq hU hIso i]
    simp [i]

end DescriptivePatterns

end LogicUnity.CrossRepo.RnWilken2018Independence
