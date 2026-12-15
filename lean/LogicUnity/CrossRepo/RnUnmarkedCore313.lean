import LogicUnity.CrossRepo.RnSignedCore313
import LogicUnity.CrossRepo.RnHardWall
import LogicUnity.CrossRepo.RnSerialCalibrationShift

/-!
# Unmarked-Maxima Order Type vs. Carlson's Pointed Core

Let `unmarkedMaxima := RnCarlson313.value '' {c | pattern 2 c}` be the image of
unmarked least maxima on all valid pure order-two pattern codes, and let
`unmarkedOrderType` be its order type in `Ordinal.{0}`.

Main theorems proved here (zero `sorry`, standard axioms):
1. `mem_unmarkedMaxima_iff_carlsonHardWall` & `mem_unmarkedMaxima_iff_wilkenHardWall`:
   `H ∈ unmarkedMaxima ↔ H < coreBound ∧ HardWall RnWilken313.rows H`
   (equivalently `H < coreBound ∧ ∀ u ≤ H, ∀ y, H < y → ¬ Carlson.R1 u y`).
2. `unmarkedMaxima_cofinal_coreBound`: `unmarkedMaxima` is cofinal in `coreBound`.
3. `unmarkedMaxima_ssubset_core`: `unmarkedMaxima ⊂ Set.Iio coreBound` (strict subset).
4. `limit_hardWall_not_mem_unmarkedMaxima`: no strict limit of hard walls lies in `unmarkedMaxima`.
5. `add_lt_coreBound_of_hardWall` & `add_mem_unmarkedMaxima`:
   `H ∈ unmarkedMaxima → α < coreBound → H + α < coreBound`, and `unmarkedMaxima`
   is closed under ordinal addition.
6. `unmarkedMaxima_orderIso`, `unmarkedOrderType_le_coreBound`, and
   `unmarkedOrderType_add_indecomp`:
   `unmarkedMaxima ≃o Set.Iio unmarkedOrderType`, `unmarkedOrderType ≤ coreBound`,
   and `∀ γ < unmarkedOrderType, γ + unmarkedOrderType = unmarkedOrderType`.
-/

namespace LogicUnity.CrossRepo.RnUnmarkedCore313

open Classical OriginalProblems.Patterns Ordinal
open Alexander313.Carlson
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall shift_row hardWall_add)
open LogicUnity.CrossRepo.RnHardWall (hardWall_of_valueIs IsLimitOfHardWalls not_valueIs_of_limit_hardWalls)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-- The set of unmarked least maxima attained by valid pure order-two codes. -/
def unmarkedMaxima : Set O := RnCarlson313.value '' {c | pattern 2 c}

/-- Carlson-side hard wall predicate. -/
def CarlsonHardWall (H : O) : Prop :=
  ∀ u ≤ H, ∀ y, H < y → ¬ Alexander313.Carlson.R1 u y

private theorem wilken_coreAgreement : RnCarlson313.CoreAgreement RnWilken313.rows := by
  intro k hk x y _ hy
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact RnWilken313.presents_rows.1 x y
  · exact (RnCoreConverse313.agreement x y hy).1
  · exact (RnCoreConverse313.agreement x y hy).2

private theorem wilken_valueIs {c : ℕ} (hc : pattern 2 c) :
    valueIs RnWilken313.rows 2 c (RnCarlson313.value c) :=
  RnCarlson313.transfer wilken_coreAgreement hc

/-! ### 1. Bit-packing a finite ordinal set into an original order-two code -/

private def bitmask (S : Finset ℕ) : ℕ :=
  S.fold (· ||| ·) 0 (fun q => (2 : ℕ) ^ q)

private lemma testBit_bitmask (S : Finset ℕ) (p : ℕ) :
    (bitmask S).testBit p = decide (p ∈ S) := by
  induction S using Finset.induction_on with
  | empty => simp [bitmask]
  | insert a s ha ih =>
    rw [bitmask, Finset.fold_insert ha]
    change ((2 : ℕ) ^ a ||| bitmask s).testBit p = decide (p ∈ insert a s)
    rw [Nat.testBit_or, Nat.testBit_two_pow, ih]
    by_cases hp : p = a
    · subst hp; simp
    · simp [hp, Ne.symm hp]

/-- Encode a finite ordinal set `U` as an original `pattern 2` natural-number code
using Carlson's `R1, R2` on `U`. -/
noncomputable def encodeFinset (U : Finset O) : ℕ :=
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
  Nat.pair m (bitmask (S₁ ∪ S₂))

private lemma size_encodeFinset (U : Finset O) : size (encodeFinset U) = U.card := by
  simp [encodeFinset, size, Nat.unpair_pair]

private lemma rel_encodeFinset_one (U : Finset O) (i j : Fin U.card) :
    rel (encodeFinset U) 1 i.val j.val ↔
      Alexander313.Carlson.R1 (U.orderIsoOfFin rfl i).1 (U.orderIsoOfFin rfl j).1 := by
  simp only [encodeFinset, rel, Nat.one_ne_zero, ↓reduceIte, Nat.unpair_pair,
    testBit_bitmask, decide_eq_true_eq, Finset.mem_union, Finset.mem_image,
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

private lemma rel_encodeFinset_two (U : Finset O) (i j : Fin U.card) :
    rel (encodeFinset U) 2 i.val j.val ↔
      Alexander313.Carlson.R2 (U.orderIsoOfFin rfl i).1 (U.orderIsoOfFin rfl j).1 := by
  simp only [encodeFinset, rel, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.unpair_pair,
    testBit_bitmask, decide_eq_true_eq, Finset.mem_union, Finset.mem_image,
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

theorem pattern_encodeFinset {U : Finset O} (hU : U.Nonempty) :
    pattern 2 (encodeFinset U) := by
  refine ⟨by rw [size_encodeFinset]; exact hU.card_pos, ?_⟩
  intro k hk x hx y hy z hz
  rw [size_encodeFinset] at hx hy hz
  let i : Fin U.card := ⟨x, hx⟩
  let j : Fin U.card := ⟨y, hy⟩
  let l : Fin U.card := ⟨z, hz⟩
  let e := U.orderIsoOfFin rfl
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · refine ⟨(rel_encodeFinset_one U i i).mpr (R1_refl _),
      fun h => by
        have h1 := (rel_encodeFinset_one U i j).mp h
        simp only [rel, ↓reduceIte]
        exact Fin.le_def.mp (e.le_iff_le.mp (R1_le h1)),
      fun h1 h2 => (rel_encodeFinset_one U i l).mpr
        (R1_trans ((rel_encodeFinset_one U i j).mp h1) ((rel_encodeFinset_one U j l).mp h2)),
      fun hxy hyz h1 => by
        simp only [rel, ↓reduceIte] at hxy hyz
        exact (rel_encodeFinset_one U i j).mpr
          (R1_between ((rel_encodeFinset_one U i l).mp h1)
            (e.monotone (show i ≤ j from Fin.le_def.mpr hxy))
            (e.monotone (show j ≤ l from Fin.le_def.mpr hyz)))⟩
  · refine ⟨(rel_encodeFinset_two U i i).mpr (R2_refl _),
      fun h => (rel_encodeFinset_one U i j).mpr (R2_R1 ((rel_encodeFinset_two U i j).mp h)),
      fun h1 h2 => (rel_encodeFinset_two U i l).mpr
        (R2_trans ((rel_encodeFinset_two U i j).mp h1) ((rel_encodeFinset_two U j l).mp h2)),
      fun hxy hyz h2 => (rel_encodeFinset_two U i j).mpr
        (R2_respects_R1 ((rel_encodeFinset_two U i l).mp h2)
          (R1_le ((rel_encodeFinset_one U i j).mp hxy))
          ((rel_encodeFinset_one U j l).mp hyz))⟩

/-- Every coordinate of `encodeFinset U` for an isominimal `U` agrees with `U.orderIsoOfFin`. -/
private lemma coord_encodeFinset_eq {U : Finset O} (hU : U.Nonempty)
    (hIso : IsominimalOrdinalSet U) (i : Fin (size (encodeFinset U))) :
    RnCarlson313.coord (encodeFinset U) i =
      (U.orderIsoOfFin rfl (Fin.cast (size_encodeFinset U) i)).1 := by
  let c := encodeFinset U
  have hc : pattern 2 c := pattern_encodeFinset hU
  have hsz : size c = U.card := size_encodeFinset U
  let e : Fin (size c) ≃o U := (Fin.castOrderIso hsz).trans (U.orderIsoOfFin rfl)
  let f : Fin (size c) → O := fun j => (e j).1
  have hf_cov : covers RnCarlson313.rows 2 c f := by
    refine ⟨fun a b hab => e.strictMono hab, ?_⟩
    intro k hk a b hrel
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact e.monotone (show a ≤ b from hrel)
    · simpa [RnCarlson313.rows, f, e] using
        (rel_encodeFinset_one U (Fin.cast hsz a) (Fin.cast hsz b)).mp hrel
    · simpa [RnCarlson313.rows, f, e] using
        (rel_encodeFinset_two U (Fin.cast hsz a) (Fin.cast hsz b)).mp hrel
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
        simpa [f, e] using rel_encodeFinset_one U (Fin.cast hsz ix) (Fin.cast hsz iy)
      have hr2 : rel c 2 ix iy ↔ R2 (f ix) (f iy) := by
        simpa [f, e] using rel_encodeFinset_two U (Fin.cast hsz ix) (Fin.cast hsz iy)
      exact ⟨hr1.symm.trans h1.1, hr2.symm.trans h1.2⟩
  have hg_le : ∀ z ∈ U, g z ≤ z := by
    intro z hz
    let iz := e.symm ⟨z, hz⟩
    have hz' : f iz = z := by simp [f, iz]
    rw [← hz', hg_apply]
    exact RnCarlson313.coord_le hc hf_cov iz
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

/-- Any Carlson covering of an isominimal finite set `W` lies pointwise above `W`. -/
private lemma cov_ge_id {W : Finset O} (hW : W.Nonempty) (hIsoW : IsominimalOrdinalSet W)
    {k : Fin W.card → O} (hk_mono : StrictMono k)
    (hk1 : ∀ a b, R1 (W.orderIsoOfFin rfl a).1 (W.orderIsoOfFin rfl b).1 → R1 (k a) (k b))
    (hk2 : ∀ a b, R2 (W.orderIsoOfFin rfl a).1 (W.orderIsoOfFin rfl b).1 → R2 (k a) (k b))
    (a : Fin W.card) : (W.orderIsoOfFin rfl a).1 ≤ k a := by
  let c := encodeFinset W
  have hc : pattern 2 c := pattern_encodeFinset hW
  have hsz : size c = W.card := size_encodeFinset W
  have hk_cov : covers RnCarlson313.rows 2 c (fun i => k (Fin.cast hsz i)) := by
    refine ⟨fun x y hxy => hk_mono hxy, ?_⟩
    intro r hr x y hrel
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · exact hk_mono.monotone (show x ≤ y from hrel)
    · exact hk1 _ _ ((rel_encodeFinset_one W (Fin.cast hsz x) (Fin.cast hsz y)).mp hrel)
    · exact hk2 _ _ ((rel_encodeFinset_two W (Fin.cast hsz x) (Fin.cast hsz y)).mp hrel)
  let a' : Fin (size c) := Fin.cast hsz.symm a
  have hcoord := coord_encodeFinset_eq hW hIsoW a'
  have hle := RnCarlson313.coord_le hc hk_cov a'
  rw [hcoord] at hle
  simpa [a'] using hle

/-- For any nonempty isominimal finite set `U`, `encodeFinset U` has unmarked
least maximum equal to `U.max' hU`. -/
theorem value_encodeFinset_of_isominimal {U : Finset O} (hU : U.Nonempty)
    (hIso : IsominimalOrdinalSet U) :
    RnCarlson313.value (encodeFinset U) = U.max' hU := by
  let c := encodeFinset U
  have hc : pattern 2 c := pattern_encodeFinset hU
  have hsz : size c = U.card := size_encodeFinset U
  let e : Fin (size c) ≃o U := (Fin.castOrderIso hsz).trans (U.orderIsoOfFin rfl)
  let top : Fin (size c) := ⟨size c - 1, by have := hc.1; omega⟩
  have hval : RnCarlson313.value c = (e top).1 := coord_encodeFinset_eq hU hIso top
  rw [hval]
  apply le_antisymm
  · exact Finset.le_max' U (e top).1 (e top).2
  · obtain ⟨i, hi⟩ : ∃ i, (e i).1 = U.max' hU :=
      ⟨e.symm ⟨U.max' hU, Finset.max'_mem U hU⟩, by simp⟩
    rw [← hi]
    exact e.monotone (Fin.le_def.mpr (by dsimp [top]; omega))

/-! ### 2. `coreBound` is closed under `+ 1` -/

/-- `coreBound` is closed under successor: `α < coreBound → α + 1 < coreBound`. -/
theorem add_one_lt_coreBound {α : O} (hα : α < coreBound) : α + 1 < coreBound := by
  obtain ⟨U, hαU, hIso⟩ := (isominimal_core_iff_lt α).mpr hα
  let F := ordinalRationalRelabeling U
  let P₀ := (Str.ofOrdinals U).map F.toFun
  have e₀ : Str.IsIso (Str.ofOrdinals U) P₀ F.toFun := F.isIso (Finset.Subset.refl U)
  have hP₀ : P₀.IsPattern := e₀.isPattern (Str.ofOrdinals_isPattern U)
  have hP₀_ne : P₀.U.Nonempty := ⟨F.toFun α, e₀.mem hαU⟩
  let q : ℚ := P₀.U.max' hP₀_ne + 1
  have hq_gt : ∀ x ∈ P₀.U, x < q := fun x hx =>
    (Finset.le_max' P₀.U x hx).trans_lt (lt_add_one _)
  have hq_not_mem : q ∉ P₀.U := fun h => (hq_gt q h).false
  let P : Str ℚ :=
    ⟨insert q P₀.U,
      fun x y => (x = q ∧ y = q) ∨ (x ∈ P₀.U ∧ y ∈ P₀.U ∧ P₀.r₁ x y),
      fun x y => (x = q ∧ y = q) ∨ (x ∈ P₀.U ∧ y ∈ P₀.U ∧ P₀.r₂ x y)⟩
  have hP : P.IsPattern := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro x _ y _ (⟨hxq, hyq⟩ | ⟨hx, hy, h⟩)
      · rw [hxq, hyq]
      · exact hP₀.le₁ x hx y hy h
    · rintro x _ y _ (⟨hxq, hyq⟩ | ⟨hx, hy, h⟩)
      · exact Or.inl ⟨hxq, hyq⟩
      · exact Or.inr ⟨hx, hy, hP₀.sub₂ x hx y hy h⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx₀
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨hx₀, hx₀, hP₀.refl₁ x hx₀⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx₀
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨hx₀, hx₀, hP₀.refl₂ x hx₀⟩
    · rintro x _ y _ z _ (⟨hxq, _⟩ | ⟨hx, hy, h1⟩) (⟨_, hzq⟩ | ⟨hy', hz, h2⟩)
      · exact Or.inl ⟨hxq, hzq⟩
      · exact absurd hy' (by rwa [← ‹y = q›] at hq_not_mem)
      · exact absurd hy (by rwa [← ‹y = q›] at hq_not_mem)
      · exact Or.inr ⟨hx, hz, hP₀.trans₁ x hx y hy z hz h1 h2⟩
    · rintro x _ y _ z _ (⟨hxq, _⟩ | ⟨hx, hy, h1⟩) (⟨_, hzq⟩ | ⟨hy', hz, h2⟩)
      · exact Or.inl ⟨hxq, hzq⟩
      · exact absurd hy' (by rwa [← ‹y = q›] at hq_not_mem)
      · exact absurd hy (by rwa [← ‹y = q›] at hq_not_mem)
      · exact Or.inr ⟨hx, hz, hP₀.trans₂ x hx y hy z hz h1 h2⟩
    · rintro x _ y hy z _ hxy hyz (⟨hxq, hzq⟩ | ⟨hx, hz, h1⟩)
      · rw [hxq] at hxy; rw [hzq] at hyz
        exact Or.inl ⟨hxq, le_antisymm hyz hxy⟩
      · have hy₀ : y ∈ P₀.U := (Finset.mem_insert.mp hy).resolve_left fun h => by
          rw [h] at hyz; exact (hq_gt z hz).not_ge hyz
        exact Or.inr ⟨hx, hy₀, hP₀.convex₁ x hx y hy₀ z hz hxy hyz h1⟩
    · rintro x _ y _ z _ hxy hyz (⟨hxq, _⟩ | ⟨hx, hz, h2⟩) (⟨hyq, _⟩ | ⟨hy', hz', h1⟩)
      · exact Or.inl ⟨hxq, hyq⟩
      · exact absurd hz' (by rwa [← ‹z = q›] at hq_not_mem)
      · exact absurd hz (by rwa [← ‹z = q›] at hq_not_mem)
      · exact Or.inr ⟨hx, hy', hP₀.respect₂ x hx y hy' z hz hxy hyz h2 h1⟩
  obtain ⟨h, eh, hcore, _⟩ := exists_minimal_copy_in_core P hP
  let eU := U.orderIsoOfFin rfl
  let k : Fin U.card → O := fun i => h (F.toFun (eU i).1)
  have hk_mono : StrictMono k := fun a b hab =>
    eh.2.1 _ (Finset.mem_insert_of_mem (e₀.mem (eU a).2)) _
      (Finset.mem_insert_of_mem (e₀.mem (eU b).2)) (e₀.2.1 _ (eU a).2 _ (eU b).2 (eU.strictMono hab))
  have hk1 : ∀ a b, R1 (eU a).1 (eU b).1 → R1 (k a) (k b) := fun a b h1 =>
    (eh.2.2 _ (Finset.mem_insert_of_mem (e₀.mem (eU a).2)) _
      (Finset.mem_insert_of_mem (e₀.mem (eU b).2))).1.mp
      (Or.inr ⟨e₀.mem (eU a).2, e₀.mem (eU b).2, (e₀.2.2 _ (eU a).2 _ (eU b).2).1.mp h1⟩)
  have hk2 : ∀ a b, R2 (eU a).1 (eU b).1 → R2 (k a) (k b) := fun a b h2 =>
    (eh.2.2 _ (Finset.mem_insert_of_mem (e₀.mem (eU a).2)) _
      (Finset.mem_insert_of_mem (e₀.mem (eU b).2))).2.mp
      (Or.inr ⟨e₀.mem (eU a).2, e₀.mem (eU b).2, (e₀.2.2 _ (eU a).2 _ (eU b).2).2.mp h2⟩)
  let iα := eU.symm ⟨α, hαU⟩
  have hα_le : α ≤ h (F.toFun α) := by
    have heq : (eU iα).1 = α := congrArg Subtype.val (eU.apply_symm_apply ⟨α, hαU⟩)
    have hle := cov_ge_id ⟨α, hαU⟩ hIso hk_mono hk1 hk2 iα
    change (eU iα).1 ≤ h (F.toFun (eU iα).1) at hle
    rwa [heq] at hle
  have hlt : h (F.toFun α) < h q :=
    eh.2.1 _ (Finset.mem_insert_of_mem (e₀.mem hαU)) _ (Finset.mem_insert_self q P₀.U)
      (hq_gt _ (e₀.mem hαU))
  exact (Order.succ_le_of_lt (hα_le.trans_lt hlt)).trans_lt (hcore q (Finset.mem_insert_self q P₀.U))

/-! ### 3. Exact characterization of `unmarkedMaxima` as hard walls below `coreBound` -/

/-- Cutting an isominimal finite set at a Carlson hard wall preserves isominimality. -/
theorem isominimal_filter_le_of_hardWall {U : Finset O} (hIso : IsominimalOrdinalSet U)
    {H : O} (hH : CarlsonHardWall H) :
    IsominimalOrdinalSet (U.filter (· ≤ H)) := by
  intro T f ef hfle
  let g : O → O := fun z => if z ≤ H then f z else z
  let T' : Finset O := U.image g
  have hgle : ∀ z ∈ U, g z ≤ z := by
    intro z hz
    by_cases h : z ≤ H
    · simp only [g, h, ↓reduceIte]
      exact hfle z (Finset.mem_filter.mpr ⟨hz, h⟩)
    · simp only [g, h, ↓reduceIte, le_rfl]
  have heg : Str.IsIso (Str.ofOrdinals U) (Str.ofOrdinals T') g := by
    refine ⟨rfl, ?_, ?_⟩
    · intro x hx y hy hxy
      by_cases hxH : x ≤ H <;> by_cases hyH : y ≤ H
      · simp only [g, hxH, hyH, ↓reduceIte]
        exact ef.2.1 x (Finset.mem_filter.mpr ⟨hx, hxH⟩) y (Finset.mem_filter.mpr ⟨hy, hyH⟩) hxy
      · simp only [g, hxH, hyH, ↓reduceIte]
        exact (hfle x (Finset.mem_filter.mpr ⟨hx, hxH⟩)).trans_lt (hxH.trans_lt (lt_of_not_ge hyH))
      · exact absurd (hyH.trans_lt (lt_of_not_ge hxH)) hxy.not_gt
      · simp only [g, hxH, hyH, ↓reduceIte]
        exact hxy
    · intro x hx y hy
      by_cases hxH : x ≤ H <;> by_cases hyH : y ≤ H
      · simp only [g, hxH, hyH, ↓reduceIte]
        exact ef.2.2 x (Finset.mem_filter.mpr ⟨hx, hxH⟩) y (Finset.mem_filter.mpr ⟨hy, hyH⟩)
      · have hHy : H < y := lt_of_not_ge hyH
        have hgxH : g x ≤ H := by
          simp only [g, hxH, ↓reduceIte]
          exact (hfle x (Finset.mem_filter.mpr ⟨hx, hxH⟩)).trans hxH
        have hgy : g y = y := by simp [g, hyH]
        rw [hgy]
        exact ⟨iff_of_false (hH x hxH y hHy) (hH (g x) hgxH y hHy),
          iff_of_false (fun h => hH x hxH y hHy (R2_R1 h))
            (fun h => hH (g x) hgxH y hHy (R2_R1 h))⟩
      · have hHx : H < x := lt_of_not_ge hxH
        have hgyH : g y ≤ H := by
          simp only [g, hyH, ↓reduceIte]
          exact (hfle y (Finset.mem_filter.mpr ⟨hy, hyH⟩)).trans hyH
        have hgx : g x = x := by simp [g, hxH]
        rw [hgx]
        exact ⟨iff_of_false (fun h => (hyH.trans_lt hHx).not_ge (R1_le h))
            (fun h => (hgyH.trans_lt hHx).not_ge (R1_le h)),
          iff_of_false (fun h => (hyH.trans_lt hHx).not_ge (R1_le (R2_R1 h)))
            (fun h => (hgyH.trans_lt hHx).not_ge (R1_le (R2_R1 h)))⟩
      · simp only [g, hxH, hyH, ↓reduceIte]
        exact ⟨Iff.rfl, Iff.rfl⟩
  have hT'U : T' = U := hIso T' g heg hgle
  have hT_eq : T = (U.filter (· ≤ H)).image f := ef.1.symm
  ext y
  constructor
  · intro hy
    rw [hT_eq] at hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hzU, hzH⟩ := Finset.mem_filter.mp hz
    have hfzU : f z ∈ U := by
      rw [← hT'U]
      exact Finset.mem_image.mpr ⟨z, hzU, by simp [g, hzH]⟩
    exact Finset.mem_filter.mpr ⟨hfzU, (hfle z hz).trans hzH⟩
  · intro hy
    obtain ⟨hyU, hyH⟩ := Finset.mem_filter.mp hy
    rw [← hT'U] at hyU
    obtain ⟨z, hzU, hgz⟩ := Finset.mem_image.mp hyU
    by_cases hzH : z ≤ H
    · simp only [g, hzH, ↓reduceIte] at hgz
      rw [hT_eq]
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzU, hzH⟩, hgz⟩
    · simp only [g, hzH, ↓reduceIte] at hgz
      subst hgz
      exact absurd hyH hzH

/-- Below `coreBound`, `CarlsonHardWall` and `HardWall RnWilken313.rows` coincide. -/
theorem carlsonHardWall_iff_wilken {H : O} (hH : H < coreBound) :
    CarlsonHardWall H ↔ HardWall RnWilken313.rows H := by
  constructor
  · intro hC u hu y hy hW
    have hsucc_lt : H + 1 < coreBound := add_one_lt_coreBound hH
    have h1z : RnWilken313.rows 1 u (H + 1) :=
      Proofs.N61.rowOne_between RnWilken313.presents_rows (by decide)
        (hu.trans (le_of_lt (lt_add_one H))) (Order.succ_le_of_lt hy) hW
    exact hC u hu (H + 1) (lt_add_one H)
      ((RnCoreConverse313.agreement u (H + 1) hsucc_lt).1.mp h1z)
  · intro hW u hu y hy hC
    have hy_lt : y < coreBound := core_lt_of_R1 (hu.trans_lt hH) hC
    exact hW u hu y hy ((RnCoreConverse313.agreement u y hy_lt).1.mpr hC)

/-- **Exact characterization (Carlson side)**: `unmarkedMaxima` consists precisely of
Carlson hard walls strictly below `coreBound`. -/
theorem mem_unmarkedMaxima_iff_carlsonHardWall {H : O} :
    H ∈ unmarkedMaxima ↔ H < coreBound ∧ CarlsonHardWall H := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hlt : RnCarlson313.value c < coreBound := RnCarlson313.value_lt_coreBound c
    have hHW : HardWall RnWilken313.rows (RnCarlson313.value c) :=
      hardWall_of_valueIs RnWilken313.presents_rows (by decide) (fun _ _ hk => hk) hc
        (wilken_valueIs hc)
    exact ⟨hlt, (carlsonHardWall_iff_wilken hlt).mpr hHW⟩
  · rintro ⟨hHlt, hHC⟩
    obtain ⟨U, hHU, hIso⟩ := (isominimal_core_iff_lt H).mpr hHlt
    let Ule := U.filter (· ≤ H)
    have hUle_ne : Ule.Nonempty := ⟨H, Finset.mem_filter.mpr ⟨hHU, le_rfl⟩⟩
    have hIso_le : IsominimalOrdinalSet Ule := isominimal_filter_le_of_hardWall hIso hHC
    have hmax : Ule.max' hUle_ne = H := by
      apply le_antisymm
      · exact (Finset.mem_filter.mp (Finset.max'_mem Ule hUle_ne)).2
      · exact Finset.le_max' Ule H (Finset.mem_filter.mpr ⟨hHU, le_rfl⟩)
    refine ⟨encodeFinset Ule, pattern_encodeFinset hUle_ne, ?_⟩
    rw [value_encodeFinset_of_isominimal hUle_ne hIso_le, hmax]

/-- **Exact characterization (Wilken side)**: `unmarkedMaxima` consists precisely of
Wilken hard walls strictly below `coreBound`. -/
theorem mem_unmarkedMaxima_iff_wilkenHardWall {H : O} :
    H ∈ unmarkedMaxima ↔ H < coreBound ∧ HardWall RnWilken313.rows H := by
  rw [mem_unmarkedMaxima_iff_carlsonHardWall]
  exact and_congr_right fun hlt => carlsonHardWall_iff_wilken hlt

/-! ### 4. Cofinality, strict inclusion, and limit exclusion -/

/-- `unmarkedMaxima` is cofinal in `coreBound`. -/
theorem unmarkedMaxima_cofinal_coreBound {α : O} (hα : α < coreBound) :
    ∃ H ∈ unmarkedMaxima, α ≤ H := by
  obtain ⟨U, hαU, hIso⟩ := (isominimal_core_iff_lt α).mpr hα
  have hU : U.Nonempty := ⟨α, hαU⟩
  refine ⟨U.max' hU, ⟨encodeFinset U, pattern_encodeFinset hU,
    value_encodeFinset_of_isominimal hU hIso⟩, Finset.le_max' U α hαU⟩

/-- No strict limit of hard walls lies in `unmarkedMaxima`. -/
theorem limit_hardWall_not_mem_unmarkedMaxima {σ : O}
    (hlim : IsLimitOfHardWalls RnWilken313.rows σ) : σ ∉ unmarkedMaxima := by
  rintro ⟨c, hc, rfl⟩
  exact not_valueIs_of_limit_hardWalls RnWilken313.presents_rows (by decide)
    (fun _ _ hk => hk) hlim hc (wilken_valueIs hc)

/-- `unmarkedMaxima` is a strict subset of `Set.Iio coreBound`. -/
theorem unmarkedMaxima_ssubset_core : unmarkedMaxima ⊂ Set.Iio coreBound := by
  refine ⟨fun H hH => (mem_unmarkedMaxima_iff_carlsonHardWall.mp hH).1, ?_⟩
  intro hsub
  let P : Str ℚ := ⟨{0, 1}, fun x y => x ≤ y, fun x y => x = y⟩
  have hP : P.IsPattern := by
    refine ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => le_of_eq h, fun _ _ => le_rfl,
      fun _ _ => rfl, fun _ _ _ _ _ _ h1 h2 => h1.trans h2,
      fun _ _ _ _ _ _ h1 h2 => h1.trans h2, fun _ _ _ _ _ _ hxy _ _ => hxy,
      fun _ _ _ _ _ _ hxy hyz h2 _ => by
        change _ = _ at h2; subst h2; exact le_antisymm hxy hyz⟩
  obtain ⟨h, eh, hcore, _⟩ := exists_minimal_copy_in_core P hP
  have h0_mem : (0 : ℚ) ∈ P.U := by simp [P]
  have h1_mem : (1 : ℚ) ∈ P.U := by simp [P]
  have hlt : h 0 < h 1 := eh.2.1 0 h0_mem 1 h1_mem (by norm_num)
  have hr1 : R1 (h 0) (h 1) := (eh.2.2 0 h0_mem 1 h1_mem).1.mp (by norm_num)
  have h0_core : h 0 ∈ Set.Iio coreBound := hcore 0 h0_mem
  have h0_hw : CarlsonHardWall (h 0) :=
    (mem_unmarkedMaxima_iff_carlsonHardWall.mp (hsub h0_core)).2
  exact h0_hw (h 0) le_rfl (h 1) hlt hr1

/-! ### 5. Hard-wall shift closure -/

/-- Shifting any core ordinal by a hard wall stays inside `coreBound`. -/
theorem add_lt_coreBound_of_hardWall {H α : O} (hH : H ∈ unmarkedMaxima) (hα : α < coreBound) :
    H + α < coreBound := by
  have hHlt : H < coreBound := (mem_unmarkedMaxima_iff_wilkenHardWall.mp hH).1
  have hHW : HardWall RnWilken313.rows H := (mem_unmarkedMaxima_iff_wilkenHardWall.mp hH).2
  have hHC : CarlsonHardWall H := (mem_unmarkedMaxima_iff_carlsonHardWall.mp hH).2
  obtain ⟨U₀, hHU₀, hIsoU₀⟩ := (isominimal_core_iff_lt H).mpr hHlt
  let U := U₀.filter (· ≤ H)
  have hHU : H ∈ U := Finset.mem_filter.mpr ⟨hHU₀, le_rfl⟩
  have hIsoU : IsominimalOrdinalSet U := isominimal_filter_le_of_hardWall hIsoU₀ hHC
  obtain ⟨V, hαV, hIsoV⟩ := (isominimal_core_iff_lt α).mpr hα
  let m := U.card
  let n := V.card
  let eU : Fin m ≃o U := U.orderIsoOfFin rfl
  let eV : Fin n ≃o V := V.orderIsoOfFin rfl
  let slotU (i : Fin m) : ℚ := (i.val : ℚ)
  let slotV (j : Fin n) : ℚ := ((m + j.val : ℕ) : ℚ)
  let P_U : Finset ℚ := Finset.univ.image slotU
  let P_V : Finset ℚ := Finset.univ.image slotV
  have hUV_lt : ∀ i : Fin m, ∀ j : Fin n, slotU i < slotV j := fun i j => by
    simp only [slotU, slotV]; exact_mod_cast (show i.val < m + j.val by omega)
  let P : Str ℚ :=
    ⟨P_U ∪ P_V,
      fun x y => (∃ i₁ i₂ : Fin m, x = slotU i₁ ∧ y = slotU i₂ ∧ R1 (eU i₁).1 (eU i₂).1) ∨
                 (∃ j₁ j₂ : Fin n, x = slotV j₁ ∧ y = slotV j₂ ∧ R1 (eV j₁).1 (eV j₂).1),
      fun x y => (∃ i₁ i₂ : Fin m, x = slotU i₁ ∧ y = slotU i₂ ∧ R2 (eU i₁).1 (eU i₂).1) ∨
                 (∃ j₁ j₂ : Fin n, x = slotV j₁ ∧ y = slotV j₂ ∧ R2 (eV j₁).1 (eV j₂).1)⟩
  have hU_inj : Function.Injective slotU := fun a b h =>
    Fin.ext (by simpa [slotU] using h)
  have hV_inj : Function.Injective slotV := fun a b h =>
    Fin.ext (by
      simp only [slotV] at h
      have : (m + a.val : ℕ) = m + b.val := by exact_mod_cast h
      omega)
  have hV_le_iff : ∀ a b : Fin n, slotV a ≤ slotV b → a ≤ b := fun a b h => by
    simp only [slotV] at h
    have : (m + a.val : ℕ) ≤ m + b.val := by exact_mod_cast h
    exact Fin.le_def.mpr (by omega)
  have hUV_ne : ∀ i j, slotU i ≠ slotV j := fun i j => (hUV_lt i j).ne
  have hP : P.IsPattern := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro x _ y _ (⟨i₁, i₂, rfl, rfl, h1⟩ | ⟨j₁, j₂, rfl, rfl, h1⟩)
      · exact Nat.cast_le.mpr (Fin.le_def.mp (eU.le_iff_le.mp (R1_le h1)))
      · exact Nat.cast_le.mpr (Nat.add_le_add_left (Fin.le_def.mp (eV.le_iff_le.mp (R1_le h1))) m)
    · rintro x _ y _ (⟨i₁, i₂, rfl, rfl, h2⟩ | ⟨j₁, j₂, rfl, rfl, h2⟩)
      · exact Or.inl ⟨i₁, i₂, rfl, rfl, R2_R1 h2⟩
      · exact Or.inr ⟨j₁, j₂, rfl, rfl, R2_R1 h2⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hxU | hxV
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxU
        exact Or.inl ⟨i, i, rfl, rfl, R1_refl _⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxV
        exact Or.inr ⟨j, j, rfl, rfl, R1_refl _⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hxU | hxV
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxU
        exact Or.inl ⟨i, i, rfl, rfl, R2_refl _⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxV
        exact Or.inr ⟨j, j, rfl, rfl, R2_refl _⟩
    · rintro x _ y _ z _ (⟨i₁, i₂, rfl, rfl, h1⟩ | ⟨j₁, j₂, rfl, rfl, h1⟩)
        (⟨i₂', i₃, heq, rfl, h2⟩ | ⟨j₂', j₃, heq, rfl, h2⟩)
      · cases hU_inj heq; exact Or.inl ⟨i₁, i₃, rfl, rfl, R1_trans h1 h2⟩
      · exact absurd heq (hUV_ne i₂ j₂')
      · exact absurd heq.symm (hUV_ne i₂' j₂)
      · cases hV_inj heq; exact Or.inr ⟨j₁, j₃, rfl, rfl, R1_trans h1 h2⟩
    · rintro x _ y _ z _ (⟨i₁, i₂, rfl, rfl, h1⟩ | ⟨j₁, j₂, rfl, rfl, h1⟩)
        (⟨i₂', i₃, heq, rfl, h2⟩ | ⟨j₂', j₃, heq, rfl, h2⟩)
      · cases hU_inj heq; exact Or.inl ⟨i₁, i₃, rfl, rfl, R2_trans h1 h2⟩
      · exact absurd heq (hUV_ne i₂ j₂')
      · exact absurd heq.symm (hUV_ne i₂' j₂)
      · cases hV_inj heq; exact Or.inr ⟨j₁, j₃, rfl, rfl, R2_trans h1 h2⟩
    · rintro x _ y hy z _ hxy hyz (⟨i₁, i₃, rfl, rfl, h1⟩ | ⟨j₁, j₃, rfl, rfl, h1⟩)
      · rcases Finset.mem_union.mp hy with hyU | hyV
        · obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hyU
          have h12 : i₁ ≤ i₂ := Fin.le_def.mpr (Nat.cast_le.mp hxy)
          have h23 : i₂ ≤ i₃ := Fin.le_def.mpr (Nat.cast_le.mp hyz)
          exact Or.inl ⟨i₁, i₂, rfl, rfl, R1_between h1 (eU.monotone h12) (eU.monotone h23)⟩
        · obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hyV
          exact absurd hyz (hUV_lt i₃ j₂).not_ge
      · rcases Finset.mem_union.mp hy with hyU | hyV
        · obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hyU
          exact absurd hxy (hUV_lt i₂ j₁).not_ge
        · obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hyV
          exact Or.inr ⟨j₁, j₂, rfl, rfl,
            R1_between h1 (eV.monotone (hV_le_iff j₁ j₂ hxy)) (eV.monotone (hV_le_iff j₂ j₃ hyz))⟩
    · rintro x _ y _ z _ hxy hyz (⟨i₁, i₃, rfl, rfl, h2⟩ | ⟨j₁, j₃, rfl, rfl, h2⟩)
        (⟨i₂, i₃', rfl, heq, h1⟩ | ⟨j₂, j₃', rfl, heq, h1⟩)
      · cases hU_inj heq
        have h12 : i₁ ≤ i₂ := Fin.le_def.mpr (Nat.cast_le.mp hxy)
        exact Or.inl ⟨i₁, i₂, rfl, rfl, R2_respects_R1 h2 (eU.monotone h12) h1⟩
      · exact absurd heq (hUV_ne i₃ j₃')
      · exact absurd heq.symm (hUV_ne i₃' j₃)
      · cases hV_inj heq
        exact Or.inr ⟨j₁, j₂, rfl, rfl, R2_respects_R1 h2 (eV.monotone (hV_le_iff j₁ j₂ hxy)) h1⟩
  obtain ⟨h, eh, hcore, _⟩ := exists_minimal_copy_in_core P hP
  let iH : Fin m := eU.symm ⟨H, hHU⟩
  have hU_mem (i : Fin m) : slotU i ∈ P.U :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hH_le : H ≤ h (slotU iH) := by
    have := cov_ge_id ⟨H, hHU⟩ hIsoU
      (fun a b hab => eh.2.1 _ (hU_mem a) _ (hU_mem b) (Nat.cast_lt.mpr hab))
      (fun a b h1 => (eh.2.2 _ (hU_mem a) _ (hU_mem b)).1.mp (Or.inl ⟨a, b, rfl, rfl, h1⟩))
      (fun a b h2 => (eh.2.2 _ (hU_mem a) _ (hU_mem b)).2.mp (Or.inl ⟨a, b, rfl, rfl, h2⟩))
      iH
    simpa [iH, eU] using this
  have hV_mem (j : Fin n) : slotV j ∈ P.U :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hV_gt_H (j : Fin n) : H < h (slotV j) :=
    hH_le.trans_lt (eh.2.1 _ (hU_mem iH) _ (hV_mem j) (hUV_lt iH j))
  let kV (j : Fin n) : O := h (slotV j) - H
  have hkV_add (j : Fin n) : H + kV j = h (slotV j) :=
    Ordinal.add_sub_cancel_of_le (hV_gt_H j).le
  have hkV_lt_core (j : Fin n) : kV j < coreBound :=
    (Ordinal.sub_le_self (h (slotV j)) H).trans_lt (hcore _ (hV_mem j))
  have hkV_mono : StrictMono kV := by
    intro a b hab
    have hlt : H + kV a < H + kV b := by
      rw [hkV_add, hkV_add]
      exact eh.2.1 _ (hV_mem a) _ (hV_mem b) (by
        simp only [slotV]; exact_mod_cast Nat.add_lt_add_left hab m)
    exact (add_lt_add_iff_left H).mp hlt
  have hkV_r1 : ∀ a b, R1 (eV a).1 (eV b).1 → R1 (kV a) (kV b) := by
    intro a b h1
    have hC : R1 (h (slotV a)) (h (slotV b)) :=
      (eh.2.2 _ (hV_mem a) _ (hV_mem b)).1.mp (Or.inr ⟨a, b, rfl, rfl, h1⟩)
    have hW : RnWilken313.rows 1 (H + kV a) (H + kV b) := by
      rw [hkV_add, hkV_add]
      exact (RnCoreConverse313.agreement _ _ (hcore _ (hV_mem b))).1.mpr hC
    have hle : kV a ≤ kV b := hkV_mono.monotone (eV.le_iff_le.mp (R1_le h1))
    have hW' : RnWilken313.rows 1 (kV a) (kV b) :=
      (shift_row RnWilken313.presents_rows hHW (Or.inl rfl) hle).mp hW
    exact (RnCoreConverse313.agreement _ _ (hkV_lt_core b)).1.mp hW'
  have hkV_r2 : ∀ a b, R2 (eV a).1 (eV b).1 → R2 (kV a) (kV b) := by
    intro a b h2
    have hC : R2 (h (slotV a)) (h (slotV b)) :=
      (eh.2.2 _ (hV_mem a) _ (hV_mem b)).2.mp (Or.inr ⟨a, b, rfl, rfl, h2⟩)
    have hW : RnWilken313.rows 2 (H + kV a) (H + kV b) := by
      rw [hkV_add, hkV_add]
      exact (RnCoreConverse313.agreement _ _ (hcore _ (hV_mem b))).2.mpr hC
    have hle : kV a ≤ kV b := hkV_mono.monotone (eV.le_iff_le.mp (R1_le (R2_R1 h2)))
    have hW' : RnWilken313.rows 2 (kV a) (kV b) :=
      (shift_row RnWilken313.presents_rows hHW (Or.inr rfl) hle).mp hW
    exact (RnCoreConverse313.agreement _ _ (hkV_lt_core b)).2.mp hW'
  let jα : Fin n := eV.symm ⟨α, hαV⟩
  have hα_le : α ≤ kV jα := by
    simpa [jα, eV] using cov_ge_id ⟨α, hαV⟩ hIsoV hkV_mono hkV_r1 hkV_r2 jα
  calc H + α ≤ H + kV jα := (add_le_add_iff_left H).mpr hα_le
    _ = h (slotV jα) := hkV_add jα
    _ < coreBound := hcore _ (hV_mem jα)

/-- `unmarkedMaxima` is closed under ordinal addition. -/
theorem add_mem_unmarkedMaxima {H₁ H₂ : O}
    (h₁ : H₁ ∈ unmarkedMaxima) (h₂ : H₂ ∈ unmarkedMaxima) :
    H₁ + H₂ ∈ unmarkedMaxima := by
  rw [mem_unmarkedMaxima_iff_wilkenHardWall] at h₁ h₂ ⊢
  exact ⟨add_lt_coreBound_of_hardWall (mem_unmarkedMaxima_iff_wilkenHardWall.mpr h₁) h₂.1,
    hardWall_add RnWilken313.presents_rows h₁.2 h₂.2⟩

/-! ### 6. Order type of `unmarkedMaxima` in `Ordinal.{0}` -/

/-- Pull `unmarkedMaxima` back to a `Type 0` subset of `coreBound.ToType`. -/
private noncomputable def coreSmallIso : Set.Iio coreBound ≃o coreBound.ToType :=
  Ordinal.ToType.mk

private def unmarkedSmall : Set coreBound.ToType :=
  {x | (coreSmallIso.symm x).1 ∈ unmarkedMaxima}

private noncomputable def unmarkedSmallIso : unmarkedMaxima ≃o unmarkedSmall :=
  { toFun := fun x => ⟨coreSmallIso ⟨x.1, (mem_unmarkedMaxima_iff_carlsonHardWall.mp x.2).1⟩, by
      show (coreSmallIso.symm (coreSmallIso ⟨x.1, _⟩)).1 ∈ unmarkedMaxima
      rw [OrderIso.symm_apply_apply]; exact x.2⟩
    invFun := fun y => ⟨(coreSmallIso.symm y.1).1, y.2⟩
    left_inv := fun x => Subtype.ext (by
      change (coreSmallIso.symm (coreSmallIso ⟨x.1, _⟩)).1 = x.1
      rw [OrderIso.symm_apply_apply])
    right_inv := fun y => Subtype.ext (by
      change coreSmallIso ⟨(coreSmallIso.symm y.1).1, _⟩ = y.1
      exact coreSmallIso.apply_symm_apply y.1)
    map_rel_iff' := fun {a b} => by
      change coreSmallIso ⟨a.1, _⟩ ≤ coreSmallIso ⟨b.1, _⟩ ↔ a ≤ b
      rw [coreSmallIso.le_iff_le]
      rfl }

/-- The exact order type of `unmarkedMaxima` as an `Ordinal.{0}`. -/
noncomputable def unmarkedOrderType : O :=
  Ordinal.type ((· < ·) : unmarkedSmall → unmarkedSmall → Prop)

/-- `unmarkedMaxima` is order-isomorphic to `Set.Iio unmarkedOrderType`. -/
noncomputable def unmarkedMaxima_orderIso : unmarkedMaxima ≃o Set.Iio unmarkedOrderType :=
  unmarkedSmallIso.trans
    (OrderIso.ofRelIsoLT (Ordinal.enum ((· < ·) : unmarkedSmall → unmarkedSmall → Prop))).symm

/-- `unmarkedOrderType ≤ coreBound`. -/
theorem unmarkedOrderType_le_coreBound : unmarkedOrderType ≤ coreBound := by
  have hEmbed : ((· < ·) : unmarkedSmall → unmarkedSmall → Prop) ↪r
      ((· < ·) : coreBound.ToType → coreBound.ToType → Prop) :=
    ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
  calc unmarkedOrderType
      ≤ Ordinal.type ((· < ·) : coreBound.ToType → coreBound.ToType → Prop) :=
        hEmbed.ordinal_type_le
    _ = coreBound := Ordinal.type_toType coreBound

/-- **Additive indecomposability of `unmarkedOrderType`**:
`∀ γ < unmarkedOrderType, γ + unmarkedOrderType = unmarkedOrderType`. -/
theorem unmarkedOrderType_add_indecomp {γ : O} (hγ : γ < unmarkedOrderType) :
    γ + unmarkedOrderType = unmarkedOrderType := by
  apply le_antisymm
  · let e : Set.Iio unmarkedOrderType ≃o unmarkedMaxima := unmarkedMaxima_orderIso.symm
    let eγ : γ.ToType ≃o Set.Iio γ := (Ordinal.ToType.mk : Set.Iio γ ≃o γ.ToType).symm
    let H : unmarkedMaxima := e ⟨γ, hγ⟩
    let f : γ.ToType ⊕ unmarkedSmall → unmarkedSmall
      | Sum.inl a => unmarkedSmallIso (e ⟨(eγ a).1, Set.mem_Iio.mpr ((Set.mem_Iio.mp (eγ a).2).trans hγ)⟩)
      | Sum.inr b => unmarkedSmallIso ⟨H.1 + (unmarkedSmallIso.symm b).1,
          add_mem_unmarkedMaxima H.2 (unmarkedSmallIso.symm b).2⟩
    have hf_mono : ∀ x y, Sum.Lex (· < ·) (· < ·) x y → f x < f y := by
      rintro (a₁ | b₁) (a₂ | b₂) h
      · cases h with
        | inl hlt =>
          exact unmarkedSmallIso.strictMono (e.strictMono (eγ.strictMono hlt))
      · change unmarkedSmallIso (e ⟨(eγ a₁).1, _⟩) < unmarkedSmallIso ⟨H.1 + _, _⟩
        apply unmarkedSmallIso.strictMono
        change (e ⟨(eγ a₁).1, Set.mem_Iio.mpr ((Set.mem_Iio.mp (eγ a₁).2).trans hγ)⟩).1 <
          H.1 + (unmarkedSmallIso.symm b₂).1
        have hlt : (e ⟨(eγ a₁).1, Set.mem_Iio.mpr ((Set.mem_Iio.mp (eγ a₁).2).trans hγ)⟩).1 < H.1 :=
          e.strictMono (show (⟨(eγ a₁).1, Set.mem_Iio.mpr ((Set.mem_Iio.mp (eγ a₁).2).trans hγ)⟩ :
            Set.Iio unmarkedOrderType) < ⟨γ, hγ⟩ from Set.mem_Iio.mp (eγ a₁).2)
        exact hlt.trans_le le_self_add
      · cases h
      · cases h with
        | inr hlt =>
          apply unmarkedSmallIso.strictMono
          change H.1 + (unmarkedSmallIso.symm b₁).1 < H.1 + (unmarkedSmallIso.symm b₂).1
          exact (add_lt_add_iff_left H.1).mpr (unmarkedSmallIso.symm.strictMono hlt)
    have hf_emb : (Sum.Lex ((· < ·) : γ.ToType → γ.ToType → Prop)
        ((· < ·) : unmarkedSmall → unmarkedSmall → Prop)) ↪r
        ((· < ·) : unmarkedSmall → unmarkedSmall → Prop) :=
      ⟨⟨f, fun x y hxy => by
        rcases lt_trichotomy_of_lex x y with hlt | rfl | hgt
        · exact absurd (hf_mono x y hlt) (by rw [hxy]; exact lt_irrefl _)
        · rfl
        · exact absurd (hf_mono y x hgt) (by rw [hxy]; exact lt_irrefl _)⟩,
      fun {x y} => ⟨fun h => by
        by_contra hnot
        rcases lt_trichotomy_of_lex x y with hlt | rfl | hgt
        · exact hnot hlt
        · exact lt_irrefl _ h
        · exact (hf_mono y x hgt).asymm h, hf_mono x y⟩⟩
    have htype : γ + unmarkedOrderType =
        Ordinal.type (Sum.Lex ((· < ·) : γ.ToType → γ.ToType → Prop)
          ((· < ·) : unmarkedSmall → unmarkedSmall → Prop)) := by
      rw [Ordinal.type_sum_lex, Ordinal.type_toType γ]
      rfl
    rw [htype]
    exact hf_emb.ordinal_type_le
  · exact le_add_self
where
  lt_trichotomy_of_lex {α β : Type} [LinearOrder α] [LinearOrder β] (x y : α ⊕ β) :
      Sum.Lex (· < ·) (· < ·) x y ∨ x = y ∨ Sum.Lex (· < ·) (· < ·) y x := by
    cases x with
    | inl a =>
      cases y with
      | inl a' =>
        rcases lt_trichotomy a a' with h | rfl | h
        · exact Or.inl (Sum.Lex.inl h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Sum.Lex.inl h))
      | inr b => exact Or.inl (Sum.Lex.sep a b)
    | inr b =>
      cases y with
      | inl a => exact Or.inr (Or.inr (Sum.Lex.sep a b))
      | inr b' =>
        rcases lt_trichotomy b b' with h | rfl | h
        · exact Or.inl (Sum.Lex.inr h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Sum.Lex.inr h))

#print axioms mem_unmarkedMaxima_iff_carlsonHardWall
#print axioms mem_unmarkedMaxima_iff_wilkenHardWall
#print axioms unmarkedMaxima_cofinal_coreBound
#print axioms unmarkedMaxima_ssubset_core
#print axioms limit_hardWall_not_mem_unmarkedMaxima
#print axioms add_lt_coreBound_of_hardWall
#print axioms add_mem_unmarkedMaxima
#print axioms unmarkedOrderType_le_coreBound
#print axioms unmarkedOrderType_add_indecomp

end LogicUnity.CrossRepo.RnUnmarkedCore313