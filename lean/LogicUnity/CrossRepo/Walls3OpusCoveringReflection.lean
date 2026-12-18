import LogicUnity.CrossRepo.Walls3IsominimalCore

/-!
# WALLS3: the relative wall-witness argument on the pure side, and where it stops

`RelativeWallWitness.relWitnessed_wall` (A-R1590) shows that every bounded wall of Carlson's
relative rows is *witnessed*: a finite set with greatest element the wall has no covering that
moves the wall down.  This module carries that argument to the pure rows
`presents (· ≤ n) false rows`, for every `n ≥ 1`.

1. **Witnessed = canonical value (no definitional gap).**  `TopMinimal rows n U H`: `H` is the
   greatest element of the finite set `U` and every `R_n`-covering of `U` (order and rows
   `1..n` preserved one way) sends `H` to something `≥ H`.
   `mem_canonicalRange_iff_witnessed`: `H ∈ canonicalRange n ↔ ∃ U, TopMinimal rows n U H`.
   The pure code value `valueIs` is itself defined by coverings, so no isomorphic or signed
   least copy is needed.

2. **The witness argument, pure version (`coverReflects_of_cofinal_posMin`).**  If the
   canonical values are cofinal below `δ > 0` and none lies in `[δ, b)`, then every finite
   `X < δ`, `Y ⊆ [δ, b)` has a covering of `X ∪ Y` that fixes `X` and sends `Y` below `δ`
   (`CoverReflects rows n δ b`).  Proof: put a witness `V` of a value `W` between `X` and `δ`
   under `Y`, take a covering of `V ∪ Y` with least top; that top is a value, hence `< δ`;
   the copy of `V` stays `≥ W` by minimality of `W`, so the copy of `Y` lies in `(W, δ)`;
   the hard wall `W` separates `X` from both `Y` and its copy, so the identity on `X` glues.

3. **Where it stops.**  The relative proof ends by contradicting `¬ K ≤₁ W + 1` with a covering,
   which is legitimate there because Carlson's relative `≤₁` is characterized by coverings
   (`DotAnswerCoreWall.rel1_spec`).  Pure `rows 1` is `Σ₁`-elementarity: refuting it needs a
   *signed* configuration, and a covering copy carries only the positive part.
   `CoverRowOneN n` is the missing pure statement: at every limit `δ` of canonical values below
   `coreBoundN n`, covering reflection up to `b` gives `rows 1 δ b`.
   **`hardWallConverseN_iff_coverRowOneN`: `HardWallConverseN n ↔ CoverRowOneN n` for every
   `n ≥ 1`.**  So the route proves `HardWallConverseN n` exactly when the covering
   characterization of pure row one holds at limits of values; at `n = 1, 2` it does
   (`coverRowOneN_one`, `coverRowOneN_two`), and at `n = 3` it is the open content of WALLS3.
   `not_hardWallConverseN_iff`: a counterexample to `HardWallConverseN n` is the same thing as a
   limit `δ` of values and a hard wall `H ≥ δ` below the core such that `[δ, H]` reflects below
   `δ` by coverings but `rows 1 δ (H + 1)` fails.
   `coverReflects_of_rowOne` gives the other direction at limits of values, so
   `coverRowOneN_iff`: `CoverRowOneN n` says that there `rows 1 δ b ↔ CoverReflects δ b`.

4. **The least counterexample (`leastNonPosWall_root_shape`).**  At a least non-value hard wall
   `H`, the supremum `δ` of the values below `H` is `≤₁`-minimal, `H` is its greatest reach, the
   values (hence `≤₁`-minimal translation points) are cofinal below `δ`, and `[δ, H]` reflects
   below `δ` by coverings.  Every hypothesis of the relative argument holds there except the
   covering refutation of `δ ≤₁ H + 1`, which cannot exist.
-/

namespace LogicUnity.CrossRepo.Walls3OpusCoveringReflection

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion DotWallsPositiveCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.Walls3IsominimalCore (IsCoveringN max_mem_posMinSet_of_topMinimal)
open scoped Ordinal

private abbrev O := Ordinal.{0}

variable {rows : Rows} {n : ℕ}

/-! ### Basic facts -/

theorem hardWall_not_rowsK (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) {H u y : O}
    (hH : HardWall rows H) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hu : u ≤ H) (hy : H < y) :
    ¬ rows k u y := fun h =>
  hH u hu y hy (presented_row_down hR (show 1 ≤ n from hn) hkn hk1 h)

theorem posMin_hardWall (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) {W : O}
    (hW : W ∈ PosMinSet rows n) : HardWall rows W :=
  signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n hW)

private theorem sup_lt_of_forall {s : Finset O} {δ : O} (hδ0 : 0 < δ) (hs : ∀ x ∈ s, x < δ) :
    s.sup id < δ :=
  (Finset.sup_lt_iff (by rw [Ordinal.bot_eq_zero]; exact hδ0)).2 hs

theorem covering_comp {U : Finset O} {f g : O → O} (hf : IsCoveringN rows n U f)
    (hg : IsCoveringN rows n (U.image f) g) : IsCoveringN rows n U (g ∘ f) :=
  ⟨fun x hx y hy h => hg.1 _ (Finset.mem_image_of_mem f hx) _ (Finset.mem_image_of_mem f hy)
      (hf.1 x hx y hy h),
    fun x hx y hy k hk1 hkn h => hg.2 _ (Finset.mem_image_of_mem f hx) _
      (Finset.mem_image_of_mem f hy) k hk1 hkn (hf.2 x hx y hy k hk1 hkn h)⟩

theorem isCoveringN_id (U : Finset O) : IsCoveringN rows n U id :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩

/-! ### 1. Witnessed walls are exactly the canonical values -/

/-- `H` is *witnessed* by the finite set `U`: `H` is the greatest element of `U` and no
`R_n`-covering of `U` moves `H` down.  (The pure form of `RelativeWallWitness.RelWitnessed`.) -/
def TopMinimal (rows : Rows) (n : ℕ) (U : Finset O) (H : O) : Prop :=
  H ∈ U ∧ (∀ x ∈ U, x ≤ H) ∧ ∀ f : O → O, IsCoveringN rows n U f → H ≤ f H

theorem topMinimal_of_posMin {H : O} (hH : H ∈ PosMinSet rows n) :
    ∃ U : Finset O, TopMinimal rows n U H := by
  obtain ⟨m, D, ⟨w, hsat, hlast⟩, hmin⟩ := hH
  have hmem : ∀ i, w i ∈ Finset.univ.image w := fun i =>
    Finset.mem_image_of_mem w (Finset.mem_univ i)
  refine ⟨Finset.univ.image w, ?_, ?_, ?_⟩
  · rw [← hlast]
    exact hmem _
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rw [← hlast]
    exact hsat.1.monotone (Fin.le_last i)
  · intro f hf
    have hs : SatPos rows n m D (f ∘ w) := by
      refine ⟨fun i j hij => hf.1 _ (hmem i) _ (hmem j) (hsat.1 hij), fun i j r hr => ?_⟩
      have hr' := r.isLt
      exact hf.2 _ (hmem i) _ (hmem j) (r.val + 1) (by omega) (by omega) (hsat.2 i j r hr)
    have h := hmin _ hs
    simp only [Function.comp, hlast] at h
    exact h

theorem posMin_of_topMinimal {U : Finset O} {H : O} (h : TopMinimal rows n U H) :
    H ∈ PosMinSet rows n := by
  have hU : U.Nonempty := ⟨H, h.1⟩
  have hmax : U.max' hU = H :=
    le_antisymm (Finset.max'_le U hU H h.2.1) (Finset.le_max' U H h.1)
  have key := max_mem_posMinSet_of_topMinimal (rows := rows) (n := n) hU
    (by rw [hmax]; exact h.2.2)
  rwa [hmax] at key

/-- **Witnessed = positive minimum.** -/
theorem posMin_iff_witnessed {H : O} :
    H ∈ PosMinSet rows n ↔ ∃ U : Finset O, TopMinimal rows n U H :=
  ⟨topMinimal_of_posMin, fun ⟨_, h⟩ => posMin_of_topMinimal h⟩

/-- **Witnessed = canonical value of a code**, in every pure presentation, for every `n ≥ 1`.
The pure code value is defined by coverings, so a covering-minimal finite witness is exactly a
code; no isomorphic (signed) least copy enters. -/
theorem mem_canonicalRange_iff_witnessed (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H : O} : H ∈ canonicalRange n ↔ ∃ U : Finset O, TopMinimal rows n U H := by
  rw [← posMinSet_eq_canonicalRange hn hR]
  exact posMin_iff_witnessed

/-! ### 2. Covering reflection from cofinal values (the witness argument) -/

/-- Covering reflection of `[δ, b)` below `δ`: every finite `X < δ` and `Y ⊆ [δ, b)` have an
`R_n`-covering of `X ∪ Y` fixing `X` and sending `Y` below `δ`.  This is the right-hand side of
Carlson's relative characterization `rel1_spec`, read in the pure rows. -/
def CoverReflects (rows : Rows) (n : ℕ) (δ b : O) : Prop :=
  ∀ X Y : Finset O, (∀ x ∈ X, x < δ) → (∀ y ∈ Y, δ ≤ y ∧ y < b) →
    ∃ f : O → O, IsCoveringN rows n (X ∪ Y) f ∧ (∀ x ∈ X, f x = x) ∧ (∀ y ∈ Y, f y < δ)

/-- **The pure witness argument.**  If the positive minima (= canonical values) are cofinal
below `δ > 0` and none lies in `[δ, b)`, then `[δ, b)` reflects below `δ` by coverings. -/
theorem coverReflects_of_cofinal_posMin (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {δ b : O} (hδ0 : 0 < δ)
    (hcof : ∀ β < δ, ∃ W ∈ PosMinSet rows n, β < W ∧ W < δ)
    (hno : ∀ W ∈ PosMinSet rows n, W < b → W < δ) :
    CoverReflects rows n δ b := by
  intro X Y hX hY
  obtain ⟨W, hWP, hβW, hWδ⟩ := hcof _ (sup_lt_of_forall hδ0 hX)
  have hWwall : HardWall rows W := posMin_hardWall hR hn hWP
  have hXW : ∀ x ∈ X, x < W := fun x hx => (Finset.le_sup (f := id) hx).trans_lt hβW
  rcases Finset.eq_empty_or_nonempty Y with rfl | hYne
  · refine ⟨id, isCoveringN_id _, fun _ _ => rfl, fun y hy => ?_⟩
    simp at hy
  obtain ⟨V, hWV, hVle, hVmin⟩ := topMinimal_of_posMin hWP
  let Z : Finset O := V ∪ Y
  let M : O := Y.max' hYne
  have hMY : M ∈ Y := Finset.max'_mem Y hYne
  have hMZ : M ∈ Z := Finset.mem_union_right V hMY
  have hWlt : ∀ y ∈ Y, W < y := fun y hy => hWδ.trans_le (hY y hy).1
  have hleM : ∀ z ∈ Z, z ≤ M := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · exact (hVle z hz).trans (hWlt M hMY).le
    · exact Finset.le_max' Y z hz
  -- the least top of a covering of `V ∪ Y`
  let T : Set O := {t | ∃ f : O → O, IsCoveringN rows n Z f ∧ f M = t}
  have hTne : T.Nonempty := ⟨M, id, isCoveringN_id Z, rfl⟩
  obtain ⟨f₀, hf₀, hf₀M⟩ := csInf_mem hTne
  replace hf₀ : IsCoveringN rows n Z f₀ := hf₀
  have hTle : ∀ f : O → O, IsCoveringN rows n Z f → sInf T ≤ f M := fun f hf =>
    csInf_le (OrderBot.bddBelow T) ⟨f, hf, rfl⟩
  -- the least top is a positive minimum
  have hy₀P : sInf T ∈ PosMinSet rows n := by
    refine posMin_of_topMinimal (U := Z.image f₀) ⟨?_, ?_, ?_⟩
    · rw [← hf₀M]
      exact Finset.mem_image_of_mem f₀ hMZ
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      rw [← hf₀M]
      exact (hf₀.le_iff hx hMZ).2 (hleM x hx)
    · intro g hg
      have h := hTle _ (covering_comp hf₀ hg)
      rw [Function.comp_apply, hf₀M] at h
      exact h
  have hy₀b : sInf T < b := (hTle id (isCoveringN_id Z)).trans_lt (hY M hMY).2
  have hy₀δ : sInf T < δ := hno _ hy₀P hy₀b
  -- the copy of `Y` lies in `(W, δ)`
  have hWf : W ≤ f₀ W := hVmin f₀ (hf₀.mono Finset.subset_union_left)
  have hWZ : W ∈ Z := Finset.mem_union_left Y hWV
  have hYZ : ∀ y ∈ Y, y ∈ Z := fun y hy => Finset.mem_union_right V hy
  have hfY_gt : ∀ y ∈ Y, W < f₀ y := fun y hy =>
    hWf.trans_lt (hf₀.1 W hWZ y (hYZ y hy) (hWlt y hy))
  have hfY_lt : ∀ y ∈ Y, f₀ y < δ := fun y hy =>
    (lt_of_le_of_lt ((hf₀.le_iff (hYZ y hy) hMZ).2 (Finset.le_max' Y y hy)) (hf₀M ▸ hy₀δ))
  -- glue the identity on `X`
  let f : O → O := fun z => if z < δ then z else f₀ z
  have hfX : ∀ x ∈ X, f x = x := fun x hx => if_pos (hX x hx)
  have hfYe : ∀ y ∈ Y, f y = f₀ y := fun y hy => if_neg (not_lt.2 (hY y hy).1)
  refine ⟨f, ⟨?_, ?_⟩, hfX, fun y hy => (hfYe y hy).symm ▸ hfY_lt y hy⟩
  · intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · rw [hfX x hx, hfX y hy]; exact hxy
    · rw [hfX x hx, hfYe y hy]; exact (hXW x hx).trans (hfY_gt y hy)
    · exact absurd hxy (not_lt.2 ((hX y hy).le.trans (hY x hx).1))
    · rw [hfYe x hx, hfYe y hy]; exact hf₀.1 x (hYZ x hx) y (hYZ y hy) hxy
  · intro x hx y hy k hk1 hkn hr
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · rw [hfX x hx, hfX y hy]; exact hr
    · exact absurd hr (hardWall_not_rowsK hR hn hWwall hk1 hkn (hXW x hx).le (hWlt y hy))
    · exact absurd (presented_row_le hR (show k ≤ n from hkn) hr)
        (not_le.2 ((hX y hy).trans_le (hY x hx).1))
    · rw [hfYe x hx, hfYe y hy]; exact hf₀.2 x (hYZ x hx) y (hYZ y hy) k hk1 hkn hr

/-! ### 3. Covering reflection gives row one when the hard walls up to `b` are values -/

/-- If every hard wall below `b` is a positive minimum and the positive minima are cofinal below
`δ`, then covering reflection of `[δ, b)` gives `rows 1 δ b`. -/
theorem rowOne_of_coverReflects (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {δ b : O} (hδ0 : 0 < δ) (hδb : δ ≤ b)
    (hpos : ∀ H < b, HardWall rows H → H ∈ PosMinSet rows n)
    (hcof : ∀ β < δ, ∃ W ∈ PosMinSet rows n, β < W ∧ W < δ)
    (hcr : CoverReflects rows n δ b) : rows 1 δ b := by
  refine reflect_of_cofinal_signedMin hR hn hδ0 hδb ?_ ?_
  · intro β hβ
    obtain ⟨W, hW, h1, h2⟩ := hcof β hβ
    exact ⟨W, posMinSet_subset_signedMinSet rows n hW, h1, h2⟩
  · intro W hWS hWb
    by_contra hge
    push Not at hge
    have hWP : W ∈ PosMinSet rows n := hpos W hWb (signedMinSet_subset_hardWall hR hn hWS)
    obtain ⟨U, hWU, hUle, hUmin⟩ := topMinimal_of_posMin hWP
    obtain ⟨f, hf, -, hfY⟩ := hcr (U.filter (· < δ)) (U.filter (δ ≤ ·))
      (fun x hx => (Finset.mem_filter.1 hx).2)
      (fun y hy => ⟨(Finset.mem_filter.1 hy).2, ((hUle y (Finset.mem_filter.1 hy).1)).trans_lt hWb⟩)
    have hU : U.filter (· < δ) ∪ U.filter (δ ≤ ·) = U := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      · intro h
        rcases lt_or_ge z δ with hz | hz
        · exact Or.inl ⟨h, hz⟩
        · exact Or.inr ⟨h, hz⟩
    rw [hU] at hf
    have h1 : W ≤ f W := hUmin f hf
    have h2 : f W < δ := hfY W (Finset.mem_filter.2 ⟨hWU, hge⟩)
    exact (h2.trans_le hge).not_ge h1

/-! ### 4. A non-value hard wall produces covering reflection without row one -/

/-- If `H` is a hard wall that is not a positive minimum, then `δ = sup` of the values below `H`
is a positive limit of values with `δ ≤ H`, no value lies in `[δ, H]`, and `[δ, H]` reflects
below `δ` by coverings, while `rows 1 δ (H + 1)` fails because `H` is a hard wall. -/
theorem exists_coverReflects_of_not_posMin (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {H : O} (hH : HardWall rows H) (hnot : H ∉ PosMinSet rows n) :
    ∃ δ : O, 0 < δ ∧ δ ≤ H ∧ (∀ β < δ, ∃ W ∈ PosMinSet rows n, β < W ∧ W < δ) ∧
      (∀ W ∈ PosMinSet rows n, W < H + 1 → W < δ) ∧ CoverReflects rows n δ (H + 1) ∧
      ¬ rows 1 δ (H + 1) := by
  have hP := posMinSet_eq_canonicalRange hn hR
  let S : Set O := PosMinSet rows n
  have h0S : (0 : O) ∈ S := by
    show (0 : O) ∈ PosMinSet rows n
    rw [hP]; exact zero_mem_canonicalRangeN hn
  have hsucc : ∀ W ∈ S, W + 1 ∈ S := by
    intro W hW
    show W + 1 ∈ PosMinSet rows n
    have hW' : W ∈ PosMinSet rows n := hW
    rw [hP] at hW' ⊢
    exact add_one_mem_canonicalRangeN hW'
  let A : Set O := S ∩ Set.Iio H
  have h0_lt_H : (0 : O) < H := pos_iff_ne_zero.2 fun h0 => hnot (h0 ▸ h0S)
  have h1S : (1 : O) ∈ S := by simpa using hsucc 0 h0S
  have h1_lt_H : (1 : O) < H := by
    have h1_le_H : (1 : O) ≤ H := by simpa using Order.add_one_le_of_lt h0_lt_H
    exact lt_of_le_of_ne h1_le_H fun h1 => hnot (h1 ▸ h1S)
  have hA_bdd : BddAbove A := ⟨H, fun x hx => hx.2.le⟩
  let δ : O := sSup A
  have hδ_le_H : δ ≤ H := csSup_le ⟨0, h0S, h0_lt_H⟩ fun x hx => hx.2.le
  have hδ0 : 0 < δ := lt_of_lt_of_le zero_lt_one (le_csSup hA_bdd ⟨h1S, h1_lt_H⟩)
  have hmem_lt_δ : ∀ W ∈ A, W < δ := by
    intro W ⟨hWS, hWH⟩
    have hW1S : W + 1 ∈ S := hsucc W hWS
    have hW1_lt : W + 1 < H :=
      lt_of_le_of_ne (Order.add_one_le_of_lt hWH) fun hEq => hnot (hEq ▸ hW1S)
    exact (lt_add_one W).trans_le (le_csSup hA_bdd ⟨hW1S, hW1_lt⟩)
  have hcof : ∀ β < δ, ∃ W ∈ S, β < W ∧ W < δ := by
    intro β hβ
    by_contra hall
    push Not at hall
    have hle : δ ≤ β := csSup_le ⟨0, h0S, h0_lt_H⟩ fun W hWA => by
      by_contra hgt
      push Not at hgt
      exact (hall W hWA.1 hgt).not_gt (hmem_lt_δ W hWA)
    exact hβ.not_ge hle
  have hno : ∀ W ∈ S, W < H + 1 → W < δ := by
    intro W hWS hW_lt
    have hW_le : W ≤ H := Order.lt_add_one_iff.1 hW_lt
    have hW_lt_H : W < H := lt_of_le_of_ne hW_le fun hEq => hnot (hEq ▸ hWS)
    exact hmem_lt_δ W ⟨hWS, hW_lt_H⟩
  exact ⟨δ, hδ0, hδ_le_H, hcof, hno, coverReflects_of_cofinal_posMin hR hn hδ0 hcof hno,
    fun hrow => hH δ hδ_le_H (H + 1) (lt_add_one H) hrow⟩

/-- **Row one gives covering reflection at limits of values.**  If the values are cofinal below
`δ > 0` and `rows 1 δ b`, then no hard wall (so no value) lies in `[δ, b)`, and the witness
argument gives `CoverReflects rows n δ b`.  So at limits of values `CoverReflects` is implied by
row one; `CoverRowOneN` below asks for the converse. -/
theorem coverReflects_of_rowOne (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {δ b : O} (hδ0 : 0 < δ)
    (hcof : ∀ β < δ, ∃ W ∈ PosMinSet rows n, β < W ∧ W < δ)
    (hrow : rows 1 δ b) : CoverReflects rows n δ b := by
  refine coverReflects_of_cofinal_posMin hR hn hδ0 hcof fun W hWP hWb => ?_
  by_contra hge
  push Not at hge
  exact posMin_hardWall hR hn hWP δ hge b hWb hrow

/-! ### 5. The equivalence -/

/-- **The covering characterization of pure row one at limits of values below the core.**
At every positive limit `δ` of canonical order-`n` values and every `b` with
`δ ≤ b ≤ coreBoundN n`, covering reflection of `[δ, b)` below `δ` gives `rows 1 δ b`.
(The pure counterpart of the direction of `rel1_spec` used by `relWitnessed_wall`.) -/
def CoverRowOneN (n : ℕ) : Prop :=
  ∀ δ b : O, 0 < δ → δ ≤ b → b ≤ coreBoundN n →
    (∀ β < δ, ∃ W ∈ canonicalRange n, β < W ∧ W < δ) →
    CoverReflects (canon (· ≤ n) false) n δ b → canon (· ≤ n) false 1 δ b

/-- **`HardWallConverseN n ↔ CoverRowOneN n`, for every `n ≥ 1`.**  The relative witness
argument, carried to the pure rows, proves `HardWallConverseN n` exactly when covering
reflection characterizes pure row one at limits of values below the core. -/
theorem hardWallConverseN_iff_coverRowOneN (hn : 1 ≤ n) :
    HardWallConverseN n ↔ CoverRowOneN n := by
  have hR := presents_canon (· ≤ n) false
  have hP := posMinSet_eq_canonicalRange hn hR
  constructor
  · intro hconv δ b hδ0 hδb hb hcof hcr
    refine rowOne_of_coverReflects hR hn hδ0 hδb ?_ (by rw [hP]; exact hcof) hcr
    intro H hHb hHW
    rw [hP]
    exact hconv H (hHb.trans_le hb) hHW
  · intro hcov H hH hHW
    rw [← hP]
    by_contra hnot
    obtain ⟨δ, hδ0, hδH, hcof, -, hcr, hnrow⟩ :=
      exists_coverReflects_of_not_posMin hR hn hHW hnot
    exact hnrow (hcov δ (H + 1) hδ0 (hδH.trans le_self_add)
      (Order.add_one_le_of_lt hH) (by rw [← hP]; exact hcof) hcr)

/-- **The shape of a counterexample.**  `HardWallConverseN n` fails iff there are a positive
limit `δ` of canonical values and a hard wall `H` with `δ ≤ H < coreBoundN n`, no value in
`[δ, H]`, such that `[δ, H]` reflects below `δ` by coverings while `rows 1 δ (H + 1)` fails. -/
theorem not_hardWallConverseN_iff (hn : 1 ≤ n) :
    ¬ HardWallConverseN n ↔ ∃ δ H : O, 0 < δ ∧ δ ≤ H ∧ H < coreBoundN n ∧
      HardWall (canon (· ≤ n) false) H ∧
      (∀ β < δ, ∃ W ∈ canonicalRange n, β < W ∧ W < δ) ∧
      (∀ W ∈ canonicalRange n, W ≤ H → W < δ) ∧
      CoverReflects (canon (· ≤ n) false) n δ (H + 1) ∧
      ¬ canon (· ≤ n) false 1 δ (H + 1) := by
  have hR := presents_canon (· ≤ n) false
  have hP := posMinSet_eq_canonicalRange hn hR
  constructor
  · intro hnot
    have hex : ∃ H, H < coreBoundN n ∧ HardWall (canon (· ≤ n) false) H ∧
        H ∉ canonicalRange n := by
      by_contra hall
      push Not at hall
      exact hnot fun H hH hW => hall H hH hW
    obtain ⟨H, hHlt, hHW, hHnot⟩ := hex
    rw [← hP] at hHnot
    obtain ⟨δ, hδ0, hδH, hcof, hno, hcr, hnrow⟩ :=
      exists_coverReflects_of_not_posMin hR hn hHW hHnot
    refine ⟨δ, H, hδ0, hδH, hHlt, hHW, by rw [← hP]; exact hcof, ?_, hcr, hnrow⟩
    intro W hW hWH
    rw [← hP] at hW
    exact hno W hW (Order.lt_add_one_iff.2 hWH)
  · rintro ⟨δ, H, hδ0, hδH, hHlt, -, hcof, -, hcr, hnrow⟩ hconv
    exact hnrow ((hardWallConverseN_iff_coverRowOneN hn).1 hconv δ (H + 1) hδ0
      (hδH.trans le_self_add) (Order.add_one_le_of_lt hHlt) hcof hcr)

/-- `CoverRowOneN n` says exactly: at positive limits of values below the core, pure row one
coincides with covering reflection. -/
theorem coverRowOneN_iff (n : ℕ) (hn : 1 ≤ n) :
    CoverRowOneN n ↔ ∀ δ b : O, 0 < δ → δ ≤ b → b ≤ coreBoundN n →
      (∀ β < δ, ∃ W ∈ canonicalRange n, β < W ∧ W < δ) →
      (canon (· ≤ n) false 1 δ b ↔ CoverReflects (canon (· ≤ n) false) n δ b) := by
  have hR := presents_canon (· ≤ n) false
  have hP := posMinSet_eq_canonicalRange hn hR
  constructor
  · intro h δ b hδ0 hδb hb hcof
    refine ⟨fun hrow => coverReflects_of_rowOne hR hn hδ0 (by rw [hP]; exact hcof) hrow,
      h δ b hδ0 hδb hb hcof⟩
  · intro h δ b hδ0 hδb hb hcof hcr
    exact (h δ b hδ0 hδb hb hcof).2 hcr

/-- At `n = 1` covering reflection characterizes row one at limits of values. -/
theorem coverRowOneN_one : CoverRowOneN 1 :=
  (hardWallConverseN_iff_coverRowOneN le_rfl).1 hardWallConverseN_one

/-- At `n = 2` covering reflection characterizes row one at limits of values. -/
theorem coverRowOneN_two : CoverRowOneN 2 :=
  (hardWallConverseN_iff_coverRowOneN (by decide)).1 hardWallConverseN_two

/-- **WALLS3 restated.**  `HardWallConverseN 3` holds iff pure row one of `R_3` is characterized
by covering reflection at limits of canonical values below `coreBoundN 3`. -/
theorem walls3_iff_coverRowOne_three : HardWallConverseN 3 ↔ CoverRowOneN 3 :=
  hardWallConverseN_iff_coverRowOneN (by decide)

/-! ### 6. The least counterexample, in the language of the relative argument -/

/-- **At a least non-value hard wall `H`, the root is a limit of values whose covering
reflection reaches past its wall.**  With `δ` the supremum of the values below `H`: `δ` is
`≤₁`-minimal, `H` is its greatest reach (`IsLh`), the values are cofinal below `δ` (so
`≤₁`-minimal translation points are cofinal below the root), and nevertheless every finite
`X < δ`, `Y ⊆ [δ, H]` has a covering of `X ∪ Y` fixing `X` with `Y` sent below `δ`.  So the set
refuting `δ ≤₁ H + 1`, which exists because `¬ rows 1 δ (H + 1)`, is necessarily a *signed*
configuration: the last step of `RelativeWallWitness.relWitnessed_wall` has nothing to
contradict. -/
theorem leastNonPosWall_root_shape (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) {H : O}
    (hmin : Walls3GlobalBoundBarrier.IsLeastNonPosWall rows n H) :
    ∃ δ : O, 0 < δ ∧ δ ≤ H ∧ (∀ β < δ, ∃ W ∈ PosMinSet rows n, β < W ∧ W < δ) ∧
      RnKappaIndex.Min1 (rows 1) δ ∧ RnKappaIndex.IsLh (rows 1) δ H ∧
      CoverReflects rows n δ (H + 1) := by
  obtain ⟨δ, hδ0, hδH, hcof, hno, hcr, -⟩ :=
    exists_coverReflects_of_not_posMin hR hn hmin.1 hmin.2.1
  have hδHrow : rows 1 δ H := by
    refine reflect_of_cofinal_signedMin hR hn hδ0 hδH ?_ ?_
    · intro β hβ
      obtain ⟨W, hW, h1, h2⟩ := hcof β hβ
      exact ⟨W, posMinSet_subset_signedMinSet rows n hW, h1, h2⟩
    · intro W hWS hWH
      exact hno W (hmin.2.2 W hWH (signedMinSet_subset_hardWall hR hn hWS))
        (hWH.trans (lt_add_one H))
  refine ⟨δ, hδ0, hδH, hcof, ?_, ⟨hδHrow, fun y hy => ?_⟩, hcr⟩
  · intro u hu hr
    obtain ⟨W, hWP, huW, hWδ⟩ := hcof u hu
    exact posMin_hardWall hR hn hWP u huW.le δ hWδ hr
  · by_contra hgt
    push Not at hgt
    exact hmin.1 δ hδH y hgt hy

end LogicUnity.CrossRepo.Walls3OpusCoveringReflection

#print axioms LogicUnity.CrossRepo.Walls3OpusCoveringReflection.mem_canonicalRange_iff_witnessed
#print axioms LogicUnity.CrossRepo.Walls3OpusCoveringReflection.coverReflects_of_cofinal_posMin
#print axioms LogicUnity.CrossRepo.Walls3OpusCoveringReflection.rowOne_of_coverReflects
#print axioms LogicUnity.CrossRepo.Walls3OpusCoveringReflection.exists_coverReflects_of_not_posMin
#print axioms LogicUnity.CrossRepo.Walls3OpusCoveringReflection.hardWallConverseN_iff_coverRowOneN
#print axioms LogicUnity.CrossRepo.Walls3OpusCoveringReflection.not_hardWallConverseN_iff
#print axioms LogicUnity.CrossRepo.Walls3OpusCoveringReflection.coverRowOneN_two
#print axioms LogicUnity.CrossRepo.Walls3OpusCoveringReflection.walls3_iff_coverRowOne_three
#print axioms LogicUnity.CrossRepo.Walls3OpusCoveringReflection.leastNonPosWall_root_shape
#print axioms LogicUnity.CrossRepo.Walls3OpusCoveringReflection.coverReflects_of_rowOne
#print axioms LogicUnity.CrossRepo.Walls3OpusCoveringReflection.coverRowOneN_iff
