-- Origin: logic-unity, module LogicUnity.CrossRepo.RnCarlson2016BasicLemmas; 151 of 918 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.RnCarlsonIncompressible
import LogicUnity.CrossRepo.RnRowKComponents

/-! # RnCarlson2016BasicLemmas

9 of the 56 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnCarlson2016BasicLemmas:
`CoversFixed`, `SetCoversFixed`, `CofinalCovers`, `lemma_3_8_2`, `lemma_3_8_3`, `lemma_3_9`, `lemma_3_10`.
-/

namespace LogicUnity.CrossRepo.RnCarlson2016BasicLemmas

open Classical OriginalProblems.Patterns Ordinal Proofs.N27

open Order (IsSuccLimit)

open LogicUnity.CrossRepo.RnCarlsonIncompressible (IsCovering IsIsoOn)

open LogicUnity.CrossRepo.RnSerialCalibration (rows_le rows2_rows1 rows_refl push_lt)

open LogicUnity.CrossRepo.RnFirstPairWitness (push sigma_two)

open LogicUnity.CrossRepo.RnKappaIndex

open LogicUnity.CrossRepo.RnRowKComponents

open R1Calculator R1Calculator.PureR1

open scoped Ordinal

private abbrev O := Ordinal.{0}

/-- `h` is a covering of `X ∪ Y` fixing `X` pointwise. -/
def CoversFixed (rows : Rows) (X Y : Finset O) (h : O → O) : Prop :=
  IsCovering rows (X ∪ Y) h ∧ ∀ x ∈ X, h x = x

/-- `X ∪ Y'` covers `X ∪ Y` via a covering `h` fixing `X` pointwise and mapping `Y` onto `Y'`. -/
def SetCoversFixed (rows : Rows) (X Y Y' : Finset O) : Prop :=
  ∃ h : O → O, CoversFixed rows X Y h ∧ Y.image h = Y'

/-- The image sets `Y'` covering `X ∪ Y` (fixing `X`) occur cofinally below `α`. -/
def CofinalCovers (rows : Rows) (X Y : Finset O) (α : O) : Prop :=
  ∀ u < α, ∃ Y' : Finset O, (∀ y' ∈ Y', u < y' ∧ y' < α) ∧ SetCoversFixed rows X Y Y'

/-- **Carlson (2016) Part I, Lemma 3.7(1) (`ρ = 1`)**: `≤₁` respects `≤`. -/
theorem lemma_3_7_1 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b c : O} (hab : a ≤ b) (hbc : b ≤ c) (hac : rows 1 a c) : rows 1 a b :=
  (laws hR).between hac hab hbc

/-- **Carlson (2016) Part I, Lemma 3.8(2–4) (`ρ = 1`)**:
Topological closedness of upper cones `{β | rows k α β}` and lower cones `{α | rows k α β}`
for `k = 1, 2`. -/
theorem lemma_3_8_2 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} {S : Set O} (hne : S.Nonempty) (hbdd : BddAbove S)
    (hS : ∀ β ∈ S, rows 1 α β) : rows 1 α (sSup S) :=
  rowOne_closed_right hR (by decide : 1 ≤ 2) hne hbdd hS

theorem lemma_3_8_3 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : O} {S : Set O} (hne : S.Nonempty) (hbdd : BddAbove S)
    (hS : ∀ β ∈ S, rows 2 α β) : rows 2 α (sSup S) :=
  rowTwo_closed_right hR (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) hne hbdd hS

/-! ### Section 9: Lemmas 3.9 and 3.10 (Covering-extension lemmas) -/

/-- **Carlson (2016) Part I, Lemma 3.9 (`ρ = 1`)**:
Assume `X < Y₁ < Y₂` are finite sets of ordinals and let
`X' = {ξ ∈ X | ∃ η ∈ Y₂, rows 2 ξ η}`.
If `X' ∪ Y₁` covers `X' ∪ Y₂` (fixing `X'`), then `X ∪ Y₁` covers `X ∪ Y₂` (fixing `X`).

*(Note on Carlson's printed proof: line 16 reads "assume α, β ∈ X and α ≤_k β" where
`α, β ∈ X ∪ Y₂` is intended, and "`hd+(α) ≤_k h+(β)`" where `h⁺(α) ≤_k h⁺(β)` is intended.)* -/
theorem lemma_3_9 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {X Y₁ Y₂ : Finset O}
    (hXY₁ : ∀ x ∈ X, ∀ y₁ ∈ Y₁, x < y₁)
    (hY₁Y₂ : ∀ y₁ ∈ Y₁, ∀ y₂ ∈ Y₂, y₁ < y₂)
    (hcov : SetCoversFixed rows (X.filter fun ξ => ∃ η ∈ Y₂, rows 2 ξ η) Y₂ Y₁) :
    SetCoversFixed rows X Y₂ Y₁ := by
  let X' := X.filter fun ξ => ∃ η ∈ Y₂, rows 2 ξ η
  obtain ⟨h, ⟨hhcov, hhfix⟩, hhimg⟩ := hcov
  let hPlus : O → O := fun x => if x ∈ X then x else h x
  have hmemY₁ : ∀ y ∈ Y₂, h y ∈ Y₁ := fun y hy => hhimg ▸ Finset.mem_image_of_mem h hy
  have hX_not_Y₂ : ∀ x ∈ X, x ∉ Y₂ := fun x hx hy =>
    lt_irrefl x ((hXY₁ x hx (h x) (hmemY₁ x hy)).trans (hY₁Y₂ (h x) (hmemY₁ x hy) x hy))
  have hhPlus_X : ∀ x ∈ X, hPlus x = x := fun x hx => if_pos hx
  have hhPlus_Y₂ : ∀ y ∈ Y₂, hPlus y = h y := fun y hy =>
    if_neg (fun hx => hX_not_Y₂ y hx hy)
  refine ⟨hPlus, ⟨⟨?_, ?_, ?_⟩, hhPlus_X⟩, ?_⟩
  · intro a ha b hb hab
    rcases Finset.mem_union.mp ha with haX | haY <;> rcases Finset.mem_union.mp hb with hbX | hbY
    · simpa [hhPlus_X a haX, hhPlus_X b hbX] using hab
    · rw [hhPlus_X a haX, hhPlus_Y₂ b hbY]
      exact hXY₁ a haX (h b) (hmemY₁ b hbY)
    · exfalso
      have h1 : b < h a := hXY₁ b hbX (h a) (hmemY₁ a haY)
      have h2 : h a < a := hY₁Y₂ (h a) (hmemY₁ a haY) a haY
      exact lt_irrefl a (hab.trans (h1.trans h2))
    · rw [hhPlus_Y₂ a haY, hhPlus_Y₂ b hbY]
      exact hhcov.1 a (Finset.mem_union_right _ haY) b (Finset.mem_union_right _ hbY) hab
  · intro a ha b hb hr1
    rcases Finset.mem_union.mp ha with haX | haY <;> rcases Finset.mem_union.mp hb with hbX | hbY
    · simpa [hhPlus_X a haX, hhPlus_X b hbX] using hr1
    · rw [hhPlus_X a haX, hhPlus_Y₂ b hbY]
      exact lemma_3_7_1 hR (hXY₁ a haX (h b) (hmemY₁ b hbY)).le
        (hY₁Y₂ (h b) (hmemY₁ b hbY) b hbY).le hr1
    · exfalso
      exact not_lt.mpr ((laws hR).le hr1)
        ((hXY₁ b hbX (h a) (hmemY₁ a haY)).trans (hY₁Y₂ (h a) (hmemY₁ a haY) a haY))
    · rw [hhPlus_Y₂ a haY, hhPlus_Y₂ b hbY]
      exact hhcov.2.1 a (Finset.mem_union_right _ haY) b (Finset.mem_union_right _ hbY) hr1
  · intro a ha b hb hr2
    rcases Finset.mem_union.mp ha with haX | haY <;> rcases Finset.mem_union.mp hb with hbX | hbY
    · simpa [hhPlus_X a haX, hhPlus_X b hbX] using hr2
    · rw [hhPlus_X a haX, hhPlus_Y₂ b hbY]
      have haX' : a ∈ X' := Finset.mem_filter.mpr ⟨haX, ⟨b, hbY, hr2⟩⟩
      simpa [hhfix a haX'] using
        hhcov.2.2 a (Finset.mem_union_left _ haX') b (Finset.mem_union_right _ hbY) hr2
    · exfalso
      exact not_lt.mpr (rows_le hR (by decide : 2 ≤ 2) hr2)
        ((hXY₁ b hbX (h a) (hmemY₁ a haY)).trans (hY₁Y₂ (h a) (hmemY₁ a haY) a haY))
    · rw [hhPlus_Y₂ a haY, hhPlus_Y₂ b hbY]
      exact hhcov.2.2 a (Finset.mem_union_right _ haY) b (Finset.mem_union_right _ hbY) hr2
  · rw [← hhimg]
    exact Finset.image_congr fun y hy => hhPlus_Y₂ y hy

/-- **Carlson (2016) Part I, Lemma 3.10 (`ρ = 1`)**:
Assume `X < Y < α ≤₁ β` with `X, Y` finite sets of ordinals, and let
`X' = {ξ ∈ X | ∃ η ∈ Y, rows 2 ξ η}`.
If there are cofinally many `Y'` below `α` such that `X ∪ Y'` covers `X ∪ Y`, and
`Ỹ ⊆ β` satisfies `X < Ỹ` and `X' ∪ Ỹ` covers `X' ∪ Y`, then `X ∪ Ỹ` covers `X ∪ Y`. -/
theorem lemma_3_10 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {X Y Ytilde : Finset O} {α β : O}
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x < y)
    (hYα : ∀ y ∈ Y, y < α)
    (h1αβ : rows 1 α β)
    (hXYt : ∀ x ∈ X, ∀ z ∈ Ytilde, x < z)
    (hYtβ : ∀ z ∈ Ytilde, z < β)
    (hcof : CofinalCovers rows X Y α)
    (hcov : SetCoversFixed rows (X.filter fun ξ => ∃ η ∈ Y, rows 2 ξ η) Y Ytilde) :
    SetCoversFixed rows X Y Ytilde := by
  let X' := X.filter fun ξ => ∃ η ∈ Y, rows 2 ξ η
  obtain ⟨h, ⟨hhcov, hhfix⟩, hhimg⟩ := hcov
  have hmemYt : ∀ y ∈ Y, h y ∈ Ytilde := fun y hy => hhimg ▸ Finset.mem_image_of_mem h hy
  have hX_not_Y : ∀ x ∈ X, x ∉ Y := fun x hx hy => lt_irrefl x (hXY x hx x hy)
  have hrow1_β : ∀ ξ ∈ X, ∀ η ∈ Y, rows 1 ξ η → rows 1 ξ β := by
    intro ξ hξ η hη hr1
    let S : Set O := {η' : O | η' < α ∧ rows 1 ξ η'}
    have hSne : S.Nonempty := ⟨η, hYα η hη, hr1⟩
    have hbdd : BddAbove S := ⟨α, fun _ h => h.1.le⟩
    have hsup_eq : sSup S = α := le_antisymm (csSup_le hSne fun _ h => h.1.le)
      (le_of_forall_lt fun u hu => by
        obtain ⟨Y', hY'bd, g, ⟨gcov, gfix⟩, gimg⟩ := hcof u hu
        have hgη_mem : g η ∈ Y' := gimg ▸ Finset.mem_image_of_mem g hη
        have hgη_S : g η ∈ S := ⟨(hY'bd (g η) hgη_mem).2, by
          simpa [gfix ξ hξ] using
            gcov.2.1 ξ (Finset.mem_union_left _ hξ) η (Finset.mem_union_right _ hη) hr1⟩
        exact (hY'bd (g η) hgη_mem).1.trans_le (le_csSup hbdd hgη_S))
    have h1ξα : rows 1 ξ α := hsup_eq ▸ lemma_3_8_2 hR hSne hbdd (fun _ h => h.2)
    exact (laws hR).trans h1ξα h1αβ
  let hPlus : O → O := fun x => if x ∈ X then x else h x
  have hhPlus_X : ∀ x ∈ X, hPlus x = x := fun x hx => if_pos hx
  have hhPlus_Y : ∀ y ∈ Y, hPlus y = h y := fun y hy => if_neg (fun hx => hX_not_Y y hx hy)
  refine ⟨hPlus, ⟨⟨?_, ?_, ?_⟩, hhPlus_X⟩, ?_⟩
  · intro a ha b hb hab
    rcases Finset.mem_union.mp ha with haX | haY <;> rcases Finset.mem_union.mp hb with hbX | hbY
    · simpa [hhPlus_X a haX, hhPlus_X b hbX] using hab
    · rw [hhPlus_X a haX, hhPlus_Y b hbY]
      exact hXYt a haX (h b) (hmemYt b hbY)
    · exfalso; exact lt_irrefl a (hab.trans (hXY b hbX a haY))
    · rw [hhPlus_Y a haY, hhPlus_Y b hbY]
      exact hhcov.1 a (Finset.mem_union_right _ haY) b (Finset.mem_union_right _ hbY) hab
  · intro a ha b hb hr1
    rcases Finset.mem_union.mp ha with haX | haY <;> rcases Finset.mem_union.mp hb with hbX | hbY
    · simpa [hhPlus_X a haX, hhPlus_X b hbX] using hr1
    · rw [hhPlus_X a haX, hhPlus_Y b hbY]
      exact lemma_3_7_1 hR (hXYt a haX (h b) (hmemYt b hbY)).le
        (hYtβ (h b) (hmemYt b hbY)).le (hrow1_β a haX b hbY hr1)
    · exfalso; exact not_lt.mpr ((laws hR).le hr1) (hXY b hbX a haY)
    · rw [hhPlus_Y a haY, hhPlus_Y b hbY]
      exact hhcov.2.1 a (Finset.mem_union_right _ haY) b (Finset.mem_union_right _ hbY) hr1
  · intro a ha b hb hr2
    rcases Finset.mem_union.mp ha with haX | haY <;> rcases Finset.mem_union.mp hb with hbX | hbY
    · simpa [hhPlus_X a haX, hhPlus_X b hbX] using hr2
    · rw [hhPlus_X a haX, hhPlus_Y b hbY]
      have haX' : a ∈ X' := Finset.mem_filter.mpr ⟨haX, ⟨b, hbY, hr2⟩⟩
      simpa [hhfix a haX'] using
        hhcov.2.2 a (Finset.mem_union_left _ haX') b (Finset.mem_union_right _ hbY) hr2
    · exfalso; exact not_lt.mpr (rows_le hR (by decide : 2 ≤ 2) hr2) (hXY b hbX a haY)
    · rw [hhPlus_Y a haY, hhPlus_Y b hbY]
      exact hhcov.2.2 a (Finset.mem_union_right _ haY) b (Finset.mem_union_right _ hbY) hr2
  · rw [← hhimg]
    exact Finset.image_congr fun y hy => hhPlus_Y y hy

end LogicUnity.CrossRepo.RnCarlson2016BasicLemmas
