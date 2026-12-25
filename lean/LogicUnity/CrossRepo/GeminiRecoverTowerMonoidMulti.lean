import LogicUnity.CrossRepo.GeminiRecoverTowerMonoid

/-!
# RECOVER: Multi-Point (`[Finite I]`) Pattern Invariance for the Simplicial Tower Monoid `IsTowerMonoid w`

Advances Row 12 of `BLOCKED-OPUS56.md` (`lanes/main/agents-2026-12-23/handover-11-12/ROW-12-RECOVER.md`)
by resolving the open multi-point (`|I| ≥ 3`) question from `GeminiRecoverTowerMonoid`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverTowerMonoidMulti

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeAbstractTables AppDyadicCritical
open RealizeQiSource RoadRecover
open GeminiRecoverUnrelatedMovers2 DotRecoverFullOrbitAtlas GeminiRecoverTowerMonoid
open scoped Classical

universe u v

/-! ## Section 1. Order-Type Compression & Single-Component Classification on `Inc r` -/

section SingleComponentClassification

/-- Strictly increasing `r`-tuples of natural numbers. -/
abbrev Inc (r : ℕ) := { f : Fin r → ℕ // StrictMono f }

/-- Post-composition of a strictly increasing `r`-tuple by a strictly increasing `φ : ℕ → ℕ`. -/
def compInc {r : ℕ} (φ : ℕ → ℕ) (hφ : StrictMono φ) (f : Inc r) : Inc r :=
  ⟨φ ∘ f.val, hφ.comp f.prop⟩

/-- Strictly monotone expansion map `ℕ → ℕ` sending `0, ..., s.card - 1` onto `s : Finset ℕ`. -/
noncomputable def expandFinset (s : Finset ℕ) (k : ℕ) : ℕ :=
  if h : k < s.card then s.orderEmbOfFin rfl ⟨k, h⟩ else s.sup id + 1 + k

theorem expandFinset_strictMono (s : Finset ℕ) : StrictMono (expandFinset s) := by
  intro a b hab
  unfold expandFinset
  split_ifs with ha hb hb
  · exact (s.orderEmbOfFin rfl).strictMono (show (⟨a, ha⟩ : Fin s.card) < ⟨b, hb⟩ from hab)
  · have hmem : s.orderEmbOfFin rfl ⟨a, ha⟩ ∈ s := Finset.orderEmbOfFin_mem s rfl ⟨a, ha⟩
    have hle : s.orderEmbOfFin rfl ⟨a, ha⟩ ≤ s.sup id := Finset.le_sup (f := id) hmem
    omega
  · omega
  · omega

theorem expandFinset_rank (s : Finset ℕ) {x : ℕ} (hx : x ∈ s) :
    expandFinset s (s.filter (· < x)).card = x := by
  have hlt : (s.filter (· < x)).card < s.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have hmem : x ∈ s.filter (· < x) := by rw [h]; exact hx
    exact (Finset.mem_filter.mp hmem).2.false
  unfold expandFinset
  rw [dif_pos hlt]
  -- Let `idx : Fin s.card` be the unique index with `s.orderEmbOfFin rfl idx = x`.
  have hrange : x ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨idx, hidx⟩ := hrange
  have hcard : (s.filter (· < x)).card = idx.val := by
    rw [← hidx]
    have himg : s.filter (· < s.orderEmbOfFin rfl idx) =
        (Finset.univ.filter (· < idx)).image (s.orderEmbOfFin rfl) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hys, hylt⟩
        have hyr : y ∈ Set.range (s.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hys
        obtain ⟨j, rfl⟩ := hyr
        exact ⟨j, (s.orderEmbOfFin rfl).strictMono.lt_iff_lt.mp hylt, rfl⟩
      · rintro ⟨j, hjlt, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem s rfl j, (s.orderEmbOfFin rfl).strictMono hjlt⟩
    rw [himg, Finset.card_image_of_injective _ (s.orderEmbOfFin rfl).injective]
    have hfin : (Finset.univ.filter (fun j : Fin s.card => j < idx)).card = idx.val := by
      have : (Finset.univ.filter (fun j : Fin s.card => j < idx)).image Fin.val = Finset.range idx.val := by
        ext n
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hn; exact ⟨⟨n, hn.trans idx.isLt⟩, hn, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
    exact hfin
  have : (⟨(s.filter (· < x)).card, hlt⟩ : Fin s.card) = idx := Fin.ext hcard
  rw [this, hidx]

/-- Joint order-type compression: if `(f₁, g₁)` and `(f₂, g₂)` have the same cross-comparisons,
    they both arise by `StrictMono` post-composition from a single common compressed pair `(fc, gc)`. -/
theorem exists_common_compression {r₁ r₂ : ℕ}
    (f₁ : Inc r₁) (g₁ : Inc r₂) (f₂ : Inc r₁) (g₂ : Inc r₂)
    (hfg : ∀ i j, f₁.val i < g₁.val j ↔ f₂.val i < g₂.val j)
    (hgf : ∀ i j, g₁.val j < f₁.val i ↔ g₂.val j < f₂.val i) :
    ∃ (fc : Inc r₁) (gc : Inc r₂)
      (φ₁ : ℕ → ℕ) (hφ₁ : StrictMono φ₁)
      (φ₂ : ℕ → ℕ) (hφ₂ : StrictMono φ₂),
      compInc φ₁ hφ₁ fc = f₁ ∧ compInc φ₁ hφ₁ gc = g₁ ∧
      compInc φ₂ hφ₂ fc = f₂ ∧ compInc φ₂ hφ₂ gc = g₂ := by
  let s₁ : Finset ℕ := Finset.univ.image f₁.val ∪ Finset.univ.image g₁.val
  let s₂ : Finset ℕ := Finset.univ.image f₂.val ∪ Finset.univ.image g₂.val
  let rk₁ : ℕ → ℕ := fun x => (s₁.filter (· < x)).card
  let rk₂ : ℕ → ℕ := fun x => (s₂.filter (· < x)).card
  have hfeq : ∀ i j, f₁.val i = g₁.val j ↔ f₂.val i = g₂.val j := by
    intro i j
    constructor <;> intro h
    · have h1 : ¬ f₂.val i < g₂.val j := by rw [← hfg]; omega
      have h2 : ¬ g₂.val j < f₂.val i := by rw [← hgf]; omega
      omega
    · have h1 : ¬ f₁.val i < g₁.val j := by rw [hfg]; omega
      have h2 : ¬ g₁.val j < f₁.val i := by rw [hgf]; omega
      omega
  have hrk₁_mono : ∀ x ∈ s₁, ∀ y ∈ s₁, x < y → rk₁ x < rk₁ y := by
    intro x hx y hy hxy
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hxy⟩, ?_⟩
    intro heq
    have hx_in : x ∈ s₁.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
    rw [← heq] at hx_in
    exact (Finset.mem_filter.mp hx_in).2.false
  have hfc_sm : StrictMono (fun i => rk₁ (f₁.val i)) := fun a b hab =>
    hrk₁_mono _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))) (f₁.prop hab)
  have hgc_sm : StrictMono (fun j => rk₁ (g₁.val j)) := fun a b hab =>
    hrk₁_mono _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))) (g₁.prop hab)
  -- Helper: cardinality of `{x ∈ s₁ | x < b₁}` equals cardinality of `{y ∈ s₂ | y < b₂}`
  -- whenever `b₁, b₂` have the same `<` relation against all `f` and `g`.
  have hcard_eq : ∀ (b₁ b₂ : ℕ),
      (∀ i, f₁.val i < b₁ ↔ f₂.val i < b₂) →
      (∀ j, g₁.val j < b₁ ↔ g₂.val j < b₂) →
      rk₁ b₁ = rk₂ b₂ := by
    intro b₁ b₂ hbf hbg
    let A₁ : Finset (Fin r₁) := Finset.univ.filter (fun i => f₁.val i < b₁)
    let A₂ : Finset (Fin r₁) := Finset.univ.filter (fun i => f₂.val i < b₂)
    let B₁ : Finset (Fin r₂) := Finset.univ.filter (fun j => g₁.val j < b₁ ∧ ∀ i, f₁.val i ≠ g₁.val j)
    let B₂ : Finset (Fin r₂) := Finset.univ.filter (fun j => g₂.val j < b₂ ∧ ∀ i, f₂.val i ≠ g₂.val j)
    have hA : A₁ = A₂ := by ext i; simp [A₁, A₂, hbf]
    have hB : B₁ = B₂ := by
      ext j
      simp only [B₁, B₂, Finset.mem_filter, Finset.mem_univ, true_and, hbg]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun i h => h2 i ((hfeq i j).mpr h)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun i h => h2 i ((hfeq i j).mp h)⟩
    have hs₁_eq : s₁.filter (· < b₁) = A₁.image f₁.val ∪ B₁.image g₁.val := by
      ext x
      simp only [s₁, A₁, B₁, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩ | ⟨j, rfl⟩, hlt⟩
        · exact Or.inl ⟨i, hlt, rfl⟩
        · by_cases hex : ∃ i, f₁.val i = g₁.val j
          · obtain ⟨i, hi⟩ := hex; exact Or.inl ⟨i, hi.symm ▸ hlt, hi⟩
          · push Not at hex; exact Or.inr ⟨j, ⟨hlt, hex⟩, rfl⟩
      · rintro (⟨i, hlt, rfl⟩ | ⟨j, ⟨hlt, _⟩, rfl⟩)
        · exact ⟨Or.inl ⟨i, rfl⟩, hlt⟩
        · exact ⟨Or.inr ⟨j, rfl⟩, hlt⟩
    have hs₂_eq : s₂.filter (· < b₂) = A₂.image f₂.val ∪ B₂.image g₂.val := by
      ext x
      simp only [s₂, A₂, B₂, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩ | ⟨j, rfl⟩, hlt⟩
        · exact Or.inl ⟨i, hlt, rfl⟩
        · by_cases hex : ∃ i, f₂.val i = g₂.val j
          · obtain ⟨i, hi⟩ := hex; exact Or.inl ⟨i, hi.symm ▸ hlt, hi⟩
          · push Not at hex; exact Or.inr ⟨j, ⟨hlt, hex⟩, rfl⟩
      · rintro (⟨i, hlt, rfl⟩ | ⟨j, ⟨hlt, _⟩, rfl⟩)
        · exact ⟨Or.inl ⟨i, rfl⟩, hlt⟩
        · exact ⟨Or.inr ⟨j, rfl⟩, hlt⟩
    have hdisj₁ : Disjoint (A₁.image f₁.val) (B₁.image g₁.val) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hx2
      exact (Finset.mem_filter.mp hj).2.2 i hji.symm
    have hdisj₂ : Disjoint (A₂.image f₂.val) (B₂.image g₂.val) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hx2
      exact (Finset.mem_filter.mp hj).2.2 i hji.symm
    change (s₁.filter (· < b₁)).card = (s₂.filter (· < b₂)).card
    rw [hs₁_eq, hs₂_eq, Finset.card_union_of_disjoint hdisj₁, Finset.card_union_of_disjoint hdisj₂,
      Finset.card_image_of_injective _ f₁.prop.injective,
      Finset.card_image_of_injective _ g₁.prop.injective,
      Finset.card_image_of_injective _ f₂.prop.injective,
      Finset.card_image_of_injective _ g₂.prop.injective, hA, hB]
  refine ⟨⟨fun i => rk₁ (f₁.val i), hfc_sm⟩, ⟨fun j => rk₁ (g₁.val j), hgc_sm⟩,
    expandFinset s₁, expandFinset_strictMono s₁,
    expandFinset s₂, expandFinset_strictMono s₂, ?_, ?_, ?_, ?_⟩
  · ext i
    exact expandFinset_rank s₁ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · ext j
    exact expandFinset_rank s₁ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  · ext i
    change expandFinset s₂ (rk₁ (f₁.val i)) = f₂.val i
    rw [hcard_eq (f₁.val i) (f₂.val i)
      (fun k => by rw [f₁.prop.lt_iff_lt, f₂.prop.lt_iff_lt])
      (fun j => hgf i j)]
    exact expandFinset_rank s₂ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · ext j
    change expandFinset s₂ (rk₁ (g₁.val j)) = g₂.val j
    rw [hcard_eq (g₁.val j) (g₂.val j)
      (fun i => hfg i j)
      (fun k => by rw [g₁.prop.lt_iff_lt, g₂.prop.lt_iff_lt])]
    exact expandFinset_rank s₂ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

/-- A strict total order `lt` on `Inc r` is monotone and order-invariant. -/
structure IsMonoOrdInv {r : ℕ} (lt : Inc r → Inc r → Prop) : Prop where
  irrefl : ∀ f, ¬ lt f f
  trans : ∀ {f g h}, lt f g → lt g h → lt f h
  trich : ∀ f g, lt f g ∨ f = g ∨ lt g f
  mono : ∀ {f g : Inc r}, (∀ i, f.val i ≤ g.val i) → f ≠ g → lt f g
  ordInv : ∀ {φ : ℕ → ℕ} (hφ : StrictMono φ) (f g : Inc r),
    lt (compInc φ hφ f) (compInc φ hφ g) ↔ lt f g

theorem IsMonoOrdInv.asym {r : ℕ} {lt : Inc r → Inc r → Prop} (H : IsMonoOrdInv lt)
    {f g : Inc r} (h : lt f g) : ¬ lt g f :=
  fun h' => H.irrefl f (H.trans h h')

theorem IsMonoOrdInv.mono_le {r : ℕ} {lt : Inc r → Inc r → Prop} (H : IsMonoOrdInv lt)
    {f g h : Inc r} (hfg : ∀ i, f.val i ≤ g.val i) (hgh : lt g h) : lt f h := by
  by_cases heq : f = g
  · rwa [heq]
  · exact H.trans (H.mono hfg heq) hgh

theorem IsMonoOrdInv.le_mono {r : ℕ} {lt : Inc r → Inc r → Prop} (H : IsMonoOrdInv lt)
    {f g h : Inc r} (hfg : lt f g) (hgh : ∀ i, g.val i ≤ h.val i) : lt f h := by
  by_cases heq : g = h
  · rwa [← heq]
  · exact H.trans hfg (H.mono hgh heq)

theorem IsMonoOrdInv.same_orderType {r : ℕ} {lt : Inc r → Inc r → Prop} (H : IsMonoOrdInv lt)
    {f₁ g₁ f₂ g₂ : Inc r}
    (hfg : ∀ i j, f₁.val i < g₁.val j ↔ f₂.val i < g₂.val j)
    (hgf : ∀ i j, g₁.val j < f₁.val i ↔ g₂.val j < f₂.val i) :
    lt f₁ g₁ ↔ lt f₂ g₂ := by
  obtain ⟨fc, gc, φ₁, hφ₁, φ₂, hφ₂, h1, h2, h3, h4⟩ :=
    exists_common_compression f₁ g₁ f₂ g₂ hfg hgf
  rw [← h1, ← h2, ← h3, ← h4, H.ordInv hφ₁, H.ordInv hφ₂]

/-- Block-disjoint test tuple `blockA S T`: for `j ∉ S`, `3j`; for `j ∈ T`, `3j`; for `j ∈ S \ T`, `3j + 1`. -/
def blockA {r : ℕ} (S T : Finset (Fin r)) : Inc r :=
  ⟨fun j => if j ∈ S then (if j ∈ T then 3 * j.val else 3 * j.val + 1) else 3 * j.val, by
    intro a b hab
    have : a.val < b.val := hab
    dsimp only
    split_ifs <;> omega⟩

/-- Paired block-disjoint test tuple `blockB S T`: for `j ∉ S`, `3j`; for `j ∈ T`, `3j + 1`; for `j ∈ S \ T`, `3j`. -/
def blockB {r : ℕ} (S T : Finset (Fin r)) : Inc r :=
  ⟨fun j => if j ∈ S then (if j ∈ T then 3 * j.val + 1 else 3 * j.val) else 3 * j.val, by
    intro a b hab
    have : a.val < b.val := hab
    dsimp only
    split_ifs <;> omega⟩

/-- Ultrafilter lemma on active coordinates `S`: there is a unique dictator `i₀ ∈ S` with `blockA S {i₀} ≺ blockB S {i₀}`. -/
theorem exists_dictator_on {r : ℕ} {lt : Inc r → Inc r → Prop} (H : IsMonoOrdInv lt)
    (S : Finset (Fin r)) (hS : S.Nonempty) :
    ∃ i₀ ∈ S, lt (blockA S {i₀}) (blockB S {i₀}) := by
  let W : Finset (Fin r) → Prop := fun T => lt (blockA S T) (blockB S T)
  have hW_full : W S := by
    apply H.mono
    · intro j; dsimp [blockA, blockB]; split_ifs <;> omega
    · intro heq
      obtain ⟨j₀, hj₀⟩ := hS
      have hval := congrArg (fun x : Inc r => x.val j₀) heq
      dsimp [blockA, blockB] at hval
      simp [hj₀] at hval
  have hW_empty : ¬ W ∅ := by
    intro h
    have hgt : lt (blockB S ∅) (blockA S ∅) := by
      apply H.mono
      · intro j; dsimp [blockA, blockB]; split_ifs <;> omega
      · intro heq
        obtain ⟨j₀, hj₀⟩ := hS
        have hval := congrArg (fun x : Inc r => x.val j₀) heq
        dsimp [blockA, blockB] at hval
        simp [hj₀] at hval
    exact H.asym h hgt
  have hW_inter : ∀ {T₁ T₂ : Finset (Fin r)}, W T₁ → W T₂ → W (T₁ ∩ T₂) := by
    intro T₁ T₂ h1 h2
    let X : Inc r := ⟨fun j =>
      if j ∈ S then
        if j ∈ T₁ then (if j ∈ T₂ then 3 * j.val else 3 * j.val + 1)
        else 3 * j.val + 2
      else 3 * j.val, by
      intro a b hab; have : a.val < b.val := hab; dsimp only; split_ifs <;> omega⟩
    let Y : Inc r := ⟨fun j =>
      if j ∈ S then
        if j ∈ T₁ then (if j ∈ T₂ then 3 * j.val + 1 else 3 * j.val + 2)
        else (if j ∈ T₂ then 3 * j.val else 3 * j.val + 1)
      else 3 * j.val, by
      intro a b hab; have : a.val < b.val := hab; dsimp only; split_ifs <;> omega⟩
    let Z : Inc r := ⟨fun j =>
      if j ∈ S then
        if j ∈ T₁ then (if j ∈ T₂ then 3 * j.val + 2 else 3 * j.val)
        else (if j ∈ T₂ then 3 * j.val + 1 else 3 * j.val)
      else 3 * j.val, by
      intro a b hab; have : a.val < b.val := hab; dsimp only; split_ifs <;> omega⟩
    have hX_bnd : ∀ i : Fin r, 3 * i.val ≤ X.val i ∧ X.val i ≤ 3 * i.val + 2 := fun i => by
      dsimp [X]; by_cases hS : i ∈ S <;> by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [hS, h1, h2]
    have hY_bnd : ∀ i : Fin r, 3 * i.val ≤ Y.val i ∧ Y.val i ≤ 3 * i.val + 2 := fun i => by
      dsimp [Y]; by_cases hS : i ∈ S <;> by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [hS, h1, h2]
    have hZ_bnd : ∀ i : Fin r, 3 * i.val ≤ Z.val i ∧ Z.val i ≤ 3 * i.val + 2 := fun i => by
      dsimp [Z]; by_cases hS : i ∈ S <;> by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [hS, h1, h2]
    have hA_bnd : ∀ T (i : Fin r), 3 * i.val ≤ (blockA S T).val i ∧ (blockA S T).val i ≤ 3 * i.val + 2 := fun T i => by
      dsimp [blockA]; by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]
    have hB_bnd : ∀ T (i : Fin r), 3 * i.val ≤ (blockB S T).val i ∧ (blockB S T).val i ≤ 3 * i.val + 2 := fun T i => by
      dsimp [blockB]; by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]
    have hXY : lt X Y := by
      rw [H.same_orderType (f₂ := blockA S T₁) (g₂ := blockB S T₁)]
      · exact h1
      · intro i j
        rcases lt_trichotomy i j with hij | rfl | hij
        · have := hX_bnd i; have := hY_bnd j; have := hA_bnd T₁ i; have := hB_bnd T₁ j
          have : i.val < j.val := hij; constructor <;> intro _ <;> omega
        · dsimp [X, Y, blockA, blockB]
          by_cases hS : i ∈ S <;> by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [hS, h1, h2]
        · have := hX_bnd i; have := hY_bnd j; have := hA_bnd T₁ i; have := hB_bnd T₁ j
          have : j.val < i.val := hij; constructor <;> intro _ <;> omega
      · intro i j
        rcases lt_trichotomy i j with hij | rfl | hij
        · have := hX_bnd i; have := hY_bnd j; have := hA_bnd T₁ i; have := hB_bnd T₁ j
          have : i.val < j.val := hij; constructor <;> intro _ <;> omega
        · dsimp [X, Y, blockA, blockB]
          by_cases hS : i ∈ S <;> by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [hS, h1, h2]
        · have := hX_bnd i; have := hY_bnd j; have := hA_bnd T₁ i; have := hB_bnd T₁ j
          have : j.val < i.val := hij; constructor <;> intro _ <;> omega
    have hYZ : lt Y Z := by
      rw [H.same_orderType (f₂ := blockA S T₂) (g₂ := blockB S T₂)]
      · exact h2
      · intro i j
        rcases lt_trichotomy i j with hij | rfl | hij
        · have := hY_bnd i; have := hZ_bnd j; have := hA_bnd T₂ i; have := hB_bnd T₂ j
          have : i.val < j.val := hij; constructor <;> intro _ <;> omega
        · dsimp [Y, Z, blockA, blockB]
          by_cases hS : i ∈ S <;> by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [hS, h1, h2]
        · have := hY_bnd i; have := hZ_bnd j; have := hA_bnd T₂ i; have := hB_bnd T₂ j
          have : j.val < i.val := hij; constructor <;> intro _ <;> omega
      · intro i j
        rcases lt_trichotomy i j with hij | rfl | hij
        · have := hY_bnd i; have := hZ_bnd j; have := hA_bnd T₂ i; have := hB_bnd T₂ j
          have : i.val < j.val := hij; constructor <;> intro _ <;> omega
        · dsimp [Y, Z, blockA, blockB]
          by_cases hS : i ∈ S <;> by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [hS, h1, h2]
        · have := hY_bnd i; have := hZ_bnd j; have := hA_bnd T₂ i; have := hB_bnd T₂ j
          have : j.val < i.val := hij; constructor <;> intro _ <;> omega
    have hXZ : lt X Z := H.trans hXY hYZ
    change lt (blockA S (T₁ ∩ T₂)) (blockB S (T₁ ∩ T₂))
    rw [H.same_orderType (f₁ := blockA S (T₁ ∩ T₂)) (g₁ := blockB S (T₁ ∩ T₂)) (f₂ := X) (g₂ := Z)]
    · exact hXZ
    · intro i j
      rcases lt_trichotomy i j with hij | rfl | hij
      · have := hX_bnd i; have := hZ_bnd j; have := hA_bnd (T₁ ∩ T₂) i; have := hB_bnd (T₁ ∩ T₂) j
        have : i.val < j.val := hij; constructor <;> intro _ <;> omega
      · dsimp [X, Z, blockA, blockB]
        by_cases hS : i ∈ S <;> by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [hS, h1, h2]
      · have := hX_bnd i; have := hZ_bnd j; have := hA_bnd (T₁ ∩ T₂) i; have := hB_bnd (T₁ ∩ T₂) j
        have : j.val < i.val := hij; constructor <;> intro _ <;> omega
    · intro i j
      rcases lt_trichotomy i j with hij | rfl | hij
      · have := hX_bnd i; have := hZ_bnd j; have := hA_bnd (T₁ ∩ T₂) i; have := hB_bnd (T₁ ∩ T₂) j
        have : i.val < j.val := hij; constructor <;> intro _ <;> omega
      · dsimp [X, Z, blockA, blockB]
        by_cases hS : i ∈ S <;> by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [hS, h1, h2]
      · have := hX_bnd i; have := hZ_bnd j; have := hA_bnd (T₁ ∩ T₂) i; have := hB_bnd (T₁ ∩ T₂) j
        have : j.val < i.val := hij; constructor <;> intro _ <;> omega
  -- By induction on `|T|`, any `T ⊆ S` with `W T` contains a singleton `{i₀}` with `W {i₀}`.
  have hmin : ∀ n, ∀ T : Finset (Fin r), T.card = n → T ⊆ S → W T → ∃ i₀ ∈ T, W {i₀} := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hcard hsub hWT
      by_cases hn : n = 0
      · subst hn; rw [Finset.card_eq_zero.mp hcard] at hWT; exact (hW_empty hWT).elim
      · by_cases hn1 : n = 1
        · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp (hcard.trans hn1)
          exact ⟨i₀, Finset.mem_singleton_self i₀, hWT⟩
        · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
          let T₁ : Finset (Fin r) := {a}
          let T₂ : Finset (Fin r) := T.erase a
          by_cases h1 : W T₁
          · exact ⟨a, ha, h1⟩
          · -- Since `¬ W {a}`, we have `W (S \ {a})` by trichotomy, hence `W (T ∩ (S \ {a})) = W (T.erase a)`!
            have hcomp : W (S.erase a) := by
              have hne : blockA S {a} ≠ blockB S {a} := by
                intro heq
                have hval := congrArg (fun x : Inc r => x.val a) heq
                dsimp [blockA, blockB] at hval
                simp [hsub ha] at hval
              have hba : lt (blockB S {a}) (blockA S {a}) := by
                rcases H.trich (blockA S {a}) (blockB S {a}) with h | h | h
                · exact (h1 h).elim
                · exact (hne h).elim
                · exact h
              have hAeq : blockA S (S.erase a) = blockB S {a} := by
                ext j; dsimp [blockA, blockB]
                by_cases hjS : j ∈ S
                · by_cases hja : j = a
                  · subst hja; simp [hjS]
                  · simp [hjS, hja]
                · simp [hjS]
              have hBeq : blockB S (S.erase a) = blockA S {a} := by
                ext j; dsimp [blockA, blockB]
                by_cases hjS : j ∈ S
                · by_cases hja : j = a
                  · subst hja; simp [hjS]
                  · simp [hjS, hja]
                · simp [hjS]
              change lt (blockA S (S.erase a)) (blockB S (S.erase a))
              rw [hAeq, hBeq]; exact hba
            have hT2 : W T₂ := by
              have heq : T ∩ S.erase a = T₂ := by
                ext j; simp only [T₂, Finset.mem_inter, Finset.mem_erase]
                exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, hsub h2⟩⟩
              rw [← heq]
              exact hW_inter hWT hcomp
            have hcard2 : T₂.card < n := by
              rw [← hcard]; exact Finset.card_erase_lt_of_mem ha
            obtain ⟨i₀, hi₀, hWi₀⟩ := ih T₂.card hcard2 T₂ rfl ((Finset.erase_subset a T).trans hsub) hT2
            exact ⟨i₀, Finset.mem_of_mem_erase hi₀, hWi₀⟩
  obtain ⟨i₀, hi₀, hWi₀⟩ := hmin S.card S rfl Finset.Subset.rfl hW_full
  exact ⟨i₀, hi₀, hWi₀⟩

/-- Barrier stretch lemma: if `i₀ ∈ S` is the dictator on `S`, and `f, g : Inc r` agree outside `S`
    with `f i₀ < g i₀`, then `lt f g`. -/
theorem lt_of_dictator_lt {r : ℕ} {lt : Inc r → Inc r → Prop} (H : IsMonoOrdInv lt)
    (S : Finset (Fin r)) {i₀ : Fin r} (hi₀ : i₀ ∈ S)
    (hdict : lt (blockA S {i₀}) (blockB S {i₀}))
    {f g : Inc r}
    (hout : ∀ j : Fin r, j ∉ S → f.val j = g.val j)
    (hlt : f.val i₀ < g.val i₀) :
    lt f g := by
  let M : ℕ := (Finset.univ.sup f.val) + (Finset.univ.sup g.val) + 2
  let K : ℕ := 3 * M + 1
  let B : Finset ℕ := ((Finset.univ.filter (· ∉ S)).image f.val) ∪ {f.val i₀}
  let c : ℕ → ℕ := fun n => (B.filter (· < n)).card
  let φ : ℕ → ℕ := fun n => 3 * n + (4 * K) * c n + K
  have hc_mono : Monotone c := by
    intro a b hab
    exact Finset.card_le_card (fun x hx =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans_le hab⟩)
  have hc_strict : ∀ {a b : ℕ}, a ∈ B → a < b → c a + 1 ≤ c b := by
    intro a b haB hab
    have hsub : insert a (B.filter (· < a)) ⊆ B.filter (· < b) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨haB, hab⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1, (Finset.mem_filter.mp hx').2.trans hab⟩
    have hnot : a ∉ B.filter (· < a) := fun h => (Finset.mem_filter.mp h).2.false
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at this
    exact this
  have hφ_sm : StrictMono φ := by
    intro a b hab
    have hc_le : c a ≤ c b := hc_mono hab.le
    dsimp [φ]
    nlinarith
  -- Step chain `X t` for `t ≤ K`.
  let Xval : ℕ → Fin r → ℕ := fun t j =>
    if j ∉ S then φ (f.val j)
    else if j = i₀ then φ (f.val j) + t
    else φ (f.val j) - t
  have hX_gap : ∀ {t₁ t₂ : ℕ}, t₁ ≤ K → t₂ ≤ K → t₂ ≤ t₁ + 1 →
      ∀ {a b : Fin r}, a < b → Xval t₁ a + 2 ≤ Xval t₂ b := by
    intro t₁ t₂ ht₁ ht₂ ht12 a b hab
    have hfab : f.val a < f.val b := f.prop hab
    have hc_le : c (f.val a) ≤ c (f.val b) := hc_mono hfab.le
    have hbase_a : K ≤ φ (f.val a) := by dsimp [φ]; omega
    have hbase_b : K ≤ φ (f.val b) := by dsimp [φ]; omega
    have hφ_step : φ (f.val a) + 3 ≤ φ (f.val b) := by
      have h4 : 4 * K * c (f.val a) ≤ 4 * K * c (f.val b) := Nat.mul_le_mul_left (4 * K) hc_le
      dsimp [φ]; omega
    have hbar : f.val a ∈ B → φ (f.val a) + 4 * K + 3 ≤ φ (f.val b) := by
      intro haB
      have hc1 : c (f.val a) + 1 ≤ c (f.val b) := hc_strict haB hfab
      have h4 : 4 * K * c (f.val a) + 4 * K ≤ 4 * K * c (f.val b) := by
        calc 4 * K * c (f.val a) + 4 * K = 4 * K * (c (f.val a) + 1) := by ring
          _ ≤ 4 * K * c (f.val b) := Nat.mul_le_mul_left (4 * K) hc1
      dsimp [φ]; omega
    by_cases haS : a ∈ S
    · by_cases hai : a = i₀
      · have haB : f.val a ∈ B := Finset.mem_union_right _ (Finset.mem_singleton.mpr (by rw [hai]))
        have hgap := hbar haB
        have hXa : Xval t₁ a = φ (f.val a) + t₁ := by dsimp [Xval]; simp [hai, hi₀]
        have hXb : φ (f.val b) - t₂ ≤ Xval t₂ b := by dsimp [Xval]; split_ifs <;> omega
        omega
      · have hXa : Xval t₁ a = φ (f.val a) - t₁ := by dsimp [Xval]; simp [haS, hai]
        have hXb : φ (f.val b) - t₂ ≤ Xval t₂ b := by dsimp [Xval]; split_ifs <;> omega
        omega
    · have haB : f.val a ∈ B :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, haS⟩))
      have hgap := hbar haB
      have hXa : Xval t₁ a = φ (f.val a) := by dsimp [Xval]; simp [haS]
      have hXb : φ (f.val b) - t₂ ≤ Xval t₂ b := by dsimp [Xval]; split_ifs <;> omega
      omega
  have hX_sm : ∀ t ≤ K, StrictMono (Xval t) := fun t ht _ _ hab => by
    have := hX_gap ht ht (Nat.le_succ t) hab; omega
  let X : (t : ℕ) → t ≤ K → Inc r := fun t ht => ⟨Xval t, hX_sm t ht⟩
  -- Each step `X t ≺ X (t + 1)` has the exact same joint order type as `(blockA S {i₀}, blockB S {i₀})`.
  have hstep : ∀ t (ht : t + 1 ≤ K), lt (X t (by omega)) (X (t + 1) ht) := by
    intro t ht
    have ht0 : t ≤ K := by omega
    rw [H.same_orderType (f₂ := blockA S {i₀}) (g₂ := blockB S {i₀})]
    · exact hdict
    · intro a b
      rcases lt_trichotomy a b with hab | rfl | hab
      · have hgap := hX_gap ht0 ht le_rfl hab
        have hblt : (blockA S {i₀}).val a < (blockB S {i₀}).val b := by
          have : a.val < b.val := hab; dsimp [blockA, blockB]; split_ifs <;> omega
        exact ⟨fun _ => hblt, fun _ => by dsimp [X]; omega⟩
      · dsimp [X, Xval, blockA, blockB]
        by_cases haS : a ∈ S
        · by_cases hai : a = i₀
          · subst hai; simp [haS]
          · have hbase : φ (f.val a) ≥ K := by dsimp [φ]; omega
            simp [haS, hai]; omega
        · simp [haS]
      · have hgap := hX_gap ht ht0 (by omega) hab
        have hbnlt : ¬ (blockA S {i₀}).val a < (blockB S {i₀}).val b := by
          have : b.val < a.val := hab; dsimp [blockA, blockB]; split_ifs <;> omega
        exact ⟨fun h => by dsimp [X] at h; omega, fun h => (hbnlt h).elim⟩
    · intro a b
      rcases lt_trichotomy a b with hab | rfl | hab
      · have hgap := hX_gap ht0 ht le_rfl hab
        have hbnlt : ¬ (blockB S {i₀}).val b < (blockA S {i₀}).val a := by
          have : a.val < b.val := hab; dsimp [blockA, blockB]; split_ifs <;> omega
        exact ⟨fun h => by dsimp [X] at h; omega, fun h => (hbnlt h).elim⟩
      · dsimp [X, Xval, blockA, blockB]
        by_cases haS : a ∈ S
        · by_cases hai : a = i₀
          · subst hai; simp [haS]
          · have hbase : φ (f.val a) ≥ K := by dsimp [φ]; omega
            simp [haS, hai]; omega
        · simp [haS]
      · have hgap := hX_gap ht ht0 (by omega) hab
        have hblt : (blockB S {i₀}).val b < (blockA S {i₀}).val a := by
          have : b.val < a.val := hab; dsimp [blockA, blockB]; split_ifs <;> omega
        exact ⟨fun _ => hblt, fun _ => by dsimp [X]; omega⟩
  -- Chain `X 0 ≺ X K`.
  have hchain : ∀ t (ht : t ≤ K), 0 < t → lt (X 0 (Nat.zero_le K)) (X t ht) := by
    intro t
    induction t with
    | zero => intro _ h; exact (Nat.lt_irrefl 0 h).elim
    | succ t ih =>
      intro ht _
      by_cases ht0 : t = 0
      · subst ht0; exact hstep 0 ht
      · exact H.trans (ih (by omega) (by omega)) (hstep t ht)
  have h0K : lt (X 0 (Nat.zero_le K)) (X K le_rfl) := hchain K le_rfl (by omega)
  have hX0 : X 0 (Nat.zero_le K) = compInc φ hφ_sm f := by
    ext j; dsimp [X, Xval, compInc]; split_ifs <;> simp
  -- Show `X K ≤ compInc φ hφ_sm g` pointwise.
  have hXK_le : ∀ j : Fin r, (X K le_rfl).val j ≤ (compInc φ hφ_sm g).val j := by
    intro j
    have hcf_le_cg : c (f.val j) ≤ c (g.val j) := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxB, hxlt⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxB, ?_⟩
      rcases Finset.mem_union.mp hxB with hxS | hx0
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxS
        have huS : u ∉ S := (Finset.mem_filter.mp hu).2
        have huj : u < j := f.prop.lt_iff_lt.mp hxlt
        rw [hout u huS]
        exact g.prop huj
      · rw [Finset.mem_singleton.mp hx0] at hxlt ⊢
        have hi0j : i₀ < j := f.prop.lt_iff_lt.mp hxlt
        exact hlt.trans (g.prop hi0j)
    dsimp [X, Xval, compInc]
    by_cases hjS : j ∈ S
    · by_cases hji : j = i₀
      · subst hji
        simp only [hjS, not_true_eq_false, ↓reduceIte]
        have hB0 : f.val j ∈ B := Finset.mem_union_right _ (Finset.mem_singleton_self _)
        have hc1 : c (f.val j) + 1 ≤ c (g.val j) := hc_strict hB0 hlt
        have h4 : 4 * K * c (f.val j) + 4 * K ≤ 4 * K * c (g.val j) := by
          calc 4 * K * c (f.val j) + 4 * K = 4 * K * (c (f.val j) + 1) := by ring
            _ ≤ 4 * K * c (g.val j) := Nat.mul_le_mul_left (4 * K) hc1
        dsimp [φ]; omega
      · simp only [hjS, not_true_eq_false, ↓reduceIte, hji]
        have hfle : f.val j ≤ Finset.univ.sup f.val := Finset.le_sup (f := f.val) (Finset.mem_univ j)
        have h4 : 4 * K * c (f.val j) ≤ 4 * K * c (g.val j) := Nat.mul_le_mul_left (4 * K) hcf_le_cg
        dsimp [φ, K, M] at *; omega
    · simp only [hjS, not_false_eq_true, ↓reduceIte]
      rw [hout j hjS]
  rw [← H.ordInv hφ_sm, ← hX0]
  exact H.le_mono h0K hXK_le

/-- **Single-Component Classification Theorem**:
    Every monotone, order-invariant strict linear order on `Inc r` is the exact lexicographic
    order with respect to a permutation `π : Equiv.Perm (Fin r)`. -/
theorem classify_single_order {r : ℕ} {lt : Inc r → Inc r → Prop} (H : IsMonoOrdInv lt) :
    ∃ π : Equiv.Perm (Fin r),
      ∀ f g : Inc r, lt f g ↔
        ∃ k : Fin r, (∀ j : Fin r, j < k → f.val (π j) = g.val (π j)) ∧ f.val (π k) < g.val (π k) := by
  -- Construct `π` inductively by extracting the dictator on the remaining active coordinates.
  have hbuild : ∀ (n : ℕ) (S : Finset (Fin r)), S.card = n →
      ∃ L : List (Fin r), L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧
        ∀ f g : Inc r, (∀ j, j ∉ S → f.val j = g.val j) →
          (lt f g ↔ ∃ k : Fin L.length,
            (∀ j : Fin L.length, j < k → f.val (L.get j) = g.val (L.get j)) ∧
            f.val (L.get k) < g.val (L.get k)) := by
    intro n
    induction n with
    | zero =>
      intro S hcard
      have hSe : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hSe
      refine ⟨[], List.nodup_nil, by simp, fun f g hout => ?_⟩
      have hfg : f = g := Subtype.ext (funext fun j => hout j (Finset.notMem_empty j))
      subst hfg
      simp [H.irrefl]
    | succ n ih =>
      intro S hcard
      obtain ⟨i₀, hi₀S, hdict⟩ := exists_dictator_on H S (Finset.card_pos.mp (by omega))
      have hcard' : (S.erase i₀).card = n := by
        rw [Finset.card_erase_of_mem hi₀S, hcard]; omega
      obtain ⟨L', hnodup', hmem', hspec'⟩ := ih (S.erase i₀) hcard'
      have hi₀_not : i₀ ∉ L' := by
        rw [hmem']; exact Finset.notMem_erase i₀ S
      refine ⟨i₀ :: L', List.nodup_cons.mpr ⟨hi₀_not, hnodup'⟩, ?_, ?_⟩
      · intro x
        simp only [List.mem_cons, hmem', Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, hxS⟩)
          · exact hi₀S
          · exact hxS
        · intro hxS
          by_cases hxi : x = i₀
          · exact Or.inl hxi
          · exact Or.inr ⟨hxi, hxS⟩
      · intro f g hout
        rcases lt_trichotomy (f.val i₀) (g.val i₀) with hlt | heq | hgt
        · constructor
          · intro _
            exact ⟨⟨0, Nat.zero_lt_succ _⟩, fun j hj => (Nat.not_lt_zero _ hj).elim, hlt⟩
          · intro _
            exact lt_of_dictator_lt H S hi₀S hdict hout hlt
        · have hout' : ∀ j, j ∉ S.erase i₀ → f.val j = g.val j := by
            intro j hj
            by_cases hji : j = i₀
            · subst hji; exact heq
            · exact hout j (fun hjS => hj (Finset.mem_erase.mpr ⟨hji, hjS⟩))
          rw [hspec' f g hout']
          constructor
          · rintro ⟨k, hk_eq, hk_lt⟩
            refine ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, ?_, hk_lt⟩
            intro j hj
            rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
            · have : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj0
              subst this; exact heq
            · have hj_lt : j.val < k.val + 1 := hj
              let j' : Fin L'.length := ⟨j.val - 1, by omega⟩
              have hj' : j' < k := by show j.val - 1 < k.val; omega
              have hget : (i₀ :: L').get j = L'.get j' := by
                have : j = j'.succ := Fin.ext (by simp [j']; omega)
                rw [this]; rfl
              rw [hget]
              exact hk_eq j' hj'
          · rintro ⟨k, hk_eq, hk_lt⟩
            rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
            · have : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
              subst this; exact (lt_irrefl _ (heq ▸ hk_lt)).elim
            · have hk_lt_len : k.val < L'.length + 1 := k.isLt
              let k' : Fin L'.length := ⟨k.val - 1, by omega⟩
              have hkget : (i₀ :: L').get k = L'.get k' := by
                have : k = k'.succ := Fin.ext (by simp [k']; omega)
                rw [this]; rfl
              refine ⟨k', ?_, hkget ▸ hk_lt⟩
              intro j hj
              have hj_lt : j.val < k.val - 1 := hj
              have hget : L'.get j = (i₀ :: L').get j.succ := rfl
              rw [hget]
              exact hk_eq j.succ (by show j.val + 1 < k.val; omega)
        · have hgf : lt g f := lt_of_dictator_lt H S hi₀S hdict (fun j hj => (hout j hj).symm) hgt
          constructor
          · intro hfg; exact (H.asym hfg hgf).elim
          · rintro ⟨k, hk_eq, hk_lt⟩
            rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
            · have : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
              subst this; exact (hgt.trans hk_lt).false.elim
            · have h0 := hk_eq ⟨0, Nat.zero_lt_succ _⟩ hkpos
              exact (hgt.ne' h0).elim
  obtain ⟨L, hnodup, hmem, hspec⟩ := hbuild r Finset.univ (by simp)
  have hlen : L.length = r := by
    have h1 : L.toFinset = Finset.univ := by ext x; simp [hmem]
    rw [← List.toFinset_card_of_nodup hnodup, h1, Finset.card_fin]
  let e : Fin r ≃ Fin L.length := finCongr hlen.symm
  let f_perm : Fin r → Fin r := fun k => L.get (e k)
  have hinj : Function.Injective f_perm := by
    intro a b hab
    exact e.injective ((List.nodup_iff_injective_get.mp hnodup) hab)
  let π : Equiv.Perm (Fin r) := Equiv.ofBijective f_perm (Finite.injective_iff_bijective.mp hinj)
  refine ⟨π, fun f g => ?_⟩
  rw [hspec f g (fun j hj => (hj (Finset.mem_univ j)).elim)]
  constructor
  · rintro ⟨k, hk_eq, hk_lt⟩
    refine ⟨e.symm k, ?_, ?_⟩
    · intro j hj
      have hej : e j < k := by show j.val < k.val; exact hj
      exact hk_eq (e j) hej
    · change f.val (L.get (e (e.symm k))) < g.val (L.get (e (e.symm k)))
      simpa using hk_lt
  · rintro ⟨k, hk_eq, hk_lt⟩
    refine ⟨e k, ?_, hk_lt⟩
    intro j hj
    have hej : e.symm j < k := by show j.val < k.val; exact hj
    have := hk_eq (e.symm j) hej
    change f.val (L.get (e (e.symm j))) = g.val (L.get (e (e.symm j))) at this
    simpa using this

end SingleComponentClassification

/-! ### Section 2: Multi-Component Classification (`classify_multi_order`) -/

/-- A strict linear order on `Σ c : Fin m, Inc (r c)` that is monotone within each component
    and invariant under all strictly increasing `φ : ℕ → ℕ`. -/
structure IsMultiMonoOrdInv {m : ℕ} {r : Fin m → ℕ}
    (lt : (Σ c : Fin m, Inc (r c)) → (Σ c : Fin m, Inc (r c)) → Prop) : Prop where
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  total : ∀ x y, lt x y ∨ x = y ∨ lt y x
  mono : ∀ (c : Fin m) {f g : Inc (r c)}, (∀ i, f.val i ≤ g.val i) → f ≠ g → lt ⟨c, f⟩ ⟨c, g⟩
  ordInv : ∀ {φ : ℕ → ℕ} (hφ : StrictMono φ) (c d : Fin m) (f : Inc (r c)) (g : Inc (r d)),
    lt ⟨c, compInc φ hφ f⟩ ⟨d, compInc φ hφ g⟩ ↔ lt ⟨c, f⟩ ⟨d, g⟩

theorem IsMultiMonoOrdInv.asym {m : ℕ} {r : Fin m → ℕ}
    {lt : (Σ c : Fin m, Inc (r c)) → (Σ c : Fin m, Inc (r c)) → Prop}
    (H : IsMultiMonoOrdInv lt) {x y} (h : lt x y) : ¬ lt y x :=
  fun h' => H.irrefl x (H.trans h h')

theorem IsMultiMonoOrdInv.restrict {m : ℕ} {r : Fin m → ℕ}
    {lt : (Σ c : Fin m, Inc (r c)) → (Σ c : Fin m, Inc (r c)) → Prop}
    (H : IsMultiMonoOrdInv lt) (c : Fin m) :
    IsMonoOrdInv (fun f g : Inc (r c) => lt ⟨c, f⟩ ⟨c, g⟩) where
  irrefl f := H.irrefl ⟨c, f⟩
  trans h1 h2 := H.trans h1 h2
  trich f g := by
    rcases H.total ⟨c, f⟩ ⟨c, g⟩ with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by cases h; rfl))
    · exact Or.inr (Or.inr h)
  mono hle hne := H.mono c hle hne
  ordInv hφ f g := H.ordInv hφ c c f g

theorem IsMultiMonoOrdInv.same_orderType {m : ℕ} {r : Fin m → ℕ}
    {lt : (Σ c : Fin m, Inc (r c)) → (Σ c : Fin m, Inc (r c)) → Prop}
    (H : IsMultiMonoOrdInv lt) {c d : Fin m}
    {f₁ f₂ : Inc (r c)} {g₁ g₂ : Inc (r d)}
    (hfg : ∀ i j, f₁.val i < g₁.val j ↔ f₂.val i < g₂.val j)
    (hgf : ∀ i j, g₁.val j < f₁.val i ↔ g₂.val j < f₂.val i) :
    lt ⟨c, f₁⟩ ⟨d, g₁⟩ ↔ lt ⟨c, f₂⟩ ⟨d, g₂⟩ := by
  obtain ⟨f₀, g₀, φ₁, hφ₁, φ₂, hφ₂, hf₁, hg₁, hf₂, hg₂⟩ :=
    exists_common_compression f₁ g₁ f₂ g₂ hfg hgf
  rw [← hf₁, ← hg₁, H.ordInv hφ₁, ← H.ordInv hφ₂ c d f₀ g₀, hf₂, hg₂]

/-- Position of `i : Fin (r c)` among the gaps created by `{π c t | t < k}`. -/
def gapPos {m : ℕ} {r : Fin m → ℕ} (π : ∀ c, Equiv.Perm (Fin (r c)))
    (c : Fin m) (k : ℕ) (i : Fin (r c)) : ℕ :=
  (Finset.univ.filter (fun t : Fin (r c) => t.val < k ∧ π c t < i)).card

/-- Two tuples `f : Inc (r c)` and `g : Inc (r d)` agree on the first `k` coordinates
    ordered by `π c` and `π d`. -/
def AgreePrefix {m : ℕ} {r : Fin m → ℕ} (π : ∀ c, Equiv.Perm (Fin (r c)))
    (k : ℕ) (c d : Fin m) (f : Inc (r c)) (g : Inc (r d)) : Prop :=
  ∀ (t : ℕ) (htc : t < r c) (htd : t < r d), t < k → f.val (π c ⟨t, htc⟩) = g.val (π d ⟨t, htd⟩)

/-- Components `c` and `d` both have length `≥ k` and the same relative ordering on their
    first `k` coordinates under `π`. -/
def SamePrefixType {m : ℕ} {r : Fin m → ℕ} (π : ∀ c, Equiv.Perm (Fin (r c)))
    (k : ℕ) (c d : Fin m) : Prop :=
  (k ≤ r c ∧ k ≤ r d) ∧
    ∀ (t₁ t₂ : ℕ) (h1c : t₁ < r c) (h2c : t₂ < r c) (h1d : t₁ < r d) (h2d : t₂ < r d),
      t₁ < k → t₂ < k → (π c ⟨t₁, h1c⟩ < π c ⟨t₂, h2c⟩ ↔ π d ⟨t₁, h1d⟩ < π d ⟨t₂, h2d⟩)

theorem SamePrefixType.refl {m : ℕ} {r : Fin m → ℕ} (π : ∀ c, Equiv.Perm (Fin (r c)))
    {k : ℕ} {c : Fin m} (hk : k ≤ r c) : SamePrefixType π k c c :=
  ⟨⟨hk, hk⟩, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem SamePrefixType.symm {m : ℕ} {r : Fin m → ℕ} {π : ∀ c, Equiv.Perm (Fin (r c))}
    {k : ℕ} {c d : Fin m} (h : SamePrefixType π k c d) : SamePrefixType π k d c :=
  ⟨⟨h.1.2, h.1.1⟩, fun t₁ t₂ h1d h2d h1c h2c ht1 ht2 => (h.2 t₁ t₂ h1c h2c h1d h2d ht1 ht2).symm⟩

theorem SamePrefixType.trans {m : ℕ} {r : Fin m → ℕ} {π : ∀ c, Equiv.Perm (Fin (r c))}
    {k : ℕ} {c d e : Fin m} (h1 : SamePrefixType π k c d) (h2 : SamePrefixType π k d e) :
    SamePrefixType π k c e :=
  ⟨⟨h1.1.1, h2.1.2⟩, fun t₁ t₂ h1c h2c h1e h2e ht1 ht2 =>
    (h1.2 t₁ t₂ h1c h2c (lt_of_lt_of_le ht1 h1.1.2) (lt_of_lt_of_le ht2 h1.1.2) ht1 ht2).trans
      (h2.2 t₁ t₂ (lt_of_lt_of_le ht1 h1.1.2) (lt_of_lt_of_le ht2 h1.1.2) h1e h2e ht1 ht2)⟩

theorem gapPos_eq_of_samePrefixType {m : ℕ} {r : Fin m → ℕ} {π : ∀ c, Equiv.Perm (Fin (r c))}
    {k : ℕ} {c d : Fin m} (h : SamePrefixType π k c d)
    {t : ℕ} (ht : t < k) (htc : t < r c) (htd : t < r d) :
    gapPos π c k (π c ⟨t, htc⟩) = gapPos π d k (π d ⟨t, htd⟩) := by
  unfold gapPos
  apply Finset.card_bij (fun (u : Fin (r c)) hu =>
    (⟨u.val, lt_of_lt_of_le (Finset.mem_filter.mp hu).2.1 h.1.2⟩ : Fin (r d)))
  · intro u hu
    obtain ⟨_, huk, hult⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk,
      (h.2 u.val t u.isLt htc (lt_of_lt_of_le huk h.1.2) htd huk ht).mp hult⟩
  · intro u₁ _ u₂ _ heq
    exact Fin.ext (congrArg (fun x : Fin (r d) => x.val) heq)
  · intro v hv
    obtain ⟨_, hvk, hvlt⟩ := Finset.mem_filter.mp hv
    refine ⟨⟨v.val, lt_of_lt_of_le hvk h.1.1⟩, ?_, Fin.ext rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvk,
      (h.2 v.val t (lt_of_lt_of_le hvk h.1.1) htc v.isLt htd hvk ht).mpr hvlt⟩

theorem samePrefixType_succ_of_gapPos_eq {m : ℕ} {r : Fin m → ℕ} {π : ∀ c, Equiv.Perm (Fin (r c))}
    {k : ℕ} {c d : Fin m} (h : SamePrefixType π k c d)
    (hkc : k < r c) (hkd : k < r d)
    (hgap : gapPos π c k (π c ⟨k, hkc⟩) = gapPos π d k (π d ⟨k, hkd⟩)) :
    SamePrefixType π (k + 1) c d := by
  -- Helper: for any `t < k`, `π c t < π c k ↔ gapPos c k (π c t) < gapPos c k (π c k)`.
  have hlt_iff_gap : ∀ (e : Fin m) (hke : k < r e) (t : ℕ) (ht : t < k) (hte : t < r e),
      π e ⟨t, hte⟩ < π e ⟨k, hke⟩ ↔ gapPos π e k (π e ⟨t, hte⟩) < gapPos π e k (π e ⟨k, hke⟩) := by
    intro e hke t ht hte
    constructor
    · intro hlt
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun u hu => ?_, fun heq => ?_⟩
      · obtain ⟨_, huk, hult⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk, hult.trans hlt⟩
      · have hmem : (⟨t, hte⟩ : Fin (r e)) ∈ Finset.univ.filter (fun u : Fin (r e) => u.val < k ∧ π e u < π e ⟨k, hke⟩) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hlt⟩
        rw [← heq] at hmem
        exact (Finset.mem_filter.mp hmem).2.2.false
    · intro hcard
      by_contra hnot
      have hgt : π e ⟨k, hke⟩ < π e ⟨t, hte⟩ := by
        rcases lt_trichotomy (π e ⟨k, hke⟩) (π e ⟨t, hte⟩) with h1 | h1 | h1
        · exact h1
        · have : (⟨k, hke⟩ : Fin (r e)) = ⟨t, hte⟩ := (π e).injective h1
          have : k = t := congrArg Fin.val this
          omega
        · exact (hnot h1).elim
      have hsub : Finset.univ.filter (fun u : Fin (r e) => u.val < k ∧ π e u < π e ⟨k, hke⟩) ⊆
          Finset.univ.filter (fun u : Fin (r e) => u.val < k ∧ π e u < π e ⟨t, hte⟩) := by
        intro u hu
        obtain ⟨_, huk, hult⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk, hult.trans hgt⟩
      have := Finset.card_le_card hsub
      exact (lt_of_lt_of_le hcard this).false
  refine ⟨⟨hkc, hkd⟩, fun t₁ t₂ h1c h2c h1d h2d ht1 ht2 => ?_⟩
  by_cases h1 : t₁ < k
  · by_cases h2 : t₂ < k
    · exact h.2 t₁ t₂ h1c h2c h1d h2d h1 h2
    · have ht2eq : t₂ = k := by omega
      subst ht2eq
      rw [hlt_iff_gap c h2c t₁ h1 h1c, hlt_iff_gap d h2d t₁ h1 h1d,
        gapPos_eq_of_samePrefixType h h1 h1c h1d, hgap]
  · have ht1eq : t₁ = k := by omega
    subst t₁
    by_cases h2 : t₂ < k
    · have hne_c : π c ⟨k, h1c⟩ ≠ π c ⟨t₂, h2c⟩ := fun heq => by
        have hval : (⟨k, h1c⟩ : Fin (r c)).val = (⟨t₂, h2c⟩ : Fin (r c)).val :=
          congrArg Fin.val ((π c).injective heq)
        dsimp only at hval; omega
      have hne_d : π d ⟨k, h1d⟩ ≠ π d ⟨t₂, h2d⟩ := fun heq => by
        have hval : (⟨k, h1d⟩ : Fin (r d)).val = (⟨t₂, h2d⟩ : Fin (r d)).val :=
          congrArg Fin.val ((π d).injective heq)
        dsimp only at hval; omega
      rw [show (π c ⟨k, h1c⟩ < π c ⟨t₂, h2c⟩) ↔ ¬ (π c ⟨t₂, h2c⟩ < π c ⟨k, h1c⟩) from
            ⟨fun hlt hgt => (hlt.trans hgt).false, fun hnot => lt_of_le_of_ne (not_lt.mp hnot) hne_c⟩,
          show (π d ⟨k, h1d⟩ < π d ⟨t₂, h2d⟩) ↔ ¬ (π d ⟨t₂, h2d⟩ < π d ⟨k, h1d⟩) from
            ⟨fun hlt hgt => (hlt.trans hgt).false, fun hnot => lt_of_le_of_ne (not_lt.mp hnot) hne_d⟩,
          hlt_iff_gap c h1c t₂ h2 h2c, hlt_iff_gap d h1d t₂ h2 h2d,
          gapPos_eq_of_samePrefixType h h2 h2c h2d, hgap]
    · have ht2eq : t₂ = k := by omega
      subst t₂
      simp

/-- Canonical strictly increasing tuple on `Inc (r c)` whose first `k` coordinates under `π c`
    sit at `(gapPos + 1) * step` and whose remaining coordinates sit in slot `tag ∈ {0..4}`
    of their gap. -/
def canonInc {m : ℕ} {r : Fin m → ℕ} (π : ∀ c, Equiv.Perm (Fin (r c)))
    (c : Fin m) (k : ℕ) (R : ℕ) (hR : r c ≤ R) (tag : ℕ) (htag : tag < 5) : Inc (r c) :=
  let step : ℕ := 10 * (R + 1)
  ⟨fun i =>
    let q := gapPos π c k i
    if ((π c).symm i).val < k then (q + 1) * step
    else q * step + (tag + 1) * (R + 1) + i.val + 1, by
    intro a b hab
    dsimp only [step]
    have hq_le : gapPos π c k a ≤ gapPos π c k b := by
      apply Finset.card_le_card
      intro u hu
      obtain ⟨_, huk, hult⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk, hult.trans hab⟩
    have hq_lt_of_pref : ((π c).symm a).val < k → gapPos π c k a + 1 ≤ gapPos π c k b := by
      intro ha
      have hsub : insert ((π c).symm a) (Finset.univ.filter (fun u : Fin (r c) => u.val < k ∧ π c u < a)) ⊆
          Finset.univ.filter (fun u : Fin (r c) => u.val < k ∧ π c u < b) := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, by simpa using hab⟩
        · obtain ⟨_, huk, hult⟩ := Finset.mem_filter.mp hu'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk, hult.trans hab⟩
      have hnot : (π c).symm a ∉ Finset.univ.filter (fun u : Fin (r c) => u.val < k ∧ π c u < a) := by
        intro hmem; have := (Finset.mem_filter.mp hmem).2.2; simp at this
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at this
      exact this
    have ha_lt : a.val < R + 1 := by omega
    have hb_lt : b.val < R + 1 := by omega
    have hab_val : a.val < b.val := hab
    by_cases ha : ((π c).symm a).val < k
    · have hq1 := hq_lt_of_pref ha
      have hmul : (gapPos π c k a + 1) * (10 * (R + 1)) ≤ gapPos π c k b * (10 * (R + 1)) :=
        Nat.mul_le_mul_right _ hq1
      by_cases hb : ((π c).symm b).val < k
      · simp only [ha, hb, ↓reduceIte]
        have : (gapPos π c k b + 1) * (10 * (R + 1)) = gapPos π c k b * (10 * (R + 1)) + 10 * (R + 1) := by ring
        omega
      · simp only [ha, hb, ↓reduceIte]
        omega
    · have hmul : gapPos π c k a * (10 * (R + 1)) ≤ gapPos π c k b * (10 * (R + 1)) :=
        Nat.mul_le_mul_right _ hq_le
      have hslot : (tag + 1) * (R + 1) + a.val + 1 < 10 * (R + 1) := by nlinarith
      by_cases hb : ((π c).symm b).val < k
      · simp only [ha, hb, ↓reduceIte]
        have : (gapPos π c k b + 1) * (10 * (R + 1)) = gapPos π c k b * (10 * (R + 1)) + 10 * (R + 1) := by ring
        omega
      · simp only [ha, hb, ↓reduceIte]
        rcases eq_or_lt_of_le hq_le with hqeq | hqlt
        · rw [hqeq]; omega
        · have hmul2 : (gapPos π c k a + 1) * (10 * (R + 1)) ≤ gapPos π c k b * (10 * (R + 1)) :=
            Nat.mul_le_mul_right _ hqlt
          have : (gapPos π c k a + 1) * (10 * (R + 1)) = gapPos π c k a * (10 * (R + 1)) + 10 * (R + 1) := by ring
          omega⟩

theorem canonInc_agreePrefix {m : ℕ} {r : Fin m → ℕ} (π : ∀ c, Equiv.Perm (Fin (r c)))
    {k : ℕ} {c d : Fin m} (h : SamePrefixType π k c d)
    {R : ℕ} (hRc : r c ≤ R) (hRd : r d ≤ R)
    {t₁ t₂ : ℕ} (ht₁ : t₁ < 5) (ht₂ : t₂ < 5) :
    AgreePrefix π k c d (canonInc π c k R hRc t₁ ht₁) (canonInc π d k R hRd t₂ ht₂) := by
  intro t htc htd htk
  dsimp [canonInc]
  simp only [Equiv.symm_apply_apply, htk, ↓reduceIte]
  rw [gapPos_eq_of_samePrefixType h htk htc htd]

theorem canonInc_lt_of_tag_lt {m : ℕ} {r : Fin m → ℕ} (π : ∀ c, Equiv.Perm (Fin (r c)))
    {k : ℕ} {c d : Fin m} (hkc : k < r c) (hkd : k < r d)
    (hgap : gapPos π c k (π c ⟨k, hkc⟩) = gapPos π d k (π d ⟨k, hkd⟩))
    {R : ℕ} (hRc : r c ≤ R) (hRd : r d ≤ R)
    {t₁ t₂ : ℕ} (ht₁ : t₁ < 5) (ht₂ : t₂ < 5) (ht12 : t₁ < t₂) :
    (canonInc π c k R hRc t₁ ht₁).val (π c ⟨k, hkc⟩) <
      (canonInc π d k R hRd t₂ ht₂).val (π d ⟨k, hkd⟩) := by
  dsimp [canonInc]
  simp only [Equiv.symm_apply_apply, lt_irrefl, ↓reduceIte]
  rw [hgap]
  have h1 : (π c ⟨k, hkc⟩).val < R + 1 := by omega
  have h2 : (t₁ + 1) * (R + 1) + (R + 1) ≤ (t₂ + 1) * (R + 1) := by
    calc (t₁ + 1) * (R + 1) + (R + 1) = (t₁ + 2) * (R + 1) := by ring
      _ ≤ (t₂ + 1) * (R + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Strictly increasing gap-stretching map that pins every `p ∈ P` to `(rank(p) + 1) * 100B`
    and shifts every non-member `n ≤ M` in gap `q` by `δ q + 2n + 1`. -/
def gapStretch (P : Finset ℕ) (M B : ℕ) (δ : ℕ → ℕ) (n : ℕ) : ℕ :=
  let q := (P.filter (· < n)).card
  if n ≤ M then
    if n ∈ P then (q + 1) * (100 * B)
    else q * (100 * B) + δ q + 2 * n + 1
  else
    (P.card + 2) * (100 * B) + n

theorem gapStretch_strictMono (P : Finset ℕ) (M B : ℕ) (δ : ℕ → ℕ)
    (hB : 10 * (M + 1) ≤ B) (hδ : ∀ q, B ≤ δ q ∧ δ q ≤ 50 * B) :
    StrictMono (gapStretch P M B δ) := by
  intro a b hab
  unfold gapStretch
  dsimp only
  have hqa_le_card : (P.filter (· < a)).card ≤ P.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hqa_le_qb : (P.filter (· < a)).card ≤ (P.filter (· < b)).card :=
    Finset.card_le_card (fun x hx =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hab⟩)
  have hqa_lt_qb : a ∈ P → (P.filter (· < a)).card + 1 ≤ (P.filter (· < b)).card := by
    intro haP
    have hsub : insert a (P.filter (· < a)) ⊆ P.filter (· < b) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨haP, hab⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1, (Finset.mem_filter.mp hx').2.trans hab⟩
    have hnot : a ∉ P.filter (· < a) := fun h => (Finset.mem_filter.mp h).2.false
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at this
    exact this
  by_cases hbM : b ≤ M
  · have haM : a ≤ M := by omega
    simp only [haM, hbM, ↓reduceIte]
    have hδa := hδ (P.filter (· < a)).card
    have hδb := hδ (P.filter (· < b)).card
    by_cases haP : a ∈ P
    · have hq1 := hqa_lt_qb haP
      have hmul : ((P.filter (· < a)).card + 1) * (100 * B) ≤ (P.filter (· < b)).card * (100 * B) :=
        Nat.mul_le_mul_right _ hq1
      by_cases hbP : b ∈ P
      · simp only [haP, hbP, ↓reduceIte]
        have : ((P.filter (· < b)).card + 1) * (100 * B) = (P.filter (· < b)).card * (100 * B) + 100 * B := by ring
        omega
      · simp only [haP, hbP, ↓reduceIte]
        omega
    · by_cases hbP : b ∈ P
      · simp only [haP, hbP, ↓reduceIte]
        have hmul : ((P.filter (· < a)).card + 1) * (100 * B) ≤ ((P.filter (· < b)).card + 1) * (100 * B) :=
          Nat.mul_le_mul_right _ (by omega)
        have : ((P.filter (· < a)).card + 1) * (100 * B) = (P.filter (· < a)).card * (100 * B) + 100 * B := by ring
        omega
      · simp only [haP, hbP, ↓reduceIte]
        rcases eq_or_lt_of_le hqa_le_qb with hqeq | hqlt
        · rw [hqeq]; omega
        · have hmul : ((P.filter (· < a)).card + 1) * (100 * B) ≤ (P.filter (· < b)).card * (100 * B) :=
            Nat.mul_le_mul_right _ hqlt
          have : ((P.filter (· < a)).card + 1) * (100 * B) = (P.filter (· < a)).card * (100 * B) + 100 * B := by ring
          omega
  · by_cases haM : a ≤ M
    · simp only [haM, hbM, ↓reduceIte]
      have hδa := hδ (P.filter (· < a)).card
      have hmul : ((P.filter (· < a)).card + 1) * (100 * B) ≤ (P.card + 1) * (100 * B) :=
        Nat.mul_le_mul_right _ (by omega)
      have h1 : ((P.filter (· < a)).card + 1) * (100 * B) = (P.filter (· < a)).card * (100 * B) + 100 * B := by ring
      have h2 : (P.card + 2) * (100 * B) = (P.card + 1) * (100 * B) + 100 * B := by ring
      split_ifs <;> omega
    · simp only [haM, hbM, ↓reduceIte]
      omega

/-- Helper: the prefix image of `f : Inc (r c)` on `< k` has filter-card equal to `gapPos`. -/
theorem prefixImage_filter_card {m : ℕ} {r : Fin m → ℕ} (π : ∀ c, Equiv.Perm (Fin (r c)))
    (c : Fin m) (k : ℕ) (f : Inc (r c)) (i : Fin (r c)) :
    let P := (Finset.univ.filter (fun t : Fin (r c) => t.val < k)).image (fun t => f.val (π c t))
    (P.filter (· < f.val i)).card = gapPos π c k i := by
  intro P
  unfold gapPos
  symm
  apply Finset.card_bij (fun (t : Fin (r c)) _ => f.val (π c t))
  · intro t ht
    obtain ⟨_, htk, hlt⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htk⟩), f.prop hlt⟩
  · intro t₁ _ t₂ _ heq
    exact (π c).injective (f.prop.injective heq)
  · intro x hx
    obtain ⟨hxP, hxlt⟩ := Finset.mem_filter.mp hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hxP
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, (Finset.mem_filter.mp ht).2, f.prop.lt_iff_lt.mp hxlt⟩, rfl⟩

theorem prefixImage_eq_of_agreePrefix {m : ℕ} {r : Fin m → ℕ} {π : ∀ c, Equiv.Perm (Fin (r c))}
    {k : ℕ} {c d : Fin m} {f : Inc (r c)} {g : Inc (r d)}
    (hspt : SamePrefixType π k c d) (hag : AgreePrefix π k c d f g) :
    (Finset.univ.filter (fun t : Fin (r c) => t.val < k)).image (fun t => f.val (π c t)) =
      (Finset.univ.filter (fun t : Fin (r d) => t.val < k)).image (fun t => g.val (π d t)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, htk, rfl⟩
    refine ⟨⟨t.val, lt_of_lt_of_le htk hspt.1.2⟩, htk, ?_⟩
    exact (hag t.val t.isLt (lt_of_lt_of_le htk hspt.1.2) htk).symm
  · rintro ⟨t, htk, rfl⟩
    refine ⟨⟨t.val, lt_of_lt_of_le htk hspt.1.1⟩, htk, ?_⟩
    exact hag t.val (lt_of_lt_of_le htk hspt.1.1) t.isLt htk

/-- **4-Cycle Gap Lemma**: If `(c, d)` has `SamePrefixType π k c d`, `k < r c`, `k < r d`,
    and there are prefix-agreeing pairs `(f₁, g₁)` with `(c, f₁) ≺ (d, g₁)` and
    `(f₂, g₂)` with `(d, g₂) ≺ (c, f₂)`, then `π c k` and `π d k` must lie in the same gap. -/
theorem four_cycle_gapPos {m : ℕ} {r : Fin m → ℕ}
    {lt : (Σ c : Fin m, Inc (r c)) → (Σ c : Fin m, Inc (r c)) → Prop}
    (H : IsMultiMonoOrdInv lt)
    (π : ∀ c, Equiv.Perm (Fin (r c)))
    (hπ : ∀ c (f g : Inc (r c)), lt ⟨c, f⟩ ⟨c, g⟩ ↔
      ∃ k : Fin (r c), (∀ j : Fin (r c), j < k → f.val (π c j) = g.val (π c j)) ∧ f.val (π c k) < g.val (π c k))
    {k : ℕ} {c d : Fin m} (hspt : SamePrefixType π k c d)
    (hkc : k < r c) (hkd : k < r d)
    {f₁ f₂ : Inc (r c)} {g₁ g₂ : Inc (r d)}
    (hag1 : AgreePrefix π k c d f₁ g₁) (hlt1 : lt ⟨c, f₁⟩ ⟨d, g₁⟩)
    (hag2 : AgreePrefix π k c d f₂ g₂) (hlt2 : lt ⟨d, g₂⟩ ⟨c, f₂⟩) :
    gapPos π c k (π c ⟨k, hkc⟩) = gapPos π d k (π d ⟨k, hkd⟩) := by
  by_contra hne
  let qc := gapPos π c k (π c ⟨k, hkc⟩)
  let qd := gapPos π d k (π d ⟨k, hkd⟩)
  let P₁ : Finset ℕ := (Finset.univ.filter (fun t : Fin (r c) => t.val < k)).image (fun t => f₁.val (π c t))
  let P₂ : Finset ℕ := (Finset.univ.filter (fun t : Fin (r c) => t.val < k)).image (fun t => f₂.val (π c t))
  let M : ℕ := max (max (Finset.univ.sup f₁.val) (Finset.univ.sup g₁.val))
                   (max (Finset.univ.sup f₂.val) (Finset.univ.sup g₂.val)) + 2
  let B : ℕ := 10 * (M + 1)
  let δ₁ : ℕ → ℕ := fun q => if q = qc then 20 * B else 10 * B
  let δ₂ : ℕ → ℕ := fun q => if q = qd then 20 * B else 10 * B
  have hδ₁ : ∀ q, B ≤ δ₁ q ∧ δ₁ q ≤ 50 * B := fun q => by dsimp [δ₁]; split_ifs <;> omega
  have hδ₂ : ∀ q, B ≤ δ₂ q ∧ δ₂ q ≤ 50 * B := fun q => by dsimp [δ₂]; split_ifs <;> omega
  have hφ₁ : StrictMono (gapStretch P₁ M B δ₁) := gapStretch_strictMono P₁ M B δ₁ le_rfl hδ₁
  have hφ₂ : StrictMono (gapStretch P₂ M B δ₂) := gapStretch_strictMono P₂ M B δ₂ le_rfl hδ₂
  let f₁' := compInc (gapStretch P₁ M B δ₁) hφ₁ f₁
  let g₁' := compInc (gapStretch P₁ M B δ₁) hφ₁ g₁
  let f₂' := compInc (gapStretch P₂ M B δ₂) hφ₂ f₂
  let g₂' := compInc (gapStretch P₂ M B δ₂) hφ₂ g₂
  have h1' : lt ⟨c, f₁'⟩ ⟨d, g₁'⟩ := (H.ordInv hφ₁ c d f₁ g₁).mpr hlt1
  have h2' : lt ⟨d, g₂'⟩ ⟨c, f₂'⟩ := (H.ordInv hφ₂ d c g₂ f₂).mpr hlt2
  -- Helper: prefix elements are pinned to `(gapPos + 1) * 100B`.
  have hf₁_le : ∀ i, f₁.val i ≤ M := fun i => by
    have := Finset.le_sup (f := f₁.val) (Finset.mem_univ i); omega
  have hg₁_le : ∀ i, g₁.val i ≤ M := fun i => by
    have := Finset.le_sup (f := g₁.val) (Finset.mem_univ i); omega
  have hf₂_le : ∀ i, f₂.val i ≤ M := fun i => by
    have := Finset.le_sup (f := f₂.val) (Finset.mem_univ i); omega
  have hg₂_le : ∀ i, g₂.val i ≤ M := fun i => by
    have := Finset.le_sup (f := g₂.val) (Finset.mem_univ i); omega
  have hP₁_eq : P₁ = (Finset.univ.filter (fun t : Fin (r d) => t.val < k)).image (fun t => g₁.val (π d t)) :=
    prefixImage_eq_of_agreePrefix hspt hag1
  have hP₂_eq : P₂ = (Finset.univ.filter (fun t : Fin (r d) => t.val < k)).image (fun t => g₂.val (π d t)) :=
    prefixImage_eq_of_agreePrefix hspt hag2
  -- `f₂' ≺ f₁'` on component `c`.
  have hf₂₁ : lt ⟨c, f₂'⟩ ⟨c, f₁'⟩ := by
    rw [hπ c]
    refine ⟨⟨k, hkc⟩, ?_, ?_⟩
    · intro j hj
      have hjk : j.val < k := hj
      have hmem1 : f₁.val (π c j) ∈ P₁ :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)
      have hmem2 : f₂.val (π c j) ∈ P₂ :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)
      dsimp [f₁', f₂', compInc, gapStretch]
      simp only [hf₁_le, hf₂_le, hmem1, hmem2, ↓reduceIte]
      rw [prefixImage_filter_card π c k f₁ (π c j), prefixImage_filter_card π c k f₂ (π c j)]
    · have hnot1 : f₁.val (π c ⟨k, hkc⟩) ∉ P₁ := by
        intro hmem; obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
        have : t = ⟨k, hkc⟩ := (π c).injective (f₁.prop.injective heq)
        have htk := (Finset.mem_filter.mp ht).2; rw [this] at htk; exact lt_irrefl _ htk
      have hnot2 : f₂.val (π c ⟨k, hkc⟩) ∉ P₂ := by
        intro hmem; obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
        have : t = ⟨k, hkc⟩ := (π c).injective (f₂.prop.injective heq)
        have htk := (Finset.mem_filter.mp ht).2; rw [this] at htk; exact lt_irrefl _ htk
      dsimp [f₁', f₂', compInc, gapStretch]
      simp only [hf₁_le, hf₂_le, hnot1, hnot2, ↓reduceIte]
      rw [prefixImage_filter_card π c k f₁ (π c ⟨k, hkc⟩), prefixImage_filter_card π c k f₂ (π c ⟨k, hkc⟩)]
      have h1 := hf₁_le (π c ⟨k, hkc⟩)
      have h2 := hf₂_le (π c ⟨k, hkc⟩)
      dsimp [δ₁, δ₂]
      have hne' : qc ≠ qd := hne
      simp only [qc, qd] at hne' ⊢
      simp only [↓reduceIte, hne']
      omega
  -- `g₁' ≺ g₂'` on component `d`.
  have hg₁₂ : lt ⟨d, g₁'⟩ ⟨d, g₂'⟩ := by
    rw [hπ d]
    refine ⟨⟨k, hkd⟩, ?_, ?_⟩
    · intro j hj
      have hjk : j.val < k := hj
      have hmem1 : g₁.val (π d j) ∈ P₁ := by
        rw [hP₁_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)
      have hmem2 : g₂.val (π d j) ∈ P₂ := by
        rw [hP₂_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)
      dsimp [g₁', g₂', compInc, gapStretch]
      simp only [hg₁_le, hg₂_le, hmem1, hmem2, ↓reduceIte]
      rw [hP₁_eq, hP₂_eq, prefixImage_filter_card π d k g₁ (π d j), prefixImage_filter_card π d k g₂ (π d j)]
    · have hnot1 : g₁.val (π d ⟨k, hkd⟩) ∉ P₁ := by
        rw [hP₁_eq]; intro hmem; obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
        have : t = ⟨k, hkd⟩ := (π d).injective (g₁.prop.injective heq)
        have htk := (Finset.mem_filter.mp ht).2; rw [this] at htk; exact lt_irrefl _ htk
      have hnot2 : g₂.val (π d ⟨k, hkd⟩) ∉ P₂ := by
        rw [hP₂_eq]; intro hmem; obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
        have : t = ⟨k, hkd⟩ := (π d).injective (g₂.prop.injective heq)
        have htk := (Finset.mem_filter.mp ht).2; rw [this] at htk; exact lt_irrefl _ htk
      dsimp [g₁', g₂', compInc, gapStretch]
      simp only [hg₁_le, hg₂_le, hnot1, hnot2, ↓reduceIte]
      rw [hP₁_eq, hP₂_eq, prefixImage_filter_card π d k g₁ (π d ⟨k, hkd⟩), prefixImage_filter_card π d k g₂ (π d ⟨k, hkd⟩)]
      have h1 := hg₁_le (π d ⟨k, hkd⟩)
      have h2 := hg₂_le (π d ⟨k, hkd⟩)
      dsimp [δ₁, δ₂]
      have hne' : qd ≠ qc := Ne.symm hne
      simp only [qc, qd] at hne' ⊢
      simp only [↓reduceIte, hne']
      omega
  exact H.irrefl ⟨c, f₂'⟩ (H.trans (H.trans (H.trans hf₂₁ h1') hg₁₂) h2')

/-- **4-Cycle Linear Bound**: In the same gap (`gapPos c k (π c k) = gapPos d k (π d k)`),
    any prefix-agreeing `(f₁, g₁)` with `(c, f₁) ≺ (d, g₁)` and `(f₂, g₂)` with `(d, g₂) ≺ (c, f₂)`
    must satisfy `f₁ (π c k) + g₂ (π d k) ≤ f₂ (π c k) + g₁ (π d k)`. -/
theorem four_cycle_bound {m : ℕ} {r : Fin m → ℕ}
    {lt : (Σ c : Fin m, Inc (r c)) → (Σ c : Fin m, Inc (r c)) → Prop}
    (H : IsMultiMonoOrdInv lt)
    (π : ∀ c, Equiv.Perm (Fin (r c)))
    (hπ : ∀ c (f g : Inc (r c)), lt ⟨c, f⟩ ⟨c, g⟩ ↔
      ∃ k : Fin (r c), (∀ j : Fin (r c), j < k → f.val (π c j) = g.val (π c j)) ∧ f.val (π c k) < g.val (π c k))
    {k : ℕ} {c d : Fin m} (hspt : SamePrefixType π k c d)
    (hkc : k < r c) (hkd : k < r d)
    (_hgap : gapPos π c k (π c ⟨k, hkc⟩) = gapPos π d k (π d ⟨k, hkd⟩))
    {f₁ f₂ : Inc (r c)} {g₁ g₂ : Inc (r d)}
    (hag1 : AgreePrefix π k c d f₁ g₁) (hlt1 : lt ⟨c, f₁⟩ ⟨d, g₁⟩)
    (hag2 : AgreePrefix π k c d f₂ g₂) (hlt2 : lt ⟨d, g₂⟩ ⟨c, f₂⟩) :
    f₁.val (π c ⟨k, hkc⟩) + g₂.val (π d ⟨k, hkd⟩) ≤ f₂.val (π c ⟨k, hkc⟩) + g₁.val (π d ⟨k, hkd⟩) := by
  by_contra hnot
  push Not at hnot
  let P₁ : Finset ℕ := (Finset.univ.filter (fun t : Fin (r c) => t.val < k)).image (fun t => f₁.val (π c t))
  let P₂ : Finset ℕ := (Finset.univ.filter (fun t : Fin (r c) => t.val < k)).image (fun t => f₂.val (π c t))
  let M : ℕ := max (max (Finset.univ.sup f₁.val) (Finset.univ.sup g₁.val))
                   (max (Finset.univ.sup f₂.val) (Finset.univ.sup g₂.val)) + 2
  let B : ℕ := 10 * (M + 1)
  have hf₁_le : ∀ i, f₁.val i ≤ M := fun i => by
    have := Finset.le_sup (f := f₁.val) (Finset.mem_univ i); omega
  have hg₁_le : ∀ i, g₁.val i ≤ M := fun i => by
    have := Finset.le_sup (f := g₁.val) (Finset.mem_univ i); omega
  have hf₂_le : ∀ i, f₂.val i ≤ M := fun i => by
    have := Finset.le_sup (f := f₂.val) (Finset.mem_univ i); omega
  have hg₂_le : ∀ i, g₂.val i ≤ M := fun i => by
    have := Finset.le_sup (f := g₂.val) (Finset.mem_univ i); omega
  let δ₁ : ℕ → ℕ := fun _ => 20 * B + 2 * f₂.val (π c ⟨k, hkc⟩) + 1
  let δ₂ : ℕ → ℕ := fun _ => 20 * B + 2 * f₁.val (π c ⟨k, hkc⟩)
  have hδ₁ : ∀ q, B ≤ δ₁ q ∧ δ₁ q ≤ 50 * B := fun _ => by
    have := hf₂_le (π c ⟨k, hkc⟩); dsimp [δ₁, B]; omega
  have hδ₂ : ∀ q, B ≤ δ₂ q ∧ δ₂ q ≤ 50 * B := fun _ => by
    have := hf₁_le (π c ⟨k, hkc⟩); dsimp [δ₂, B]; omega
  have hφ₁ : StrictMono (gapStretch P₁ M B δ₁) := gapStretch_strictMono P₁ M B δ₁ le_rfl hδ₁
  have hφ₂ : StrictMono (gapStretch P₂ M B δ₂) := gapStretch_strictMono P₂ M B δ₂ le_rfl hδ₂
  let f₁' := compInc (gapStretch P₁ M B δ₁) hφ₁ f₁
  let g₁' := compInc (gapStretch P₁ M B δ₁) hφ₁ g₁
  let f₂' := compInc (gapStretch P₂ M B δ₂) hφ₂ f₂
  let g₂' := compInc (gapStretch P₂ M B δ₂) hφ₂ g₂
  have h1' : lt ⟨c, f₁'⟩ ⟨d, g₁'⟩ := (H.ordInv hφ₁ c d f₁ g₁).mpr hlt1
  have h2' : lt ⟨d, g₂'⟩ ⟨c, f₂'⟩ := (H.ordInv hφ₂ d c g₂ f₂).mpr hlt2
  have hP₁_eq : P₁ = (Finset.univ.filter (fun t : Fin (r d) => t.val < k)).image (fun t => g₁.val (π d t)) :=
    prefixImage_eq_of_agreePrefix hspt hag1
  have hP₂_eq : P₂ = (Finset.univ.filter (fun t : Fin (r d) => t.val < k)).image (fun t => g₂.val (π d t)) :=
    prefixImage_eq_of_agreePrefix hspt hag2
  have hf₂₁ : lt ⟨c, f₂'⟩ ⟨c, f₁'⟩ := by
    rw [hπ c]
    refine ⟨⟨k, hkc⟩, ?_, ?_⟩
    · intro j hj
      have hjk : j.val < k := hj
      have hmem1 : f₁.val (π c j) ∈ P₁ :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)
      have hmem2 : f₂.val (π c j) ∈ P₂ :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)
      dsimp [f₁', f₂', compInc, gapStretch]
      simp only [hf₁_le, hf₂_le, hmem1, hmem2, ↓reduceIte]
      rw [prefixImage_filter_card π c k f₁ (π c j), prefixImage_filter_card π c k f₂ (π c j)]
    · have hnot1 : f₁.val (π c ⟨k, hkc⟩) ∉ P₁ := by
        intro hmem; obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
        have : t = ⟨k, hkc⟩ := (π c).injective (f₁.prop.injective heq)
        have htk := (Finset.mem_filter.mp ht).2; rw [this] at htk; exact lt_irrefl _ htk
      have hnot2 : f₂.val (π c ⟨k, hkc⟩) ∉ P₂ := by
        intro hmem; obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
        have : t = ⟨k, hkc⟩ := (π c).injective (f₂.prop.injective heq)
        have htk := (Finset.mem_filter.mp ht).2; rw [this] at htk; exact lt_irrefl _ htk
      dsimp [f₁', f₂', compInc, gapStretch]
      simp only [hf₁_le, hf₂_le, hnot1, hnot2, ↓reduceIte]
      rw [prefixImage_filter_card π c k f₁ (π c ⟨k, hkc⟩), prefixImage_filter_card π c k f₂ (π c ⟨k, hkc⟩)]
      dsimp [δ₁, δ₂]; omega
  have hg₁₂ : lt ⟨d, g₁'⟩ ⟨d, g₂'⟩ := by
    rw [hπ d]
    refine ⟨⟨k, hkd⟩, ?_, ?_⟩
    · intro j hj
      have hjk : j.val < k := hj
      have hmem1 : g₁.val (π d j) ∈ P₁ := by
        rw [hP₁_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)
      have hmem2 : g₂.val (π d j) ∈ P₂ := by
        rw [hP₂_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)
      dsimp [g₁', g₂', compInc, gapStretch]
      simp only [hg₁_le, hg₂_le, hmem1, hmem2, ↓reduceIte]
      rw [hP₁_eq, hP₂_eq, prefixImage_filter_card π d k g₁ (π d j), prefixImage_filter_card π d k g₂ (π d j)]
    · have hnot1 : g₁.val (π d ⟨k, hkd⟩) ∉ P₁ := by
        rw [hP₁_eq]; intro hmem; obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
        have : t = ⟨k, hkd⟩ := (π d).injective (g₁.prop.injective heq)
        have htk := (Finset.mem_filter.mp ht).2; rw [this] at htk; exact lt_irrefl _ htk
      have hnot2 : g₂.val (π d ⟨k, hkd⟩) ∉ P₂ := by
        rw [hP₂_eq]; intro hmem; obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
        have : t = ⟨k, hkd⟩ := (π d).injective (g₂.prop.injective heq)
        have htk := (Finset.mem_filter.mp ht).2; rw [this] at htk; exact lt_irrefl _ htk
      dsimp [g₁', g₂', compInc, gapStretch]
      simp only [hg₁_le, hg₂_le, hnot1, hnot2, ↓reduceIte]
      rw [hP₁_eq, hP₂_eq, prefixImage_filter_card π d k g₁ (π d ⟨k, hkd⟩), prefixImage_filter_card π d k g₂ (π d ⟨k, hkd⟩)]
      dsimp [δ₁, δ₂]; omega
  exact H.irrefl ⟨c, f₂'⟩ (H.trans (H.trans (H.trans hf₂₁ h1') hg₁₂) h2')

/-- Key list of `f : Inc (r c)` from depth `k` up to `r c`:
    `[B c k, f (π c k), B c (k + 1), ..., f (π c (r c - 1)), B c (r c)]`. -/
def keyListFrom {m : ℕ} {r : Fin m → ℕ} (π : ∀ c, Equiv.Perm (Fin (r c)))
    (B : Fin m → ℕ → ℕ) (c : Fin m) (f : Inc (r c)) (k : ℕ) : List ℕ :=
  if hk : k < r c then
    B c k :: f.val (π c ⟨k, hk⟩) :: keyListFrom π B c f (k + 1)
  else
    [B c k]
termination_by r c - k

theorem keyListFrom_length {m : ℕ} {r : Fin m → ℕ} (π : ∀ c, Equiv.Perm (Fin (r c)))
    (B : Fin m → ℕ → ℕ) (c : Fin m) (f : Inc (r c)) (k : ℕ) (hk : k ≤ r c) :
    (keyListFrom π B c f k).length = 2 * (r c - k) + 1 := by
  unfold keyListFrom
  split_ifs with hlt
  · simp only [List.length_cons]
    have ih := keyListFrom_length π B c f (k + 1) hlt
    omega
  · simp; omega
termination_by r c - k

/-- **Multi-Component Classification Theorem**:
    Every component-monotone, order-invariant strict linear order on `Σ c : Fin m, Inc (r c)`
    is represented by permutations `π c : Equiv.Perm (Fin (r c))` and bucket functions
    `B : Fin m → ℕ → ℕ` via `List.Lex (· < ·)` on `keyListFrom π B c f 0`. -/
theorem classify_multi_order {m : ℕ} {r : Fin m → ℕ}
    {lt : (Σ c : Fin m, Inc (r c)) → (Σ c : Fin m, Inc (r c)) → Prop}
    (H : IsMultiMonoOrdInv lt) :
    ∃ (π : ∀ c : Fin m, Equiv.Perm (Fin (r c))) (B : Fin m → ℕ → ℕ),
      ∀ (c d : Fin m) (f : Inc (r c)) (g : Inc (r d)),
        lt ⟨c, f⟩ ⟨d, g⟩ ↔ List.Lex (· < ·) (keyListFrom π B c f 0) (keyListFrom π B d g 0) := by
  choose π hπ using fun c => classify_single_order (H.restrict c)
  let CoLeadingAt : ℕ → Fin m → Fin m → Prop := fun k c d =>
    (∃ f₁ g₁, AgreePrefix π k c d f₁ g₁ ∧ lt ⟨c, f₁⟩ ⟨d, g₁⟩) ∧
    (∃ f₂ g₂, AgreePrefix π k c d f₂ g₂ ∧ lt ⟨d, g₂⟩ ⟨c, f₂⟩)
  let BlockEq : ℕ → Fin m → Fin m → Prop :=
    Nat.rec (fun _ _ => True) (fun k ih c d => ih c d ∧ CoLeadingAt k c d)
  let AllLtAt : ℕ → Fin m → Fin m → Prop := fun k c d =>
    BlockEq k c d ∧ c ≠ d ∧ ¬ CoLeadingAt k c d ∧
      ∀ f g, AgreePrefix π k c d f g → lt ⟨c, f⟩ ⟨d, g⟩
  let SameBucketAt : ℕ → Fin m → Fin m → Prop := fun k c d =>
    BlockEq k c d ∧ (c = d ∨ CoLeadingAt k c d)
  have hCoLead_symm : ∀ k c d, CoLeadingAt k c d → CoLeadingAt k d c := by
    rintro k c d ⟨⟨f₁, g₁, hag1, hlt1⟩, ⟨f₂, g₂, hag2, hlt2⟩⟩
    exact ⟨⟨g₂, f₂, fun t htd htc htk => (hag2 t htc htd htk).symm, hlt2⟩,
           ⟨g₁, f₁, fun t htd htc htk => (hag1 t htc htd htk).symm, hlt1⟩⟩
  have hlex_not_of_gt : ∀ {a b : ℕ} {l₁ l₂ : List ℕ}, b < a → ¬ List.Lex (· < ·) (a :: l₁) (b :: l₂) := by
    intro a b l₁ l₂ hba h
    cases h with
    | rel hab => exact (hba.trans hab).false
    | cons _ => exact lt_irrefl _ hba
  -- Helper: if `r c = k` and `SamePrefixType π k c d`, then `¬ CoLeadingAt k c d`.
  have hno_coLead_end : ∀ k c d, SamePrefixType π k c d → r c = k → ¬ CoLeadingAt k c d := by
    intro k c d hspt hrc ⟨⟨f₁, g₁, hag1, hlt1⟩, ⟨f₂, g₂, hag2, hlt2⟩⟩
    have hsame : lt ⟨c, f₁⟩ ⟨d, g₁⟩ ↔ lt ⟨c, f₂⟩ ⟨d, g₂⟩ := by
      apply H.same_orderType
      · intro i j
        let t := (π c).symm i
        have htk : t.val < k := by omega
        have htd : t.val < r d := lt_of_lt_of_le htk hspt.1.2
        have h1 : f₁.val i = g₁.val (π d ⟨t.val, htd⟩) := by
          have := hag1 t.val t.isLt htd htk; simpa [t] using this
        have h2 : f₂.val i = g₂.val (π d ⟨t.val, htd⟩) := by
          have := hag2 t.val t.isLt htd htk; simpa [t] using this
        rw [h1, h2, g₁.prop.lt_iff_lt, g₂.prop.lt_iff_lt]
      · intro i j
        let t := (π c).symm i
        have htk : t.val < k := by omega
        have htd : t.val < r d := lt_of_lt_of_le htk hspt.1.2
        have h1 : f₁.val i = g₁.val (π d ⟨t.val, htd⟩) := by
          have := hag1 t.val t.isLt htd htk; simpa [t] using this
        have h2 : f₂.val i = g₂.val (π d ⟨t.val, htd⟩) := by
          have := hag2 t.val t.isLt htd htk; simpa [t] using this
        rw [h1, h2, g₁.prop.lt_iff_lt, g₂.prop.lt_iff_lt]
    exact H.asym (hsame.mp hlt1) hlt2
  -- Helper: `CoLeadingAt k c d` + `SamePrefixType π k c d` implies `k < r c`, `k < r d`, same gap, and `lt` follows the `k`-th coord.
  have hcoLead_props : ∀ k c d, SamePrefixType π k c d → CoLeadingAt k c d →
      ∃ (hkc : k < r c) (hkd : k < r d),
        gapPos π c k (π c ⟨k, hkc⟩) = gapPos π d k (π d ⟨k, hkd⟩) ∧
        (∀ f g, AgreePrefix π k c d f g → f.val (π c ⟨k, hkc⟩) < g.val (π d ⟨k, hkd⟩) → lt ⟨c, f⟩ ⟨d, g⟩) ∧
        (∀ f g, AgreePrefix π k c d f g → g.val (π d ⟨k, hkd⟩) < f.val (π c ⟨k, hkc⟩) → lt ⟨d, g⟩ ⟨c, f⟩) := by
    intro k c d hspt hco
    have hkc : k < r c := lt_of_le_of_ne hspt.1.1 (fun h => hno_coLead_end k c d hspt h.symm hco)
    have hkd : k < r d := lt_of_le_of_ne hspt.1.2 (fun h =>
      hno_coLead_end k d c hspt.symm h.symm (hCoLead_symm k c d hco))
    obtain ⟨⟨f₁, g₁, hag1, hlt1⟩, ⟨f₂, g₂, hag2, hlt2⟩⟩ := hco
    have hgap := four_cycle_gapPos H π hπ hspt hkc hkd hag1 hlt1 hag2 hlt2
    refine ⟨hkc, hkd, hgap, ?_, ?_⟩
    · intro f g hag hfg
      rcases H.total ⟨c, f⟩ ⟨d, g⟩ with h | heq | h
      · exact h
      · cases heq; exact (lt_irrefl _ hfg).elim
      · let L : ℕ := g₁.val (π d ⟨k, hkd⟩) + 2
        have hLsm : StrictMono (fun n => L * n) := fun a b hab => Nat.mul_lt_mul_of_pos_left hab (by omega)
        let f' := compInc (fun n => L * n) hLsm f
        let g' := compInc (fun n => L * n) hLsm g
        have hag' : AgreePrefix π k c d f' g' := fun t htc htd htk => by
          dsimp [f', g', compInc]; rw [hag t htc htd htk]
        have hlt' : lt ⟨d, g'⟩ ⟨c, f'⟩ := (H.ordInv hLsm d c g f).mpr h
        have hbd := four_cycle_bound H π hπ hspt hkc hkd hgap hag1 hlt1 hag' hlt'
        dsimp [f', g', compInc] at hbd
        have hmul : L * (f.val (π c ⟨k, hkc⟩) + 1) ≤ L * g.val (π d ⟨k, hkd⟩) :=
          Nat.mul_le_mul_left L hfg
        have : L * (f.val (π c ⟨k, hkc⟩) + 1) = L * f.val (π c ⟨k, hkc⟩) + L := by ring
        omega
    · intro f g hag hgf
      rcases H.total ⟨d, g⟩ ⟨c, f⟩ with h | heq | h
      · exact h
      · cases heq; exact (lt_irrefl _ hgf).elim
      · let L : ℕ := f₂.val (π c ⟨k, hkc⟩) + 2
        have hLsm : StrictMono (fun n => L * n) := fun a b hab => Nat.mul_lt_mul_of_pos_left hab (by omega)
        let f' := compInc (fun n => L * n) hLsm f
        let g' := compInc (fun n => L * n) hLsm g
        have hag' : AgreePrefix π k d c g' f' := fun t htd htc htk => by
          dsimp [f', g', compInc]; rw [(hag t htc htd htk).symm]
        have hlt' : lt ⟨c, f'⟩ ⟨d, g'⟩ := (H.ordInv hLsm c d f g).mpr h
        have hag2' : AgreePrefix π k d c g₂ f₂ := fun t htd htc htk => (hag2 t htc htd htk).symm
        have hbd := four_cycle_bound H π hπ hspt.symm hkd hkc hgap.symm hag2' hlt2 hag' hlt'
        dsimp [f', g', compInc] at hbd
        have hmul : L * (g.val (π d ⟨k, hkd⟩) + 1) ≤ L * f.val (π c ⟨k, hkc⟩) :=
          Nat.mul_le_mul_left L hgf
        have : L * (g.val (π d ⟨k, hkd⟩) + 1) = L * g.val (π d ⟨k, hkd⟩) + L := by ring
        omega
  -- Prove by induction on `k` that `BlockEq k` is symmetric, transitive, and implies `SamePrefixType π k`.
  have hBlock_spt : ∀ k c d, BlockEq k c d → SamePrefixType π k c d := by
    intro k
    induction k with
    | zero => intro c d _; exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ _ _ _ h1 _ => (Nat.not_lt_zero _ h1).elim⟩
    | succ k ih =>
      intro c d ⟨hbk, hco⟩
      have hspt := ih c d hbk
      obtain ⟨hkc, hkd, hgap, _, _⟩ := hcoLead_props k c d hspt hco
      exact samePrefixType_succ_of_gapPos_eq hspt hkc hkd hgap
  have hBlock_symm : ∀ k c d, BlockEq k c d → BlockEq k d c := by
    intro k
    induction k with
    | zero => intro _ _ _; trivial
    | succ k ih =>
      intro c d ⟨hbk, hco⟩
      exact ⟨ih c d hbk, hCoLead_symm k c d hco⟩
  have hCoLead_trans : ∀ k c d e, SamePrefixType π k c d → SamePrefixType π k d e →
      CoLeadingAt k c d → CoLeadingAt k d e → CoLeadingAt k c e := by
    intro k c d e hcd hde h1 h2
    obtain ⟨hkc, hkd, hgap1, hcd_lt, hcd_gt⟩ := hcoLead_props k c d hcd h1
    obtain ⟨_, hke, hgap2, hde_lt, hde_gt⟩ := hcoLead_props k d e hde h2
    let R := max (max (r c) (r d)) (r e)
    have hRc : r c ≤ R := by omega
    have hRd : r d ≤ R := by omega
    have hRe : r e ≤ R := by omega
    constructor
    · refine ⟨canonInc π c k R hRc 0 (by omega), canonInc π e k R hRe 2 (by omega),
        canonInc_agreePrefix π (hcd.trans hde) hRc hRe (by omega) (by omega), ?_⟩
      have h_cd := hcd_lt (canonInc π c k R hRc 0 (by omega)) (canonInc π d k R hRd 1 (by omega))
        (canonInc_agreePrefix π hcd hRc hRd (by omega) (by omega))
        (canonInc_lt_of_tag_lt π hkc hkd hgap1 hRc hRd (by omega) (by omega) (by omega))
      have h_de := hde_lt (canonInc π d k R hRd 1 (by omega)) (canonInc π e k R hRe 2 (by omega))
        (canonInc_agreePrefix π hde hRd hRe (by omega) (by omega))
        (canonInc_lt_of_tag_lt π hkd hke hgap2 hRd hRe (by omega) (by omega) (by omega))
      exact H.trans h_cd h_de
    · refine ⟨canonInc π c k R hRc 2 (by omega), canonInc π e k R hRe 0 (by omega),
        canonInc_agreePrefix π (hcd.trans hde) hRc hRe (by omega) (by omega), ?_⟩
      have h_ed := hde_gt (canonInc π d k R hRd 1 (by omega)) (canonInc π e k R hRe 0 (by omega))
        (canonInc_agreePrefix π hde hRd hRe (by omega) (by omega))
        (canonInc_lt_of_tag_lt π hke hkd hgap2.symm hRe hRd (by omega) (by omega) (by omega))
      have h_dc := hcd_gt (canonInc π c k R hRc 2 (by omega)) (canonInc π d k R hRd 1 (by omega))
        (canonInc_agreePrefix π hcd hRc hRd (by omega) (by omega))
        (canonInc_lt_of_tag_lt π hkd hkc hgap1.symm hRd hRc (by omega) (by omega) (by omega))
      exact H.trans h_ed h_dc
  have hBlock_trans : ∀ k c d e, BlockEq k c d → BlockEq k d e → BlockEq k c e := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _; trivial
    | succ k ih =>
      intro c d e ⟨hbk1, hco1⟩ ⟨hbk2, hco2⟩
      exact ⟨ih c d e hbk1 hbk2,
        hCoLead_trans k c d e (hBlock_spt k c d hbk1) (hBlock_spt k d e hbk2) hco1 hco2⟩
  -- Key properties of `AllLtAt k` and `SameBucketAt k`.
  have hAllLt_of_coLead_right : ∀ k c d e, AllLtAt k c d → BlockEq k d e → CoLeadingAt k d e → AllLtAt k c e := by
    intro k c d e ⟨hbk_cd, hne_cd, hnco_cd, hall_cd⟩ hbk_de hco_de
    have hbk_ce : BlockEq k c e := hBlock_trans k c d e hbk_cd hbk_de
    have hspt_cd := hBlock_spt k c d hbk_cd
    have hspt_de := hBlock_spt k d e hbk_de
    obtain ⟨hkd, hke, hgap, hde_lt, _⟩ := hcoLead_props k d e hspt_de hco_de
    have hall_ce : ∀ f h, AgreePrefix π k c e f h → lt ⟨c, f⟩ ⟨e, h⟩ := by
      intro f h hag_ce
      -- Build `g : Inc (r d)` agreeing on `< k` with `f, h` and with `g (π d k) < h (π e k)`?
      -- Even simpler: by `hAllLt` + `hco_de`, if `lt ⟨e, h⟩ ⟨c, f⟩` then we get a contradiction via `canonInc`?
      -- No! If we just want `lt ⟨c, f⟩ ⟨e, h⟩`, we can stretch `(f, h)` first by `gapStretch` so `h (π e k)` is large enough to fit `g (π d k)` below it!
      let P : Finset ℕ := (Finset.univ.filter (fun t : Fin (r c) => t.val < k)).image (fun t => f.val (π c t))
      let M : ℕ := max (Finset.univ.sup f.val) (Finset.univ.sup h.val) + 2
      let R : ℕ := max (max (r c) (r d)) (r e) + 2
      let B0 : ℕ := 10 * (M + R + 1)
      let δ : ℕ → ℕ := fun _ => 20 * B0
      have hφ : StrictMono (gapStretch P (M + R) B0 δ) :=
        gapStretch_strictMono P (M + R) B0 δ le_rfl (fun _ => by dsimp [δ]; omega)
      let f' := compInc (gapStretch P (M + R) B0 δ) hφ f
      let h' := compInc (gapStretch P (M + R) B0 δ) hφ h
      have hP_eq : P = (Finset.univ.filter (fun t : Fin (r e) => t.val < k)).image (fun t => h.val (π e t)) :=
        prefixImage_eq_of_agreePrefix (hspt_cd.trans hspt_de) hag_ce
      -- Construct `g' : Inc (r d)` using `canonInc` with `step = 100 * B0`!
      -- Wait: `g'` puts prefix at `(gapPos + 1) * 100*B0` and non-prefix at `gapPos * 100*B0 + (0 + 1) * (R + 1) + i + 1 < gapPos * 100*B0 + 20 * B0`!
      let g' : Inc (r d) := ⟨fun i =>
        let q := gapPos π d k i
        if ((π d).symm i).val < k then (q + 1) * (100 * B0)
        else q * (100 * B0) + i.val + 1, by
        intro a b hab
        dsimp only
        have hq_le : gapPos π d k a ≤ gapPos π d k b := Finset.card_le_card (fun u hu => by
          obtain ⟨_, huk, hult⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk, hult.trans hab⟩)
        have hq_lt : ((π d).symm a).val < k → gapPos π d k a + 1 ≤ gapPos π d k b := by
          intro ha
          have hsub : insert ((π d).symm a) (Finset.univ.filter (fun u : Fin (r d) => u.val < k ∧ π d u < a)) ⊆
              Finset.univ.filter (fun u : Fin (r d) => u.val < k ∧ π d u < b) := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, by simpa using hab⟩
            · obtain ⟨_, huk, hult⟩ := Finset.mem_filter.mp hu'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk, hult.trans hab⟩
          have hnot : (π d).symm a ∉ Finset.univ.filter (fun u : Fin (r d) => u.val < k ∧ π d u < a) := by
            intro hmem; have := (Finset.mem_filter.mp hmem).2.2; simp at this
          have := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hnot] at this; exact this
        have ha_lt : a.val < R := by omega
        have hab_val : a.val < b.val := hab
        by_cases ha : ((π d).symm a).val < k
        · have hq1 := hq_lt ha
          have hmul : (gapPos π d k a + 1) * (100 * B0) ≤ gapPos π d k b * (100 * B0) := Nat.mul_le_mul_right _ hq1
          by_cases hb : ((π d).symm b).val < k
          · simp only [ha, hb, ↓reduceIte]
            have : (gapPos π d k b + 1) * (100 * B0) = gapPos π d k b * (100 * B0) + 100 * B0 := by ring
            omega
          · simp only [ha, hb, ↓reduceIte]; omega
        · by_cases hb : ((π d).symm b).val < k
          · simp only [ha, hb, ↓reduceIte]
            have hmul : (gapPos π d k a + 1) * (100 * B0) ≤ (gapPos π d k b + 1) * (100 * B0) := Nat.mul_le_mul_right _ (by omega)
            have : (gapPos π d k a + 1) * (100 * B0) = gapPos π d k a * (100 * B0) + 100 * B0 := by ring
            omega
          · simp only [ha, hb, ↓reduceIte]
            rcases eq_or_lt_of_le hq_le with hqeq | hqlt
            · rw [hqeq]; omega
            · have hmul : (gapPos π d k a + 1) * (100 * B0) ≤ gapPos π d k b * (100 * B0) := Nat.mul_le_mul_right _ hqlt
              have : (gapPos π d k a + 1) * (100 * B0) = gapPos π d k a * (100 * B0) + 100 * B0 := by ring
              omega⟩
      have hag_cd : AgreePrefix π k c d f' g' := by
        intro t htc htd htk
        have hmem : f.val (π c ⟨t, htc⟩) ∈ P :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htk⟩)
        have hfle : f.val (π c ⟨t, htc⟩) ≤ M + R := by
          have := Finset.le_sup (f := f.val) (Finset.mem_univ (π c ⟨t, htc⟩)); omega
        dsimp [f', g', compInc, gapStretch]
        simp only [hfle, hmem, Equiv.symm_apply_apply, htk, ↓reduceIte]
        rw [prefixImage_filter_card π c k f (π c ⟨t, htc⟩), gapPos_eq_of_samePrefixType hspt_cd htk htc htd]
      have hag_de : AgreePrefix π k d e g' h' := by
        intro t htd hte htk
        have hmem : h.val (π e ⟨t, hte⟩) ∈ P := by
          rw [hP_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htk⟩)
        have hhle : h.val (π e ⟨t, hte⟩) ≤ M + R := by
          have := Finset.le_sup (f := h.val) (Finset.mem_univ (π e ⟨t, hte⟩)); omega
        dsimp [g', h', compInc, gapStretch]
        simp only [hhle, hmem, Equiv.symm_apply_apply, htk, ↓reduceIte]
        rw [hP_eq, prefixImage_filter_card π e k h (π e ⟨t, hte⟩), gapPos_eq_of_samePrefixType hspt_de htk htd hte]
      have hlt_de : g'.val (π d ⟨k, hkd⟩) < h'.val (π e ⟨k, hke⟩) := by
        have hnot : h.val (π e ⟨k, hke⟩) ∉ P := by
          rw [hP_eq]; intro hmem; obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
          have : t = ⟨k, hke⟩ := (π e).injective (h.prop.injective heq)
          have htk := (Finset.mem_filter.mp ht).2; rw [this] at htk; exact lt_irrefl _ htk
        have hhle : h.val (π e ⟨k, hke⟩) ≤ M + R := by
          have := Finset.le_sup (f := h.val) (Finset.mem_univ (π e ⟨k, hke⟩)); omega
        dsimp [g', h', compInc, gapStretch]
        simp only [hhle, hnot, Equiv.symm_apply_apply, lt_irrefl, ↓reduceIte]
        rw [hP_eq, prefixImage_filter_card π e k h (π e ⟨k, hke⟩), hgap]
        have : (π d ⟨k, hkd⟩).val < R := by omega
        dsimp [δ, B0]; omega
      have h1 : lt ⟨c, f'⟩ ⟨d, g'⟩ := hall_cd f' g' hag_cd
      have h2 : lt ⟨d, g'⟩ ⟨e, h'⟩ := hde_lt g' h' hag_de hlt_de
      exact (H.ordInv hφ c e f h).mp (H.trans h1 h2)
    refine ⟨hbk_ce, ?_, ?_, hall_ce⟩
    · rintro rfl
      have hspt_ce := hBlock_spt k c c hbk_ce
      let f0 := canonInc π c k (r c) le_rfl 0 (by omega)
      exact H.irrefl ⟨c, f0⟩ (hall_ce f0 f0 (fun _ _ _ _ => rfl))
    · intro ⟨_, ⟨f₂, h₂, hag2, hlt2⟩⟩
      exact H.asym (hall_ce f₂ h₂ hag2) hlt2
  -- Define `B c k := (Finset.univ.filter (fun e => AllLtAt k e c)).card`.
  letI : DecidableRel (fun (k : ℕ) (p : Fin m × Fin m) => AllLtAt k p.1 p.2) := fun _ _ => Classical.propDecidable _
  let B : Fin m → ℕ → ℕ := fun c k =>
    (Finset.univ.filter (fun e : Fin m => @Decidable.decide (AllLtAt k e c) (Classical.propDecidable _))).card
  have hmemB : ∀ k c e, e ∈ Finset.univ.filter (fun e : Fin m => @Decidable.decide (AllLtAt k e c) (Classical.propDecidable _)) ↔ AllLtAt k e c := by
    intro k c e; simp
  have hB_eq : ∀ k c d, SameBucketAt k c d → B c k = B d k := by
    intro k c d ⟨hbk_cd, hcd⟩
    rcases hcd with rfl | hco_cd
    · rfl
    · dsimp [B]
      congr 1; ext e
      rw [hmemB, hmemB]
      exact ⟨fun h => hAllLt_of_coLead_right k e c d h hbk_cd hco_cd,
        fun h => hAllLt_of_coLead_right k e d c h (hBlock_symm k c d hbk_cd) (hCoLead_symm k c d hco_cd)⟩
  have hAllLt_trans : ∀ k c d e, AllLtAt k c d → AllLtAt k d e → AllLtAt k c e := by
    intro k c d e ⟨hbk_cd, _, _, hall_cd⟩ ⟨hbk_de, _, _, hall_de⟩
    have hbk_ce := hBlock_trans k c d e hbk_cd hbk_de
    have hspt_cd := hBlock_spt k c d hbk_cd
    have hspt_de := hBlock_spt k d e hbk_de
    have hall_ce : ∀ f h, AgreePrefix π k c e f h → lt ⟨c, f⟩ ⟨e, h⟩ := by
      intro f h hag_ce
      let P : Finset ℕ := (Finset.univ.filter (fun t : Fin (r c) => t.val < k)).image (fun t => f.val (π c t))
      let M : ℕ := max (Finset.univ.sup f.val) (Finset.univ.sup h.val) + 2
      let R : ℕ := max (max (r c) (r d)) (r e) + 2
      let B0 : ℕ := 10 * (M + R + 1)
      let δ : ℕ → ℕ := fun _ => 20 * B0
      have hφ : StrictMono (gapStretch P (M + R) B0 δ) :=
        gapStretch_strictMono P (M + R) B0 δ le_rfl (fun _ => by dsimp [δ]; omega)
      let f' := compInc (gapStretch P (M + R) B0 δ) hφ f
      let h' := compInc (gapStretch P (M + R) B0 δ) hφ h
      have hP_eq : P = (Finset.univ.filter (fun t : Fin (r e) => t.val < k)).image (fun t => h.val (π e t)) :=
        prefixImage_eq_of_agreePrefix (hspt_cd.trans hspt_de) hag_ce
      let g' : Inc (r d) := ⟨fun i =>
        let q := gapPos π d k i
        if ((π d).symm i).val < k then (q + 1) * (100 * B0)
        else q * (100 * B0) + i.val + 1, by
        intro a b hab
        dsimp only
        have hq_le : gapPos π d k a ≤ gapPos π d k b := Finset.card_le_card (fun u hu => by
          obtain ⟨_, huk, hult⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk, hult.trans hab⟩)
        have hq_lt : ((π d).symm a).val < k → gapPos π d k a + 1 ≤ gapPos π d k b := by
          intro ha
          have hsub : insert ((π d).symm a) (Finset.univ.filter (fun u : Fin (r d) => u.val < k ∧ π d u < a)) ⊆
              Finset.univ.filter (fun u : Fin (r d) => u.val < k ∧ π d u < b) := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, by simpa using hab⟩
            · obtain ⟨_, huk, hult⟩ := Finset.mem_filter.mp hu'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk, hult.trans hab⟩
          have hnot : (π d).symm a ∉ Finset.univ.filter (fun u : Fin (r d) => u.val < k ∧ π d u < a) := by
            intro hmem; have := (Finset.mem_filter.mp hmem).2.2; simp at this
          have := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hnot] at this; exact this
        have ha_lt : a.val < R := by omega
        have hab_val : a.val < b.val := hab
        by_cases ha : ((π d).symm a).val < k
        · have hq1 := hq_lt ha
          have hmul : (gapPos π d k a + 1) * (100 * B0) ≤ gapPos π d k b * (100 * B0) := Nat.mul_le_mul_right _ hq1
          by_cases hb : ((π d).symm b).val < k
          · simp only [ha, hb, ↓reduceIte]
            have : (gapPos π d k b + 1) * (100 * B0) = gapPos π d k b * (100 * B0) + 100 * B0 := by ring
            omega
          · simp only [ha, hb, ↓reduceIte]; omega
        · by_cases hb : ((π d).symm b).val < k
          · simp only [ha, hb, ↓reduceIte]
            have hmul : (gapPos π d k a + 1) * (100 * B0) ≤ (gapPos π d k b + 1) * (100 * B0) := Nat.mul_le_mul_right _ (by omega)
            have : (gapPos π d k a + 1) * (100 * B0) = gapPos π d k a * (100 * B0) + 100 * B0 := by ring
            omega
          · simp only [ha, hb, ↓reduceIte]
            rcases eq_or_lt_of_le hq_le with hqeq | hqlt
            · rw [hqeq]; omega
            · have hmul : (gapPos π d k a + 1) * (100 * B0) ≤ gapPos π d k b * (100 * B0) := Nat.mul_le_mul_right _ hqlt
              have : (gapPos π d k a + 1) * (100 * B0) = gapPos π d k a * (100 * B0) + 100 * B0 := by ring
              omega⟩
      have hag_cd : AgreePrefix π k c d f' g' := by
        intro t htc htd htk
        have hmem : f.val (π c ⟨t, htc⟩) ∈ P :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htk⟩)
        have hfle : f.val (π c ⟨t, htc⟩) ≤ M + R := by
          have := Finset.le_sup (f := f.val) (Finset.mem_univ (π c ⟨t, htc⟩)); omega
        dsimp [f', g', compInc, gapStretch]
        simp only [hfle, hmem, Equiv.symm_apply_apply, htk, ↓reduceIte]
        rw [prefixImage_filter_card π c k f (π c ⟨t, htc⟩), gapPos_eq_of_samePrefixType hspt_cd htk htc htd]
      have hag_de : AgreePrefix π k d e g' h' := by
        intro t htd hte htk
        have hmem : h.val (π e ⟨t, hte⟩) ∈ P := by
          rw [hP_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htk⟩)
        have hhle : h.val (π e ⟨t, hte⟩) ≤ M + R := by
          have := Finset.le_sup (f := h.val) (Finset.mem_univ (π e ⟨t, hte⟩)); omega
        dsimp [g', h', compInc, gapStretch]
        simp only [hhle, hmem, Equiv.symm_apply_apply, htk, ↓reduceIte]
        rw [hP_eq, prefixImage_filter_card π e k h (π e ⟨t, hte⟩), gapPos_eq_of_samePrefixType hspt_de htk htd hte]
      exact (H.ordInv hφ c e f h).mp (H.trans (hall_cd f' g' hag_cd) (hall_de g' h' hag_de))
    refine ⟨hbk_ce, ?_, ?_, hall_ce⟩
    · rintro rfl
      let f0 := canonInc π c k (r c) le_rfl 0 (by omega)
      exact H.irrefl ⟨c, f0⟩ (hall_ce f0 f0 (fun _ _ _ _ => rfl))
    · intro ⟨_, ⟨f₂, h₂, hag2, hlt2⟩⟩
      exact H.asym (hall_ce f₂ h₂ hag2) hlt2
  have hB_lt : ∀ k c d, AllLtAt k c d → B c k < B d k := by
    intro k c d hcd
    dsimp [B]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun e he => ?_, fun heq => ?_⟩
    · have hec : AllLtAt k e c := (hmemB k c e).mp he
      exact (hmemB k d e).mpr (hAllLt_trans k e c d hec hcd)
    · have hc_mem : c ∈ Finset.univ.filter (fun e : Fin m => @Decidable.decide (AllLtAt k e d) (Classical.propDecidable _)) :=
        (hmemB k d c).mpr hcd
      rw [← heq] at hc_mem
      exact ((hmemB k c c).mp hc_mem).2.1 rfl
  -- Main induction from `k` up to `max (r c) (r d)`.
  have hmain : ∀ n k (c d : Fin m) (f : Inc (r c)) (g : Inc (r d)),
      r c + r d - 2 * k ≤ n → BlockEq k c d → AgreePrefix π k c d f g →
      (lt ⟨c, f⟩ ⟨d, g⟩ ↔ List.Lex (· < ·) (keyListFrom π B c f k) (keyListFrom π B d g k)) := by
    intro n
    induction n with
    | zero =>
      intro k c d f g hn hbk hag
      have hspt := hBlock_spt k c d hbk
      have hkc_le : k ≤ r c := hspt.1.1
      have hkd_le : k ≤ r d := hspt.1.2
      have hrc : r c = k := by omega
      have hrd : r d = k := by omega
      have hnco : ¬ CoLeadingAt k c d := hno_coLead_end k c d hspt hrc
      unfold keyListFrom
      simp only [hrc, hrd, lt_irrefl, ↓reduceDIte]
      by_cases hcd : c = d
      · subst hcd
        have hfg : f = g := by
          ext i
          let t := (π c).symm i
          have htk : t.val < k := by omega
          have := hag t.val t.isLt t.isLt htk
          simpa [t] using this
        subst hfg
        exact ⟨fun h => (H.irrefl _ h).elim, fun h => by cases h with | rel h => exact (lt_irrefl _ h).elim | cons h => cases h⟩
      · rcases H.total ⟨c, f⟩ ⟨d, g⟩ with hlt | heq | hgt
        · have hall : AllLtAt k c d := by
            refine ⟨hbk, hcd, hnco, fun f' g' hag' => ?_⟩
            rcases H.total ⟨c, f'⟩ ⟨d, g'⟩ with h' | heq' | h'
            · exact h'
            · exact (hcd (congrArg Sigma.fst heq')).elim
            · exact (hnco ⟨⟨f, g, hag, hlt⟩, ⟨f', g', hag', h'⟩⟩).elim
          have hBlt := hB_lt k c d hall
          exact ⟨fun _ => List.Lex.rel hBlt, fun _ => hlt⟩
        · exact (hcd (congrArg Sigma.fst heq)).elim
        · have hall : AllLtAt k d c := by
            refine ⟨hBlock_symm k c d hbk, Ne.symm hcd,
              fun hco => hnco (hCoLead_symm k d c hco), fun g' f' hag' => ?_⟩
            rcases H.total ⟨d, g'⟩ ⟨c, f'⟩ with h' | heq' | h'
            · exact h'
            · exact (hcd (congrArg Sigma.fst heq').symm).elim
            · exact (hnco ⟨⟨f', g', fun t htc htd htk => (hag' t htd htc htk).symm, h'⟩, ⟨f, g, hag, hgt⟩⟩).elim
          have hBlt := hB_lt k d c hall
          exact ⟨fun h => (H.asym h hgt).elim, fun h => (hlex_not_of_gt hBlt h).elim⟩
    | succ n ih =>
      intro k c d f g hn hbk hag
      have hspt := hBlock_spt k c d hbk
      by_cases hco : CoLeadingAt k c d
      · obtain ⟨hkc, hkd, hgap, hcd_lt, hcd_gt⟩ := hcoLead_props k c d hspt hco
        have hBeq : B c k = B d k := hB_eq k c d ⟨hbk, Or.inr hco⟩
        unfold keyListFrom
        simp only [hkc, hkd, ↓reduceDIte, hBeq]
        have hlex_head : ∀ (a : ℕ) (l₁ l₂ : List ℕ), List.Lex (· < ·) (a :: l₁) (a :: l₂) ↔ List.Lex (· < ·) l₁ l₂ := by
          intro a l₁ l₂
          exact ⟨fun h => by cases h with | rel hlt => exact (lt_irrefl _ hlt).elim | cons h' => exact h', List.Lex.cons⟩
        rw [hlex_head]
        rcases lt_trichotomy (f.val (π c ⟨k, hkc⟩)) (g.val (π d ⟨k, hkd⟩)) with hlt | heq | hgt
        · exact ⟨fun _ => List.Lex.rel hlt, fun _ => hcd_lt f g hag hlt⟩
        · rw [heq, hlex_head]
          have hbk1 : BlockEq (k + 1) c d := ⟨hbk, hco⟩
          have hag1 : AgreePrefix π (k + 1) c d f g := by
            intro t htc htd htk
            by_cases hlt : t < k
            · exact hag t htc htd hlt
            · have hteq : t = k := by omega
              subst hteq; exact heq
          exact ih (k + 1) c d f g (by omega) hbk1 hag1
        · exact ⟨fun h => (H.asym h (hcd_gt f g hag hgt)).elim, fun h => (hlex_not_of_gt hgt h).elim⟩
      · by_cases hcd : c = d
        · subst hcd
          have hrc : r c = k := by
            by_contra hne
            have hkc : k < r c := lt_of_le_of_ne hspt.1.1 (Ne.symm hne)
            have hco_self : CoLeadingAt k c c := by
              let f0 := canonInc π c k (r c) le_rfl 0 (by omega)
              let f1 := canonInc π c k (r c) le_rfl 1 (by omega)
              have hag01 : AgreePrefix π k c c f0 f1 := canonInc_agreePrefix π hspt le_rfl le_rfl (by omega) (by omega)
              have h01 : lt ⟨c, f0⟩ ⟨c, f1⟩ := by
                rw [hπ c]
                refine ⟨⟨k, hkc⟩, fun j hj => hag01 j.val j.isLt j.isLt hj,
                  canonInc_lt_of_tag_lt π hkc hkc rfl le_rfl le_rfl (by omega) (by omega) (by omega)⟩
              exact ⟨⟨f0, f1, hag01, h01⟩, ⟨f1, f0, fun t h1 h2 h3 => (hag01 t h1 h2 h3).symm, h01⟩⟩
            exact hco hco_self
          have hfg : f = g := by
            ext i
            let t := (π c).symm i
            have htk : t.val < k := by omega
            have := hag t.val t.isLt t.isLt htk
            simpa [t] using this
          subst hfg
          unfold keyListFrom
          simp only [hrc, lt_irrefl, ↓reduceDIte]
          exact ⟨fun h => (H.irrefl _ h).elim, fun h => by cases h with | rel h => exact (lt_irrefl _ h).elim | cons h => cases h⟩
        · rcases H.total ⟨c, f⟩ ⟨d, g⟩ with hlt | heq | hgt
          · have hall : AllLtAt k c d := by
              refine ⟨hbk, hcd, hco, fun f' g' hag' => ?_⟩
              rcases H.total ⟨c, f'⟩ ⟨d, g'⟩ with h' | heq' | h'
              · exact h'
              · exact (hcd (congrArg Sigma.fst heq')).elim
              · exact (hco ⟨⟨f, g, hag, hlt⟩, ⟨f', g', hag', h'⟩⟩).elim
            have hBlt := hB_lt k c d hall
            unfold keyListFrom
            split_ifs <;> exact ⟨fun _ => List.Lex.rel hBlt, fun _ => hlt⟩
          · exact (hcd (congrArg Sigma.fst heq)).elim
          · have hall : AllLtAt k d c := by
              refine ⟨hBlock_symm k c d hbk, Ne.symm hcd,
                fun hco' => hco (hCoLead_symm k d c hco'), fun g' f' hag' => ?_⟩
              rcases H.total ⟨d, g'⟩ ⟨c, f'⟩ with h' | heq' | h'
              · exact h'
              · exact (hcd (congrArg Sigma.fst heq').symm).elim
              · exact (hco ⟨⟨f', g', fun t htc htd htk => (hag' t htd htc htk).symm, h'⟩, ⟨f, g, hag, hgt⟩⟩).elim
            have hBlt := hB_lt k d c hall
            unfold keyListFrom
            split_ifs <;> exact ⟨fun h => (H.asym h hgt).elim, fun h => (hlex_not_of_gt hBlt h).elim⟩
  refine ⟨π, B, fun c d f g => ?_⟩
  exact hmain (r c + r d) 0 c d f g (by omega) trivial (fun _ _ _ h => (Nat.not_lt_zero _ h).elim)

/-! ### Section 3: Order-Invariance of `evalFaceAct` on Primitives -/

section PrimitiveOrderInvariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

/-- Complement of the image of `f : Inc r` inside `{0, ..., b - 1}`. -/
def faceSetOfInc {r : ℕ} (f : Inc r) (b : ℕ) : Finset ℕ :=
  (Finset.range b).filter (fun n => ∀ i : Fin r, f.val i ≠ n)

theorem faceSetOfInc_subset_range {r : ℕ} (f : Inc r) (b : ℕ) :
    faceSetOfInc f b ⊆ Finset.range b :=
  Finset.filter_subset _ _

theorem faceMap_faceSetOfInc {r : ℕ} (f : Inc r) (b : ℕ) (hb : ∀ i : Fin r, f.val i < b) :
    ∀ k : ℕ, faceMap (faceSetOfInc f b) k =
      if h : k < r then f.val ⟨k, h⟩ else b + (k - r) := by
  let ψ : ℕ → ℕ := fun k => if h : k < r then f.val ⟨k, h⟩ else b + (k - r)
  have hψ_sm : StrictMono ψ := by
    intro i j hij
    dsimp [ψ]
    split_ifs with hi hj hj
    · exact f.prop (show (⟨i, hi⟩ : Fin r) < ⟨j, hj⟩ from hij)
    · have := hb ⟨i, hi⟩; omega
    · omega
    · omega
  have hrange : Set.range ψ = ((faceSetOfInc f b : Finset ℕ) : Set ℕ)ᶜ := by
    ext y
    simp only [Set.mem_range, Set.mem_compl_iff, Finset.mem_coe, faceSetOfInc,
      Finset.mem_filter, Finset.mem_range, not_and, not_forall, not_not]
    constructor
    · rintro ⟨k, rfl⟩ hyb
      dsimp [ψ] at hyb ⊢
      split_ifs at hyb ⊢ with hk
      · exact ⟨⟨k, hk⟩, rfl⟩
      · omega
    · intro h
      by_cases hyb : y < b
      · obtain ⟨i, hi⟩ := h hyb
        refine ⟨i.val, ?_⟩
        dsimp [ψ]; simp [i.isLt, hi]
      · refine ⟨r + (y - b), ?_⟩
        dsimp [ψ]
        have hnot : ¬ r + (y - b) < r := by omega
        simp only [hnot, ↓reduceDIte]
        omega
  have heq : faceMap (faceSetOfInc f b) = ψ :=
    strictMono_eq_of_range_eq (faceMap_strictMono _) hψ_sm
      ((faceMap_range _).trans hrange.symm)
  intro k
  exact congrFun heq k

theorem faceMap_faceSetOfInc_lt {r : ℕ} (f : Inc r) (b : ℕ) (hb : ∀ i : Fin r, f.val i < b)
    (i : Fin r) : faceMap (faceSetOfInc f b) i.val = f.val i := by
  rw [faceMap_faceSetOfInc f b hb i.val, dif_pos i.isLt]

theorem faceMap_faceSetOfInc_self {r : ℕ} (f : Inc r) (b : ℕ) (hb : ∀ i : Fin r, f.val i < b) :
    faceMap (faceSetOfInc f b) r = b := by
  rw [faceMap_faceSetOfInc f b hb r, dif_neg (lt_irrefl r)]; omega

theorem effFace_eq_of_faceMap_eq {S T : Finset ℕ} {b : ℕ}
    (h : ∀ i ≤ b, faceMap S i = faceMap T i) :
    effFace S b = effFace T b := by
  have hmem : ∀ (U : Finset ℕ) (x : ℕ), x ∈ effFace U b ↔
      x < faceMap U b ∧ ∀ i < b, faceMap U i ≠ x := by
    intro U x
    unfold effFace
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxU, hxlt⟩
      refine ⟨hxlt, fun i _ heq => ?_⟩
      rw [← heq] at hxU
      exact faceMap_not_mem U i hxU
    · rintro ⟨hxlt, hne⟩
      refine ⟨?_, hxlt⟩
      by_contra hxnot
      have hrg : x ∈ ((U : Set ℕ)ᶜ) := hxnot
      rw [← faceMap_range U] at hrg
      obtain ⟨i, hi⟩ := hrg
      have hib : i < b := (faceMap_strictMono U).lt_iff_lt.mp (hi.symm ▸ hxlt)
      exact hne i hib hi
  ext x
  rw [hmem S x, hmem T x, h b le_rfl]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => by rw [← h i hi.le]; exact h2 i hi⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => by rw [h i hi.le]; exact h2 i hi⟩

theorem evalFaceAct_eq_of_faceMap_eq (g : Self ho) {S T : Finset ℕ} {x : Set.Iio o}
    (hx : kappa Alg g 0 ≤ x) (h : ∀ i ≤ band g x, faceMap S i = faceMap T i) :
    evalFaceAct g S x = evalFaceAct g T x := by
  rw [evalFaceAct_effFace_eq g S hx, evalFaceAct_effFace_eq g T hx,
    effFace_eq_of_faceMap_eq h]

/-- Induced strict order on `Σ c : Fin m, Inc (band g (p c))` from `evalFaceAct g` on a
    family `p : Fin m → Set.Iio o` of distinct primitives. -/
noncomputable def primLt {m : ℕ} (g : Self ho) (p : Fin m → Set.Iio o)
    (x y : Σ c : Fin m, Inc (band g (p c))) : Prop :=
  let b := max (Finset.univ.sup x.2.val) (Finset.univ.sup y.2.val) + 1
  evalFaceAct g (faceSetOfInc x.2 b) (p x.1) < evalFaceAct g (faceSetOfInc y.2 b) (p y.1)

/-- `evalFaceAct` comparison of `(x, y)` at any common upper bound `b` agrees with `primLt`. -/
theorem evalFaceAct_faceSetOfInc_lt_iff_of_strictMono {m : ℕ} (g : Self ho)
    (p : Fin m → Set.Iio o) (hp : ∀ c, IsPrimitive g (p c))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (x y : Σ c : Fin m, Inc (band g (p c)))
    (b : ℕ) (hbx : ∀ i, x.2.val i < b) (hby : ∀ j, y.2.val j < b) :
    evalFaceAct g (faceSetOfInc (compInc φ hφ x.2) (φ b)) (p x.1) <
      evalFaceAct g (faceSetOfInc (compInc φ hφ y.2) (φ b)) (p y.1) ↔
    evalFaceAct g (faceSetOfInc x.2 b) (p x.1) <
      evalFaceAct g (faceSetOfInc y.2 b) (p y.1) := by
  let φInc : Inc b := ⟨fun i => φ i.val, fun _ _ hab => hφ hab⟩
  have hφInc_lt : ∀ i : Fin b, φInc.val i < φ b := fun i => hφ i.isLt
  let Sφ : Finset ℕ := faceSetOfInc φInc (φ b)
  have hSφ_map : ∀ k ≤ b, faceMap Sφ k = φ k := by
    intro k hk
    rcases hk.eq_or_lt with rfl | hlt
    · exact faceMap_faceSetOfInc_self φInc (φ k) hφInc_lt
    · exact faceMap_faceSetOfInc_lt φInc (φ b) hφInc_lt ⟨k, hlt⟩
  have hact_x : evalFaceAct g (faceSetOfInc (compInc φ hφ x.2) (φ b)) (p x.1) =
      evalFaceAct g Sφ (evalFaceAct g (faceSetOfInc x.2 b) (p x.1)) := by
    rw [evalFaceAct_comp]
    apply evalFaceAct_eq_of_faceMap_eq g (hp x.1).1
    intro i hi
    rw [faceMap_faceComp]
    rcases hi.eq_or_lt with rfl | hlt
    · rw [faceMap_faceSetOfInc_self _ (φ b) (fun j => hφ (hbx j)),
        faceMap_faceSetOfInc_self _ b hbx, hSφ_map b le_rfl]
    · rw [faceMap_faceSetOfInc_lt _ (φ b) (fun j => hφ (hbx j)) ⟨i, hlt⟩,
        faceMap_faceSetOfInc_lt _ b hbx ⟨i, hlt⟩, hSφ_map _ (hbx ⟨i, hlt⟩).le]
      rfl
  have hact_y : evalFaceAct g (faceSetOfInc (compInc φ hφ y.2) (φ b)) (p y.1) =
      evalFaceAct g Sφ (evalFaceAct g (faceSetOfInc y.2 b) (p y.1)) := by
    rw [evalFaceAct_comp]
    apply evalFaceAct_eq_of_faceMap_eq g (hp y.1).1
    intro i hi
    rw [faceMap_faceComp]
    rcases hi.eq_or_lt with rfl | hlt
    · rw [faceMap_faceSetOfInc_self _ (φ b) (fun j => hφ (hby j)),
        faceMap_faceSetOfInc_self _ b hby, hSφ_map b le_rfl]
    · rw [faceMap_faceSetOfInc_lt _ (φ b) (fun j => hφ (hby j)) ⟨i, hlt⟩,
        faceMap_faceSetOfInc_lt _ b hby ⟨i, hlt⟩, hSφ_map _ (hby ⟨i, hlt⟩).le]
      rfl
  rw [hact_x, hact_y]
  exact (evalFaceAct_strictMono g Sφ).lt_iff_lt

theorem evalFaceAct_faceSetOfInc_lt_iff_of_le {m : ℕ} (g : Self ho)
    (p : Fin m → Set.Iio o) (hp : ∀ c, IsPrimitive g (p c))
    (x y : Σ c : Fin m, Inc (band g (p c)))
    {b₁ b₂ : ℕ} (hb12 : b₁ ≤ b₂)
    (hbx : ∀ i, x.2.val i < b₁) (hby : ∀ j, y.2.val j < b₁) :
    evalFaceAct g (faceSetOfInc x.2 b₂) (p x.1) < evalFaceAct g (faceSetOfInc y.2 b₂) (p y.1) ↔
    evalFaceAct g (faceSetOfInc x.2 b₁) (p x.1) < evalFaceAct g (faceSetOfInc y.2 b₁) (p y.1) := by
  let φ : ℕ → ℕ := fun n => if n < b₁ then n else n + (b₂ - b₁)
  have hφ : StrictMono φ := by
    intro a c hac; dsimp [φ]; split_ifs <;> omega
  have hφb : φ b₁ = b₂ := by dsimp [φ]; simp only [lt_irrefl, ↓reduceIte]; omega
  have hφx : compInc φ hφ x.2 = x.2 := by
    ext i; dsimp [compInc, φ]; simp [hbx i]
  have hφy : compInc φ hφ y.2 = y.2 := by
    ext j; dsimp [compInc, φ]; simp [hby j]
  have h := evalFaceAct_faceSetOfInc_lt_iff_of_strictMono g p hp hφ x y b₁ hbx hby
  rw [hφx, hφy, hφb] at h
  exact h

theorem primLt_iff_at_bound {m : ℕ} (g : Self ho)
    (p : Fin m → Set.Iio o) (hp : ∀ c, IsPrimitive g (p c))
    (x y : Σ c : Fin m, Inc (band g (p c)))
    (b : ℕ) (hbx : ∀ i, x.2.val i < b) (hby : ∀ j, y.2.val j < b) :
    primLt g p x y ↔
      evalFaceAct g (faceSetOfInc x.2 b) (p x.1) < evalFaceAct g (faceSetOfInc y.2 b) (p y.1) := by
  let b₀ := max (Finset.univ.sup x.2.val) (Finset.univ.sup y.2.val) + 1
  have hbx₀ : ∀ i, x.2.val i < b₀ := fun i => by
    have := Finset.le_sup (f := x.2.val) (Finset.mem_univ i); dsimp [b₀]; omega
  have hby₀ : ∀ j, y.2.val j < b₀ := fun j => by
    have := Finset.le_sup (f := y.2.val) (Finset.mem_univ j); dsimp [b₀]; omega
  change evalFaceAct g (faceSetOfInc x.2 b₀) (p x.1) < evalFaceAct g (faceSetOfInc y.2 b₀) (p y.1) ↔ _
  rcases le_total b₀ b with hle | hle
  · exact (evalFaceAct_faceSetOfInc_lt_iff_of_le g p hp x y hle hbx₀ hby₀).symm
  · exact evalFaceAct_faceSetOfInc_lt_iff_of_le g p hp x y hle hbx hby

theorem primLt_isMultiMonoOrdInv {m : ℕ} (g : Self ho)
    (p : Fin m → Set.Iio o) (hp : ∀ c, IsPrimitive g (p c)) (hinj : Function.Injective p) :
    IsMultiMonoOrdInv (primLt g p) where
  irrefl x := lt_irrefl _
  trans := by
    intro x y z hxy hyz
    let b := max (max (Finset.univ.sup x.2.val) (Finset.univ.sup y.2.val)) (Finset.univ.sup z.2.val) + 1
    have hbx : ∀ i, x.2.val i < b := fun i => by
      have := Finset.le_sup (f := x.2.val) (Finset.mem_univ i); dsimp [b]; omega
    have hby : ∀ i, y.2.val i < b := fun i => by
      have := Finset.le_sup (f := y.2.val) (Finset.mem_univ i); dsimp [b]; omega
    have hbz : ∀ i, z.2.val i < b := fun i => by
      have := Finset.le_sup (f := z.2.val) (Finset.mem_univ i); dsimp [b]; omega
    rw [primLt_iff_at_bound g p hp x y b hbx hby] at hxy
    rw [primLt_iff_at_bound g p hp y z b hby hbz] at hyz
    rw [primLt_iff_at_bound g p hp x z b hbx hbz]
    exact hxy.trans hyz
  total := by
    intro x y
    let b := max (Finset.univ.sup x.2.val) (Finset.univ.sup y.2.val) + 1
    have hbx : ∀ i, x.2.val i < b := fun i => by
      have := Finset.le_sup (f := x.2.val) (Finset.mem_univ i); dsimp [b]; omega
    have hby : ∀ i, y.2.val i < b := fun i => by
      have := Finset.le_sup (f := y.2.val) (Finset.mem_univ i); dsimp [b]; omega
    rw [primLt_iff_at_bound g p hp x y b hbx hby, primLt_iff_at_bound g p hp y x b hby hbx]
    rcases lt_trichotomy (evalFaceAct g (faceSetOfInc x.2 b) (p x.1))
        (evalFaceAct g (faceSetOfInc y.2 b) (p y.1)) with hlt | heq | hgt
    · exact Or.inl hlt
    · right; left
      have hUx : faceSetOfInc x.2 b ⊆ Finset.range (faceMap (faceSetOfInc x.2 b) (band g (p x.1))) := by
        rw [faceMap_faceSetOfInc_self x.2 b hbx]; exact faceSetOfInc_subset_range x.2 b
      have hUy : faceSetOfInc y.2 b ⊆ Finset.range (faceMap (faceSetOfInc y.2 b) (band g (p y.1))) := by
        rw [faceMap_faceSetOfInc_self y.2 b hby]; exact faceSetOfInc_subset_range y.2 b
      obtain ⟨hUeq, hpeq⟩ := ez_normal_form_unique g (hp x.1) (hp y.1) hUx hUy heq
      have hc : x.1 = y.1 := hinj hpeq
      rcases x with ⟨c, fx⟩
      rcases y with ⟨d, fy⟩
      dsimp only at hc hUeq hbx hby
      subst hc
      congr 1
      ext i
      rw [← faceMap_faceSetOfInc_lt fx b hbx i, ← faceMap_faceSetOfInc_lt fy b hby i, hUeq]
    · exact Or.inr (Or.inr hgt)
  mono := by
    intro c f h hle hne
    let b := max (Finset.univ.sup f.val) (Finset.univ.sup h.val) + 1
    have hbf : ∀ i, f.val i < b := fun i => by
      have := Finset.le_sup (f := f.val) (Finset.mem_univ i); dsimp [b]; omega
    have hbh : ∀ i, h.val i < b := fun i => by
      have := Finset.le_sup (f := h.val) (Finset.mem_univ i); dsimp [b]; omega
    rw [primLt_iff_at_bound g p hp ⟨c, f⟩ ⟨c, h⟩ b hbf hbh]
    have hUf : faceSetOfInc f b ⊆ Finset.range (faceMap (faceSetOfInc f b) (band g (p c))) := by
      rw [faceMap_faceSetOfInc_self f b hbf]; exact faceSetOfInc_subset_range f b
    have hUh : faceSetOfInc h b ⊆ Finset.range (faceMap (faceSetOfInc h b) (band g (p c))) := by
      rw [faceMap_faceSetOfInc_self h b hbh]; exact faceSetOfInc_subset_range h b
    have hfeq : faceMap (faceSetOfInc f b) (band g (p c)) = faceMap (faceSetOfInc h b) (band g (p c)) := by
      rw [faceMap_faceSetOfInc_self f b hbf, faceMap_faceSetOfInc_self h b hbh]
    have hface : ∀ i ≤ band g (p c), faceMap (faceSetOfInc f b) i ≤ faceMap (faceSetOfInc h b) i := by
      intro i hi
      rcases hi.eq_or_lt with rfl | hlt
      · exact hfeq.le
      · rw [faceMap_faceSetOfInc_lt f b hbf ⟨i, hlt⟩, faceMap_faceSetOfInc_lt h b hbh ⟨i, hlt⟩]
        exact hle ⟨i, hlt⟩
    have hact_le := evalFaceAct_le_of_faceMap_le g hUf hUh hfeq hface (p c)
    apply lt_of_le_of_ne hact_le
    intro heq
    obtain ⟨hUeq, _⟩ := ez_normal_form_unique g (hp c) (hp c) hUf hUh heq
    apply hne; ext i
    rw [← faceMap_faceSetOfInc_lt f b hbf i, ← faceMap_faceSetOfInc_lt h b hbh i, hUeq]
  ordInv := by
    intro φ hφ c d f h
    let b := max (Finset.univ.sup f.val) (Finset.univ.sup h.val) + 1
    have hbf : ∀ i, f.val i < b := fun i => by
      have := Finset.le_sup (f := f.val) (Finset.mem_univ i); dsimp [b]; omega
    have hbh : ∀ i, h.val i < b := fun i => by
      have := Finset.le_sup (f := h.val) (Finset.mem_univ i); dsimp [b]; omega
    rw [primLt_iff_at_bound g p hp ⟨c, compInc φ hφ f⟩ ⟨d, compInc φ hφ h⟩ (φ b)
          (fun i => hφ (hbf i)) (fun i => hφ (hbh i)),
        primLt_iff_at_bound g p hp ⟨c, f⟩ ⟨d, h⟩ b hbf hbh]
    exact evalFaceAct_faceSetOfInc_lt_iff_of_strictMono g p hp hφ ⟨c, f⟩ ⟨d, h⟩ b hbf hbh

/-- Helper: extract the `Inc r` tuple of `faceMap U` on `< r`. -/
def incOfFace (U : Finset ℕ) (r : ℕ) : Inc r :=
  ⟨fun i => faceMap U i.val, fun _ _ hab => faceMap_strictMono U hab⟩

theorem evalFaceAct_eq_faceSetOfInc (g : Self ho) (U : Finset ℕ) {p : Set.Iio o}
    (hp : IsPrimitive g p) :
    evalFaceAct g U p =
      evalFaceAct g (faceSetOfInc (incOfFace U (band g p)) (faceMap U (band g p))) p := by
  apply evalFaceAct_eq_of_faceMap_eq g hp.1
  intro i hi
  have hlt : ∀ j : Fin (band g p), (incOfFace U (band g p)).val j < faceMap U (band g p) :=
    fun j => faceMap_strictMono U j.isLt
  rcases hi.eq_or_lt with rfl | hlt_i
  · rw [faceMap_faceSetOfInc_self _ _ hlt]
  · rw [faceMap_faceSetOfInc_lt _ _ hlt ⟨i, hlt_i⟩]; rfl

theorem evalFaceAct_lt_iff_primLt_of_band_eq {m : ℕ} (g : Self ho)
    (p : Fin m → Set.Iio o) (hp : ∀ c, IsPrimitive g (p c))
    {c d : Fin m} {U V : Finset ℕ}
    (hfeq : faceMap U (band g (p c)) = faceMap V (band g (p d))) :
    evalFaceAct g U (p c) < evalFaceAct g V (p d) ↔
      primLt g p ⟨c, incOfFace U (band g (p c))⟩ ⟨d, incOfFace V (band g (p d))⟩ := by
  let b := faceMap U (band g (p c))
  have hbx : ∀ i, (incOfFace U (band g (p c))).val i < b := fun i => faceMap_strictMono U i.isLt
  have hby : ∀ j, (incOfFace V (band g (p d))).val j < b := fun j => by
    dsimp [b]; rw [hfeq]; exact faceMap_strictMono V j.isLt
  rw [primLt_iff_at_bound g p hp _ _ b hbx hby,
    evalFaceAct_eq_faceSetOfInc g U (hp c), evalFaceAct_eq_faceSetOfInc g V (hp d)]
  dsimp [b]; rw [hfeq]

end PrimitiveOrderInvariance

/-! ### Section 4: Explicit Polynomial Primitive Witnesses (`primPoly`) -/

section PolynomialPrimitives

variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg'" => universeAlgebra ho'

/-- Embed `n : ℕ` into `Set.Iio o'`, strictly below `κ'_0`. -/
noncomputable def natIio (g' : Self ho') (n : ℕ) : Set.Iio o' :=
  ⟨(n : Ordinal.{v}), (Ordinal.natCast_lt_omega0 n).trans ((Strong.above_omega g'.prop).trans (kappa Alg' g' 0).prop)⟩

theorem natIio_lt_kappa_zero (g' : Self ho') (n : ℕ) : natIio g' n < kappa Alg' g' 0 :=
  (Ordinal.natCast_lt_omega0 n).trans (Strong.above_omega g'.prop)

theorem natIio_lt_iff (g' : Self ho') {a b : ℕ} : natIio g' a < natIio g' b ↔ a < b := by
  change (a : Ordinal.{v}) < (b : Ordinal.{v}) ↔ a < b
  exact Nat.cast_lt

theorem evalFaceAct_natIio (g' : Self ho') (S : Finset ℕ) (n : ℕ) :
    evalFaceAct g' S (natIio g' n) = natIio g' n :=
  evalFaceAct_fix_of_lt_kappa_zero g' S (natIio_lt_kappa_zero g' n)

/-- Right-associated ordinal power `x ^ d` (as iterated ordinal multiplication). -/
noncomputable def ordPow (x : Ordinal.{v}) : ℕ → Ordinal.{v}
  | 0 => 1
  | d + 1 => ordPow x d * x

theorem ordPow_pos {x : Ordinal.{v}} (hx : 0 < x) : ∀ d : ℕ, 0 < ordPow x d
  | 0 => zero_lt_one
  | d + 1 => pos_iff_ne_zero.mpr (mul_ne_zero (ordPow_pos hx d).ne' hx.ne')

theorem ordPow_succ_left (x : Ordinal.{v}) : ∀ d : ℕ, ordPow x (d + 1) = x * ordPow x d
  | 0 => by simp [ordPow]
  | d + 1 => by
    change ordPow x (d + 1) * x = x * (ordPow x d * x)
    rw [ordPow_succ_left x d, mul_assoc]

theorem ordPow_lt_kappa (g' : Self ho') (n : ℕ) {x : Set.Iio o'}
    (hx : x < kappa Alg' g' n) : ∀ d : ℕ, ordPow x.val d < (kappa Alg' g' n).val
  | 0 => by
    have h1 : (1 : Ordinal.{v}) < Ordinal.omega0 := by simp
    exact h1.trans ((Strong.above_omega g'.prop).trans_le ((kappa_strictMono g').monotone (Nat.zero_le n)))
  | d + 1 => by
    have hd : ordPow x.val d < (kappa Alg' g' n).val := ordPow_lt_kappa g' n hx d
    exact mul_lt_kappa g' n (α := ⟨ordPow x.val d, hd.trans (kappa Alg' g' n).prop⟩) (β := x) hd hx

theorem evalFaceAct_ordPow (g' : Self ho') (S : Finset ℕ) (n : ℕ) {x : Set.Iio o'}
    (hx : x < kappa Alg' g' n) : ∀ d : ℕ,
    (evalFaceAct g' S ⟨ordPow x.val d, (ordPow_lt_kappa g' n hx d).trans (kappa Alg' g' n).prop⟩).val =
      ordPow (evalFaceAct g' S x).val d
  | 0 => by
    have h1 : (⟨ordPow x.val 0, (ordPow_lt_kappa g' n hx 0).trans (kappa Alg' g' n).prop⟩ : Set.Iio o') =
        natIio g' 1 := Subtype.ext (by simp [ordPow, natIio])
    rw [h1, evalFaceAct_natIio]
    simp [ordPow, natIio]
  | d + 1 => by
    have hd : ordPow x.val d < (kappa Alg' g' n).val := ordPow_lt_kappa g' n hx d
    have hmul_lt : ordPow x.val d * x.val < o' := (ordPow_lt_kappa g' n hx (d + 1)).trans (kappa Alg' g' n).prop
    have hm := evalFaceAct_mul g' S ⟨ordPow x.val d, hd.trans (kappa Alg' g' n).prop⟩ x hmul_lt
    change (evalFaceAct g' S ⟨ordPow x.val d * x.val, hmul_lt⟩).val = _
    rw [hm, evalFaceAct_ordPow g' S n hx d]
    rfl

/-- Ordinal polynomial `∑_{i} base^(d - i) * L[i]` with positive exponents `≥ 1`. -/
noncomputable def evalPoly (base : Ordinal.{v}) : ℕ → List Ordinal.{v} → Ordinal.{v}
  | _, [] => 0
  | 0, _ :: _ => 0
  | d + 1, a :: L => ordPow base (d + 1) * a + evalPoly base d L

theorem evalPoly_lt_ordPow {base : Ordinal.{v}} (hb : 0 < base) :
    ∀ (d : ℕ) (L : List Ordinal.{v}), (∀ a ∈ L, a < base) →
      evalPoly base d L < ordPow base (d + 1)
  | 0, [], _ => by simpa [evalPoly, ordPow] using hb
  | 0, _ :: _, _ => by simpa [evalPoly, ordPow] using hb
  | d + 1, [], _ => ordPow_pos hb (d + 2)
  | d + 1, a :: L, hL => by
    have ha : a < base := hL a (by simp)
    have hL' : ∀ x ∈ L, x < base := fun x hx => hL x (by simp [hx])
    have ih := evalPoly_lt_ordPow hb d L hL'
    have h1 : ordPow base (d + 1) * a + evalPoly base d L <
        ordPow base (d + 1) * a + ordPow base (d + 1) :=
      (add_lt_add_iff_left _).mpr ih
    have h2 : ordPow base (d + 1) * a + ordPow base (d + 1) = ordPow base (d + 1) * (a + 1) := by
      rw [mul_add, mul_one]
    have h3 : a + 1 ≤ base := Order.succ_le_of_lt ha
    have h4 : ordPow base (d + 1) * (a + 1) ≤ ordPow base (d + 1) * base :=
      mul_le_mul_right h3 _
    exact h1.trans_le (h2.symm ▸ h4)

theorem evalPoly_lt_iff_lex {base : Ordinal.{v}} (hb : 0 < base) :
    ∀ (d : ℕ) (L₁ L₂ : List Ordinal.{v}),
      L₁.length ≤ d → L₂.length ≤ d →
      (∀ a ∈ L₁, 0 < a ∧ a < base) → (∀ a ∈ L₂, 0 < a ∧ a < base) →
      (evalPoly base d L₁ < evalPoly base d L₂ ↔ List.Lex (· < ·) L₁ L₂)
  | 0, [], [], _, _, _, _ => by simp [evalPoly]
  | 0, _ :: _, _, h1, _, _, _ => by simp at h1
  | 0, _, _ :: _, _, h2, _, _ => by simp at h2
  | d + 1, [], [], _, _, _, _ => by simp [evalPoly]
  | d + 1, [], b :: L₂, _, _, _, hL2 => by
    have hb_pos : 0 < b := (hL2 b (by simp)).1
    have hpos : 0 < ordPow base (d + 1) * b + evalPoly base d L₂ :=
      (pos_iff_ne_zero.mpr (mul_ne_zero (ordPow_pos hb (d + 1)).ne' hb_pos.ne')).trans_le le_self_add
    exact ⟨fun _ => List.Lex.nil, fun _ => hpos⟩
  | d + 1, a :: L₁, [], _, _, _, _ => by
    exact ⟨fun h => (not_lt_of_ge zero_le h).elim, fun h => (by cases h)⟩
  | d + 1, a :: L₁, b :: L₂, h1, h2, hL1, hL2 => by
    have ha := hL1 a (by simp)
    have hb' := hL2 b (by simp)
    have hL1' : ∀ x ∈ L₁, 0 < x ∧ x < base := fun x hx => hL1 x (by simp [hx])
    have hL2' : ∀ x ∈ L₂, 0 < x ∧ x < base := fun x hx => hL2 x (by simp [hx])
    simp only [List.length_cons] at h1 h2
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hlt : evalPoly base (d + 1) (a :: L₁) < evalPoly base (d + 1) (b :: L₂) := by
        dsimp [evalPoly]
        have ih := evalPoly_lt_ordPow hb d L₁ (fun x hx => (hL1' x hx).2)
        have hstep1 : ordPow base (d + 1) * a + evalPoly base d L₁ <
            ordPow base (d + 1) * a + ordPow base (d + 1) := (add_lt_add_iff_left _).mpr ih
        have hstep2 : ordPow base (d + 1) * a + ordPow base (d + 1) = ordPow base (d + 1) * (a + 1) := by
          rw [mul_add, mul_one]
        have hstep3 : ordPow base (d + 1) * (a + 1) ≤ ordPow base (d + 1) * b :=
          mul_le_mul_right (Order.succ_le_of_lt hab) _
        exact hstep1.trans_le (hstep2.symm ▸ hstep3.trans le_self_add)
      exact ⟨fun _ => List.Lex.rel hab, fun _ => hlt⟩
    · dsimp [evalPoly]
      rw [add_lt_add_iff_left, evalPoly_lt_iff_lex hb d L₁ L₂ (by omega) (by omega) hL1' hL2']
      exact ⟨List.Lex.cons, fun h => by
        cases h with
        | rel hlt => exact (lt_irrefl _ hlt).elim
        | cons h' => exact h'⟩
    · have hgt : evalPoly base (d + 1) (b :: L₂) < evalPoly base (d + 1) (a :: L₁) := by
        dsimp [evalPoly]
        have ih := evalPoly_lt_ordPow hb d L₂ (fun x hx => (hL2' x hx).2)
        have hstep1 : ordPow base (d + 1) * b + evalPoly base d L₂ <
            ordPow base (d + 1) * b + ordPow base (d + 1) := (add_lt_add_iff_left _).mpr ih
        have hstep2 : ordPow base (d + 1) * b + ordPow base (d + 1) = ordPow base (d + 1) * (b + 1) := by
          rw [mul_add, mul_one]
        have hstep3 : ordPow base (d + 1) * (b + 1) ≤ ordPow base (d + 1) * a :=
          mul_le_mul_right (Order.succ_le_of_lt hba) _
        exact hstep1.trans_le (hstep2.symm ▸ hstep3.trans le_self_add)
      refine ⟨fun h => (h.trans hgt).false.elim, fun h => ?_⟩
      cases h with
      | rel hab => exact (hba.trans hab).false.elim
      | cons _ => exact (lt_irrefl _ hba).elim

theorem evalPoly_eq_base_mul (base : Ordinal.{v}) :
    ∀ (d : ℕ) (L : List Ordinal.{v}), ∃ Q : Ordinal.{v}, evalPoly base d L = base * Q
  | _, [] => ⟨0, by simp [evalPoly]⟩
  | 0, _ :: _ => ⟨0, by simp [evalPoly]⟩
  | d + 1, a :: L => by
    obtain ⟨Q', hQ'⟩ := evalPoly_eq_base_mul base d L
    refine ⟨ordPow base d * a + Q', ?_⟩
    dsimp [evalPoly]
    rw [ordPow_succ_left, mul_assoc, hQ', ← mul_add]

theorem evalPoly_lt_kappa (g' : Self ho') (n : ℕ) {base : Set.Iio o'}
    (hbase : base < kappa Alg' g' n) :
    ∀ (d : ℕ) (L : List (Set.Iio o')), (∀ a ∈ L, a < kappa Alg' g' n) →
      evalPoly base.val d (L.map Subtype.val) < (kappa Alg' g' n).val
  | _, [], _ => by simpa [evalPoly] using kappa_pos g' n
  | 0, _ :: _, _ => by simpa [evalPoly] using kappa_pos g' n
  | d + 1, a :: L, hL => by
    have ha : a < kappa Alg' g' n := hL a (by simp)
    have hL' : ∀ x ∈ L, x < kappa Alg' g' n := fun x hx => hL x (by simp [hx])
    have hpow : ordPow base.val (d + 1) < (kappa Alg' g' n).val := ordPow_lt_kappa g' n hbase (d + 1)
    have hmul : ordPow base.val (d + 1) * a.val < (kappa Alg' g' n).val :=
      mul_lt_kappa g' n (α := ⟨ordPow base.val (d + 1), hpow.trans (kappa Alg' g' n).prop⟩) (β := a) hpow ha
    have hrest : evalPoly base.val d (L.map Subtype.val) < (kappa Alg' g' n).val :=
      evalPoly_lt_kappa g' n hbase d L hL'
    exact add_lt_kappa g' n
      (α := ⟨ordPow base.val (d + 1) * a.val, hmul.trans (kappa Alg' g' n).prop⟩)
      (β := ⟨evalPoly base.val d (L.map Subtype.val), hrest.trans (kappa Alg' g' n).prop⟩) hmul hrest

theorem evalFaceAct_evalPoly (g' : Self ho') (S : Finset ℕ) (n : ℕ) {base : Set.Iio o'}
    (hbase : base < kappa Alg' g' n) :
    ∀ (d : ℕ) (L : List (Set.Iio o')) (hL : ∀ a ∈ L, a < kappa Alg' g' n),
      (evalFaceAct g' S ⟨evalPoly base.val d (L.map Subtype.val),
        (evalPoly_lt_kappa g' n hbase d L hL).trans (kappa Alg' g' n).prop⟩).val =
      evalPoly (evalFaceAct g' S base).val d (L.map (fun a => (evalFaceAct g' S a).val))
  | d, [], hL => by
    have h0 : (⟨evalPoly base.val d ([].map Subtype.val),
        (evalPoly_lt_kappa g' n hbase d [] hL).trans (kappa Alg' g' n).prop⟩ : Set.Iio o') = natIio g' 0 :=
      Subtype.ext (by simp [evalPoly, natIio])
    rw [h0, evalFaceAct_natIio]; simp [evalPoly, natIio]
  | 0, a :: L, hL => by
    have h0 : (⟨evalPoly base.val 0 ((a :: L).map Subtype.val),
        (evalPoly_lt_kappa g' n hbase 0 (a :: L) hL).trans (kappa Alg' g' n).prop⟩ : Set.Iio o') = natIio g' 0 :=
      Subtype.ext (by simp [evalPoly, natIio])
    rw [h0, evalFaceAct_natIio]; simp [evalPoly, natIio]
  | d + 1, a :: L, hL => by
    have ha : a < kappa Alg' g' n := hL a (by simp)
    have hL' : ∀ x ∈ L, x < kappa Alg' g' n := fun x hx => hL x (by simp [hx])
    have hpow : ordPow base.val (d + 1) < (kappa Alg' g' n).val := ordPow_lt_kappa g' n hbase (d + 1)
    have hmul : ordPow base.val (d + 1) * a.val < (kappa Alg' g' n).val :=
      mul_lt_kappa g' n (α := ⟨ordPow base.val (d + 1), hpow.trans (kappa Alg' g' n).prop⟩) (β := a) hpow ha
    have hrest : evalPoly base.val d (L.map Subtype.val) < (kappa Alg' g' n).val :=
      evalPoly_lt_kappa g' n hbase d L hL'
    have hsum_lt : ordPow base.val (d + 1) * a.val + evalPoly base.val d (L.map Subtype.val) < o' :=
      (evalPoly_lt_kappa g' n hbase (d + 1) (a :: L) hL).trans (kappa Alg' g' n).prop
    have ha_act := evalFaceAct_add g' S
      ⟨ordPow base.val (d + 1) * a.val, hmul.trans (kappa Alg' g' n).prop⟩
      ⟨evalPoly base.val d (L.map Subtype.val), hrest.trans (kappa Alg' g' n).prop⟩ hsum_lt
    have hm_act := evalFaceAct_mul g' S
      ⟨ordPow base.val (d + 1), hpow.trans (kappa Alg' g' n).prop⟩ a (hmul.trans (kappa Alg' g' n).prop)
    change (evalFaceAct g' S ⟨ordPow base.val (d + 1) * a.val + evalPoly base.val d (L.map Subtype.val), hsum_lt⟩).val = _
    rw [ha_act, hm_act, evalFaceAct_ordPow g' S n hbase (d + 1), evalFaceAct_evalPoly g' S n hbase d L hL']
    rfl

/-- General primitivity criterion: any ordinal `κ'_r * Q + kappaTail g' r` with `1 ≤ Q` and
    `κ'_r * Q < κ'_{r+1}` has `band g' = r` and `IsPrimitive g'`. -/
theorem kappaMulAddTail_band_and_primitive (g' : Self ho') (r : ℕ) {Q : Ordinal.{v}}
    (hQ1 : (1 : Ordinal.{v}) ≤ Q) (hQlt : (kappa Alg' g' r).val * Q < (kappa Alg' g' (r + 1)).val) :
    let hlt : (kappa Alg' g' r).val * Q + (kappaTail g' r).val < o' :=
      (add_lt_kappa g' (r + 1)
        (α := ⟨(kappa Alg' g' r).val * Q, hQlt.trans (kappa Alg' g' (r + 1)).prop⟩)
        (β := kappaTail g' r) hQlt
        ((kappaTailOrd_lt_kappa g' r).trans (kappa_strictMono g' (Nat.lt_succ_self r)))).trans
        (kappa Alg' g' (r + 1)).prop
    let p : Set.Iio o' := ⟨(kappa Alg' g' r).val * Q + (kappaTail g' r).val, hlt⟩
    band g' p = r ∧ IsPrimitive g' p := by
  intro hlt p
  have hge_r : kappa Alg' g' r ≤ p := by
    have h1 : (kappa Alg' g' r).val ≤ (kappa Alg' g' r).val * Q := by
      simpa [mul_one] using mul_le_mul_right hQ1 (kappa Alg' g' r).val
    exact h1.trans le_self_add
  have hlt_r1 : p < kappa Alg' g' (r + 1) :=
    add_lt_kappa g' (r + 1)
      (α := ⟨(kappa Alg' g' r).val * Q, hQlt.trans (kappa Alg' g' (r + 1)).prop⟩)
      (β := kappaTail g' r) hQlt
      ((kappaTailOrd_lt_kappa g' r).trans (kappa_strictMono g' (Nat.lt_succ_self r)))
  have hband : band g' p = r := band_eq_iff g' ⟨hge_r, hlt_r1⟩
  refine ⟨hband, ((kappa_strictMono g').monotone (Nat.zero_le r)).trans hge_r, fun k hk => ?_⟩
  rw [hband] at hk
  rintro ⟨y, hy⟩
  let κ_prev := kappa Alg' g' (r - 1)
  have hprev_ne : κ_prev.val ≠ 0 := (kappa_pos g' (r - 1)).ne'
  let qv := y.val / κ_prev.val
  let remv := y.val % κ_prev.val
  have hrem_lt : remv < κ_prev.val := Ordinal.mod_lt y.val hprev_ne
  have hdecomp : κ_prev.val * qv + remv = y.val := Ordinal.div_add_mod y.val κ_prev.val
  have hq_le : qv ≤ y.val := by
    rw [Ordinal.div_le hprev_ne]
    have h1 : (1 : Ordinal.{v}) ≤ κ_prev.val := Order.one_le_iff_pos.mpr (kappa_pos g' (r - 1))
    have h2 : Order.succ y.val ≤ κ_prev.val * Order.succ y.val := by
      simpa [one_mul] using mul_le_mul_left h1 (Order.succ y.val)
    exact (Order.lt_succ y.val).trans_le h2
  let q : Set.Iio o' := ⟨qv, hq_le.trans_lt y.prop⟩
  let rem : Set.Iio o' := ⟨remv, hrem_lt.trans κ_prev.prop⟩
  have hmul_lt : κ_prev.val * q.val < o' :=
    (le_self_add (a := κ_prev.val * q.val) (b := rem.val)).trans_lt (hdecomp.symm ▸ y.prop)
  have hy_eq : y = ⟨κ_prev.val * q.val + rem.val, hdecomp.symm ▸ y.prop⟩ := Subtype.ext hdecomp.symm
  have hact1 := act_add (tower g' k) ⟨κ_prev.val * q.val, hmul_lt⟩ rem (hdecomp.symm ▸ y.prop)
  have hact2 := act_mul (tower g' k) κ_prev q hmul_lt
  rw [← hy_eq, hy, hact2] at hact1
  have hkr : (Alg').act (tower g' k) κ_prev = kappa Alg' g' r := by
    rw [act_tower_kappa, dMap_of_le (by omega)]
    congr 1; omega
  rw [hkr] at hact1
  have hrem_act_lt : ((Alg').act (tower g' k) rem).val < (kappa Alg' g' r).val := by
    rw [← hkr]
    exact (Alg').act_strictMono (tower g' k) hrem_lt
  have htail_lt : (kappaTail g' r).val < (kappa Alg' g' r).val := kappaTailOrd_lt_kappa g' r
  have hmod1 : ((kappa Alg' g' r).val * Q + (kappaTail g' r).val) % (kappa Alg' g' r).val =
      (kappaTail g' r).val := by
    rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt htail_lt]
  have hmod2 : ((kappa Alg' g' r).val * ((Alg').act (tower g' k) q).val + ((Alg').act (tower g' k) rem).val) %
      (kappa Alg' g' r).val = ((Alg').act (tower g' k) rem).val := by
    rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hrem_act_lt]
  have hrem_eq : ((Alg').act (tower g' k) rem).val = (kappaTail g' r).val := by
    change (kappa Alg' g' r).val * Q + (kappaTail g' r).val =
      (kappa Alg' g' r).val * ((Alg').act (tower g' k) q).val + ((Alg').act (tower g' k) rem).val at hact1
    rw [← hmod2, ← hact1, hmod1]
  exact kappaTail_not_mem_range_tower g' hk ⟨rem, Subtype.ext hrem_eq⟩

/-- Coefficient list in `Set.Iio o'` corresponding to `keyListFrom π B c _ k`. -/
noncomputable def coeffListFrom (g' : Self ho') {r : ℕ} (π : Equiv.Perm (Fin r))
    (B : ℕ → ℕ) (k : ℕ) : List (Set.Iio o') :=
  if hk : k < r then
    natIio g' (B k + 1) :: kappa Alg' g' (π ⟨k, hk⟩) :: coeffListFrom g' π B (k + 1)
  else
    [natIio g' (B k + 1)]
termination_by r - k

theorem coeffListFrom_length (g' : Self ho') {r : ℕ} (π : Equiv.Perm (Fin r))
    (B : ℕ → ℕ) (k : ℕ) (hk : k ≤ r) :
    (coeffListFrom g' π B k).length = 2 * (r - k) + 1 := by
  unfold coeffListFrom
  split_ifs with hlt
  · simp only [List.length_cons]
    have ih := coeffListFrom_length g' π B (k + 1) hlt
    omega
  · simp; omega
termination_by r - k

theorem coeffListFrom_mem_lt (g' : Self ho') {r : ℕ} (π : Equiv.Perm (Fin r))
    (B : ℕ → ℕ) (k : ℕ) :
    ∀ a ∈ coeffListFrom g' π B k, a < kappa Alg' g' r := by
  unfold coeffListFrom
  split_ifs with hlt
  · intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | rfl | ha'
    · exact (natIio_lt_kappa_zero g' _).trans_le ((kappa_strictMono g').monotone (Nat.zero_le r))
    · exact kappa_strictMono g' (π ⟨k, hlt⟩).isLt
    · exact coeffListFrom_mem_lt g' π B (k + 1) a ha'
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact (natIio_lt_kappa_zero g' _).trans_le ((kappa_strictMono g').monotone (Nat.zero_le r))
termination_by r - k

theorem coeffListFrom_mem_pos (g' : Self ho') {r : ℕ} (π : Equiv.Perm (Fin r))
    (B : ℕ → ℕ) (k : ℕ) :
    ∀ a ∈ coeffListFrom g' π B k, (0 : Ordinal.{v}) < a.val := by
  unfold coeffListFrom
  split_ifs with hlt
  · intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | rfl | ha'
    · exact show (0 : Ordinal.{v}) < ((B k + 1 : ℕ) : Ordinal.{v}) from by exact_mod_cast Nat.succ_pos (B k)
    · exact kappa_pos g' _
    · exact coeffListFrom_mem_pos g' π B (k + 1) a ha'
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact show (0 : Ordinal.{v}) < ((B k + 1 : ℕ) : Ordinal.{v}) from by exact_mod_cast Nat.succ_pos (B k)
termination_by r - k

/-- The polynomial primitive `primPoly g' R r π B : Set.Iio o'` of band `r ≤ R`. -/
noncomputable def primPoly (g' : Self ho') (R : ℕ) {r : ℕ} (π : Equiv.Perm (Fin r))
    (B : ℕ → ℕ) : Set.Iio o' :=
  let D := 2 * R + 1
  let L := coeffListFrom g' π B 0
  let hbase : kappa Alg' g' r < kappa Alg' g' (r + 1) := kappa_strictMono g' (Nat.lt_succ_self r)
  let hL : ∀ a ∈ L, a < kappa Alg' g' (r + 1) := fun a ha =>
    (coeffListFrom_mem_lt g' π B 0 a ha).trans hbase
  let hpoly_lt : evalPoly (kappa Alg' g' r).val D (L.map Subtype.val) < (kappa Alg' g' (r + 1)).val :=
    evalPoly_lt_kappa g' (r + 1) hbase D L hL
  let htail_lt : (kappaTail g' r).val < (kappa Alg' g' (r + 1)).val :=
    (kappaTailOrd_lt_kappa g' r).trans hbase
  ⟨evalPoly (kappa Alg' g' r).val D (L.map Subtype.val) + (kappaTail g' r).val,
    (add_lt_kappa g' (r + 1)
      (α := ⟨_, hpoly_lt.trans (kappa Alg' g' (r + 1)).prop⟩)
      (β := kappaTail g' r) hpoly_lt htail_lt).trans (kappa Alg' g' (r + 1)).prop⟩

theorem primPoly_band_and_primitive (g' : Self ho') (R : ℕ) {r : ℕ} (π : Equiv.Perm (Fin r))
    (B : ℕ → ℕ) :
    band g' (primPoly g' R π B) = r ∧ IsPrimitive g' (primPoly g' R π B) := by
  let D := 2 * R + 1
  let L := coeffListFrom g' π B 0
  let hbase : kappa Alg' g' r < kappa Alg' g' (r + 1) := kappa_strictMono g' (Nat.lt_succ_self r)
  let hL : ∀ a ∈ L, a < kappa Alg' g' (r + 1) := fun a ha =>
    (coeffListFrom_mem_lt g' π B 0 a ha).trans hbase
  have hpoly_lt : evalPoly (kappa Alg' g' r).val D (L.map Subtype.val) < (kappa Alg' g' (r + 1)).val :=
    evalPoly_lt_kappa g' (r + 1) hbase D L hL
  obtain ⟨Q, hQ⟩ := evalPoly_eq_base_mul (kappa Alg' g' r).val D (L.map Subtype.val)
  have hQ_pos : (0 : Ordinal.{v}) < Q := by
    by_contra h0
    have hQ0 : Q = 0 := le_antisymm (not_lt.mp h0) zero_le
    rw [hQ0, mul_zero] at hQ
    have hhead : ∃ L', L = natIio g' (B 0 + 1) :: L' := by
      dsimp [L]; unfold coeffListFrom; split_ifs <;> exact ⟨_, rfl⟩
    obtain ⟨L', hL'⟩ := hhead
    rw [hL'] at hQ
    dsimp [D, evalPoly] at hQ
    have hnat_pos : (0 : Ordinal.{v}) < (natIio g' (B 0 + 1)).val := by
      dsimp [natIio]; exact_mod_cast Nat.succ_pos (B 0)
    have hpos : (0 : Ordinal.{v}) <
        ordPow (kappa Alg' g' r).val (2 * R + 1) * (natIio g' (B 0 + 1)).val +
        evalPoly (kappa Alg' g' r).val (2 * R) (L'.map Subtype.val) :=
      (pos_iff_ne_zero.mpr (mul_ne_zero (ordPow_pos (kappa_pos g' r) (2 * R + 1)).ne' hnat_pos.ne')).trans_le le_self_add
    exact hpos.ne' hQ
  have hQ1 : (1 : Ordinal.{v}) ≤ Q := Order.one_le_iff_pos.mpr hQ_pos
  have hQlt : (kappa Alg' g' r).val * Q < (kappa Alg' g' (r + 1)).val := hQ ▸ hpoly_lt
  have hres := kappaMulAddTail_band_and_primitive g' r hQ1 hQlt
  have heq : primPoly g' R π B = ⟨(kappa Alg' g' r).val * Q + (kappaTail g' r).val, by
      rw [← hQ]; exact (primPoly g' R π B).prop⟩ := Subtype.ext (by dsimp [primPoly]; rw [hQ])
  rw [heq]; exact hres

theorem coeffList_lex_iff_keyList {m : ℕ} {r : Fin m → ℕ}
    (g' : Self ho') (π : ∀ c, Equiv.Perm (Fin (r c))) (B : Fin m → ℕ → ℕ)
    (c d : Fin m) (U V : Finset ℕ) :
    ∀ n k, r c + r d - 2 * k ≤ n →
      (List.Lex (· < ·)
        ((coeffListFrom g' (π c) (B c) k).map (fun a => (evalFaceAct g' U a).val))
        ((coeffListFrom g' (π d) (B d) k).map (fun a => (evalFaceAct g' V a).val)) ↔
       List.Lex (· < ·)
        (keyListFrom π B c (incOfFace U (r c)) k)
        (keyListFrom π B d (incOfFace V (r d)) k)) := by
  have hlex_cons : ∀ {a b : Ordinal.{v}} {x y : ℕ} {l₁ l₂ : List Ordinal.{v}} {m₁ m₂ : List ℕ},
      (a < b ↔ x < y) → (a = b ↔ x = y) →
      (List.Lex (· < ·) l₁ l₂ ↔ List.Lex (· < ·) m₁ m₂) →
      (List.Lex (· < ·) (a :: l₁) (b :: l₂) ↔ List.Lex (· < ·) (x :: m₁) (y :: m₂)) := by
    intro a b x y l₁ l₂ m₁ m₂ hlt_iff heq_iff htail
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact ⟨fun _ => List.Lex.rel hxy, fun _ => List.Lex.rel (hlt_iff.mpr hxy)⟩
    · have hab : a = b := heq_iff.mpr rfl
      subst hab
      constructor
      · intro h; cases h with
        | rel h' => exact (lt_irrefl _ h').elim
        | cons h' => exact List.Lex.cons (htail.mp h')
      · intro h; cases h with
        | rel h' => exact (lt_irrefl _ h').elim
        | cons h' => exact List.Lex.cons (htail.mpr h')
    · have hba : b < a := by
        rcases lt_trichotomy a b with hab | rfl | hba
        · exact (hyx.trans (hlt_iff.mp hab)).false.elim
        · exact (lt_irrefl _ (heq_iff.mp rfl ▸ hyx)).elim
        · exact hba
      constructor
      · intro h; cases h with
        | rel h' => exact (hba.trans h').false.elim
        | cons _ => exact (lt_irrefl _ hba).elim
      · intro h; cases h with
        | rel h' => exact (hyx.trans h').false.elim
        | cons _ => exact (lt_irrefl _ hyx).elim
  have hnat_lt : ∀ a b : ℕ, (natIio g' (a + 1)).val < (natIio g' (b + 1)).val ↔ a < b := by
    intro a b; dsimp [natIio]; exact_mod_cast (by omega : a + 1 < b + 1 ↔ a < b)
  have hnat_eq : ∀ a b : ℕ, (natIio g' (a + 1)).val = (natIio g' (b + 1)).val ↔ a = b := by
    intro a b; dsimp [natIio]; exact_mod_cast (by omega : a + 1 = b + 1 ↔ a = b)
  intro n
  induction n with
  | zero =>
    intro k hn
    unfold coeffListFrom keyListFrom
    split_ifs with h1 h2 h2
    · omega
    · simp only [List.map_cons, List.map_nil, evalFaceAct_natIio]
      exact hlex_cons (hnat_lt _ _) (hnat_eq _ _) ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · simp only [List.map_cons, List.map_nil, evalFaceAct_natIio]
      exact hlex_cons (hnat_lt _ _) (hnat_eq _ _) ⟨fun _ => List.Lex.nil, fun _ => List.Lex.nil⟩
    · simp only [List.map_cons, List.map_nil, evalFaceAct_natIio]
      exact hlex_cons (hnat_lt _ _) (hnat_eq _ _) ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | succ n ih =>
    intro k hn
    unfold coeffListFrom keyListFrom
    split_ifs with h1 h2 h2
    · simp only [List.map_cons, evalFaceAct_natIio, evalFaceAct_kappa, incOfFace]
      refine hlex_cons (hnat_lt _ _) (hnat_eq _ _) ?_
      have hkap_lt : (kappa Alg' g' (faceMap U (π c ⟨k, h1⟩).val)).val <
          (kappa Alg' g' (faceMap V (π d ⟨k, h2⟩).val)).val ↔
          faceMap U (π c ⟨k, h1⟩).val < faceMap V (π d ⟨k, h2⟩).val :=
        (kappa_strictMono g').lt_iff_lt
      have hkap_eq : (kappa Alg' g' (faceMap U (π c ⟨k, h1⟩).val)).val =
          (kappa Alg' g' (faceMap V (π d ⟨k, h2⟩).val)).val ↔
          faceMap U (π c ⟨k, h1⟩).val = faceMap V (π d ⟨k, h2⟩).val :=
        ⟨fun h => (kappa_strictMono g').injective (Subtype.ext h), fun h => h ▸ rfl⟩
      exact hlex_cons hkap_lt hkap_eq (ih (k + 1) (by omega))
    · simp only [List.map_cons, List.map_nil, evalFaceAct_natIio]
      exact hlex_cons (hnat_lt _ _) (hnat_eq _ _) ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · simp only [List.map_cons, List.map_nil, evalFaceAct_natIio]
      exact hlex_cons (hnat_lt _ _) (hnat_eq _ _) ⟨fun _ => List.Lex.nil, fun _ => List.Lex.nil⟩
    · simp only [List.map_cons, List.map_nil, evalFaceAct_natIio]
      exact hlex_cons (hnat_lt _ _) (hnat_eq _ _) ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem evalFaceAct_primPoly_lt_of_lex {m : ℕ} {r : Fin m → ℕ}
    (g' : Self ho') (R : ℕ) (hR : ∀ c, r c ≤ R)
    (π : ∀ c, Equiv.Perm (Fin (r c))) (B : Fin m → ℕ → ℕ)
    {c d : Fin m} {U V : Finset ℕ}
    (hfeq : faceMap U (r c) = faceMap V (r d))
    (hlex : List.Lex (· < ·) (keyListFrom π B c (incOfFace U (r c)) 0)
                              (keyListFrom π B d (incOfFace V (r d)) 0)) :
    evalFaceAct g' U (primPoly g' R (π c) (B c)) <
      evalFaceAct g' V (primPoly g' R (π d) (B d)) := by
  let b := faceMap U (r c)
  let D := 2 * R + 1
  let Lc := coeffListFrom g' (π c) (B c) 0
  let Ld := coeffListFrom g' (π d) (B d) 0
  let LcU := Lc.map (fun a => (evalFaceAct g' U a).val)
  let LdV := Ld.map (fun a => (evalFaceAct g' V a).val)
  have hlex_ord : List.Lex (· < ·) LcU LdV :=
    (coeffList_lex_iff_keyList g' π B c d U V (r c + r d) 0 (by omega)).mpr hlex
  have hLc_len : LcU.length ≤ D := by
    dsimp [LcU, Lc, D]; rw [List.length_map, coeffListFrom_length g' (π c) (B c) 0 (Nat.zero_le _)]
    have := hR c; omega
  have hLd_len : LdV.length ≤ D := by
    dsimp [LdV, Ld, D]; rw [List.length_map, coeffListFrom_length g' (π d) (B d) 0 (Nat.zero_le _)]
    have := hR d; omega
  have hLc_bnd : ∀ a ∈ LcU, (0 : Ordinal.{v}) < a ∧ a < (kappa Alg' g' b).val := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    have hx_pos : (0 : Ordinal.{v}) < x.val := coeffListFrom_mem_pos g' (π c) (B c) 0 x hx
    have hx_lt : x < kappa Alg' g' (r c) := coeffListFrom_mem_lt g' (π c) (B c) 0 x hx
    refine ⟨hx_pos.trans_le (evalFaceAct_strictMono g' U).le_apply, ?_⟩
    have := evalFaceAct_strictMono g' U hx_lt
    rwa [evalFaceAct_kappa] at this
  have hLd_bnd : ∀ a ∈ LdV, (0 : Ordinal.{v}) < a ∧ a < (kappa Alg' g' b).val := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    have hx_pos : (0 : Ordinal.{v}) < x.val := coeffListFrom_mem_pos g' (π d) (B d) 0 x hx
    have hx_lt : x < kappa Alg' g' (r d) := coeffListFrom_mem_lt g' (π d) (B d) 0 x hx
    refine ⟨hx_pos.trans_le (evalFaceAct_strictMono g' V).le_apply, ?_⟩
    have := evalFaceAct_strictMono g' V hx_lt
    rw [evalFaceAct_kappa, ← hfeq] at this
    exact this
  have hpoly_lt : evalPoly (kappa Alg' g' b).val D LcU < evalPoly (kappa Alg' g' b).val D LdV :=
    (evalPoly_lt_iff_lex (kappa_pos g' b) D LcU LdV hLc_len hLd_len hLc_bnd hLd_bnd).mpr hlex_ord
  obtain ⟨QU, hQU⟩ := evalPoly_eq_base_mul (kappa Alg' g' b).val D LcU
  obtain ⟨QV, hQV⟩ := evalPoly_eq_base_mul (kappa Alg' g' b).val D LdV
  have hQ_lt : QU < QV := by
    by_contra hle
    have hmul : (kappa Alg' g' b).val * QV ≤ (kappa Alg' g' b).val * QU :=
      mul_le_mul_right (not_lt.mp hle) _
    rw [← hQU, ← hQV] at hmul
    exact (hpoly_lt.trans_le hmul).false
  -- Express `evalFaceAct g' U (primPoly ...)` as `κ'_b * QU + evalFaceAct g' U (kappaTail g' (r c))`.
  have hact_c : (evalFaceAct g' U (primPoly g' R (π c) (B c))).val =
      (kappa Alg' g' b).val * QU + (evalFaceAct g' U (kappaTail g' (r c))).val := by
    have hbase : kappa Alg' g' (r c) < kappa Alg' g' (r c + 1) := kappa_strictMono g' (Nat.lt_succ_self _)
    have hLc : ∀ a ∈ Lc, a < kappa Alg' g' (r c + 1) := fun a ha =>
      (coeffListFrom_mem_lt g' (π c) (B c) 0 a ha).trans hbase
    have hpl : evalPoly (kappa Alg' g' (r c)).val D (Lc.map Subtype.val) < (kappa Alg' g' (r c + 1)).val :=
      evalPoly_lt_kappa g' (r c + 1) hbase D Lc hLc
    have ha := evalFaceAct_add g' U
      ⟨evalPoly (kappa Alg' g' (r c)).val D (Lc.map Subtype.val), hpl.trans (kappa Alg' g' (r c + 1)).prop⟩
      (kappaTail g' (r c)) (primPoly g' R (π c) (B c)).prop
    change (evalFaceAct g' U ⟨evalPoly (kappa Alg' g' (r c)).val D (Lc.map Subtype.val) + (kappaTail g' (r c)).val,
      (primPoly g' R (π c) (B c)).prop⟩).val = _
    rw [ha, evalFaceAct_evalPoly g' U (r c + 1) hbase D Lc hLc, evalFaceAct_kappa, hQU]
  have hact_d : (evalFaceAct g' V (primPoly g' R (π d) (B d))).val =
      (kappa Alg' g' b).val * QV + (evalFaceAct g' V (kappaTail g' (r d))).val := by
    have hbase : kappa Alg' g' (r d) < kappa Alg' g' (r d + 1) := kappa_strictMono g' (Nat.lt_succ_self _)
    have hLd : ∀ a ∈ Ld, a < kappa Alg' g' (r d + 1) := fun a ha =>
      (coeffListFrom_mem_lt g' (π d) (B d) 0 a ha).trans hbase
    have hpl : evalPoly (kappa Alg' g' (r d)).val D (Ld.map Subtype.val) < (kappa Alg' g' (r d + 1)).val :=
      evalPoly_lt_kappa g' (r d + 1) hbase D Ld hLd
    have ha := evalFaceAct_add g' V
      ⟨evalPoly (kappa Alg' g' (r d)).val D (Ld.map Subtype.val), hpl.trans (kappa Alg' g' (r d + 1)).prop⟩
      (kappaTail g' (r d)) (primPoly g' R (π d) (B d)).prop
    change (evalFaceAct g' V ⟨evalPoly (kappa Alg' g' (r d)).val D (Ld.map Subtype.val) + (kappaTail g' (r d)).val,
      (primPoly g' R (π d) (B d)).prop⟩).val = _
    rw [ha, evalFaceAct_evalPoly g' V (r d + 1) hbase D Ld hLd, evalFaceAct_kappa, ← hfeq, hQV]
  have htail_lt : (evalFaceAct g' U (kappaTail g' (r c))).val < (kappa Alg' g' b).val := by
    have := evalFaceAct_strictMono g' U
      (show kappaTail g' (r c) < kappa Alg' g' (r c) from kappaTailOrd_lt_kappa g' (r c))
    rwa [evalFaceAct_kappa] at this
  change (evalFaceAct g' U (primPoly g' R (π c) (B c))).val <
    (evalFaceAct g' V (primPoly g' R (π d) (B d))).val
  rw [hact_c, hact_d]
  have h1 : (kappa Alg' g' b).val * QU + (evalFaceAct g' U (kappaTail g' (r c))).val <
      (kappa Alg' g' b).val * QU + (kappa Alg' g' b).val :=
    (add_lt_add_iff_left _).mpr htail_lt
  have h2 : (kappa Alg' g' b).val * QU + (kappa Alg' g' b).val = (kappa Alg' g' b).val * (QU + 1) := by
    rw [mul_add, mul_one]
  have h3 : (kappa Alg' g' b).val * (QU + 1) ≤ (kappa Alg' g' b).val * QV :=
    mul_le_mul_right (Order.succ_le_of_lt hQ_lt) _
  exact h1.trans_le (h2.symm ▸ h3.trans le_self_add)

end PolynomialPrimitives

/-! ### Section 5: Multi-Point Realization and Unconditional `[Finite I]` Pattern Invariance -/

section MultiPointTransfer

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Alg'" => universeAlgebra ho'

/-- Order isomorphism between the face-action orbits of a finite injective primitive family `p`
    and its polynomial witness family `primPoly g' R (π c) (B c)`. -/
private theorem primPoly_act_lt_iff (g : Self ho) (g' : Self ho')
    {m : ℕ} (p : Fin m → Set.Iio o) (hp_prim : ∀ c, IsPrimitive g (p c))
    (hp_inj : Function.Injective p)
    (R : ℕ) (hR : ∀ c, band g (p c) ≤ R)
    (π : ∀ c, Equiv.Perm (Fin (band g (p c)))) (B : Fin m → ℕ → ℕ)
    (hclass : ∀ c d (f : Inc (band g (p c))) (f' : Inc (band g (p d))),
      primLt g p ⟨c, f⟩ ⟨d, f'⟩ ↔
        List.Lex (· < ·) (keyListFrom π B c f 0) (keyListFrom π B d f' 0))
    (c d : Fin m) (U V : Finset ℕ) :
    evalFaceAct g' U (primPoly g' R (π c) (B c)) < evalFaceAct g' V (primPoly g' R (π d) (B d)) ↔
    evalFaceAct g U (p c) < evalFaceAct g V (p d) := by
  have hp'_band : ∀ k : Fin m, band g' (primPoly g' R (π k) (B k)) = band g (p k) := fun k =>
    (primPoly_band_and_primitive g' R (π k) (B k)).1
  have hp'_prim : ∀ k : Fin m, IsPrimitive g' (primPoly g' R (π k) (B k)) := fun k =>
    (primPoly_band_and_primitive g' R (π k) (B k)).2
  have hge_c : kappa Alg g 0 ≤ evalFaceAct g U (p c) :=
    (hp_prim c).1.trans (evalFaceAct_strictMono g U).le_apply
  have hge_d : kappa Alg g 0 ≤ evalFaceAct g V (p d) :=
    (hp_prim d).1.trans (evalFaceAct_strictMono g V).le_apply
  have hge_c' : kappa Alg' g' 0 ≤ evalFaceAct g' U (primPoly g' R (π c) (B c)) :=
    (hp'_prim c).1.trans (evalFaceAct_strictMono g' U).le_apply
  have hge_d' : kappa Alg' g' 0 ≤ evalFaceAct g' V (primPoly g' R (π d) (B d)) :=
    (hp'_prim d).1.trans (evalFaceAct_strictMono g' V).le_apply
  have hbc : band g (evalFaceAct g U (p c)) = faceMap U (band g (p c)) :=
    band_evalFaceAct g U (hp_prim c).1
  have hbd : band g (evalFaceAct g V (p d)) = faceMap V (band g (p d)) :=
    band_evalFaceAct g V (hp_prim d).1
  have hbc' : band g' (evalFaceAct g' U (primPoly g' R (π c) (B c))) = faceMap U (band g (p c)) := by
    rw [band_evalFaceAct g' U (hp'_prim c).1, hp'_band c]
  have hbd' : band g' (evalFaceAct g' V (primPoly g' R (π d) (B d))) = faceMap V (band g (p d)) := by
    rw [band_evalFaceAct g' V (hp'_prim d).1, hp'_band d]
  rcases lt_trichotomy (faceMap U (band g (p c))) (faceMap V (band g (p d))) with hlt | hfeq | hgt
  · exact ⟨fun _ => lt_of_band_lt g hge_c hge_d (by rw [hbc, hbd]; exact hlt),
           fun _ => lt_of_band_lt g' hge_c' hge_d' (by rw [hbc', hbd']; exact hlt)⟩
  · rw [evalFaceAct_lt_iff_primLt_of_band_eq g p hp_prim hfeq]
    have H := primLt_isMultiMonoOrdInv g p hp_prim hp_inj
    rcases H.total ⟨c, incOfFace U (band g (p c))⟩ ⟨d, incOfFace V (band g (p d))⟩ with hlt | heq | hgt
    · have hlex := (hclass c d (incOfFace U (band g (p c))) (incOfFace V (band g (p d)))).mp hlt
      exact ⟨fun _ => hlt, fun _ => evalFaceAct_primPoly_lt_of_lex g' R hR π B hfeq hlex⟩
    · have hcd : c = d := congrArg Sigma.fst heq
      subst hcd
      have hinc : incOfFace U (band g (p c)) = incOfFace V (band g (p c)) :=
        eq_of_heq (Sigma.mk.inj heq).2
      have hact_eq : evalFaceAct g' U (primPoly g' R (π c) (B c)) =
          evalFaceAct g' V (primPoly g' R (π c) (B c)) := by
        apply evalFaceAct_eq_of_faceMap_eq g' (hp'_prim c).1
        intro j hj
        rw [hp'_band c] at hj
        rcases hj.eq_or_lt with rfl | hlt_j
        · exact hfeq
        · exact congrArg (fun f : Inc (band g (p c)) => f.val ⟨j, hlt_j⟩) hinc
      rw [hact_eq, hinc]
      exact ⟨fun h => (lt_irrefl _ h).elim, fun h => (H.irrefl _ h).elim⟩
    · have hlex := (hclass d c (incOfFace V (band g (p d))) (incOfFace U (band g (p c)))).mp hgt
      have hgt' := evalFaceAct_primPoly_lt_of_lex g' R hR π B hfeq.symm hlex
      exact ⟨fun h => (h.trans hgt').false.elim, fun h => (H.asym h hgt).elim⟩
  · have hgt1 : evalFaceAct g V (p d) < evalFaceAct g U (p c) :=
      lt_of_band_lt g hge_d hge_c (by rw [hbc, hbd]; exact hgt)
    have hgt2 : evalFaceAct g' V (primPoly g' R (π d) (B d)) <
        evalFaceAct g' U (primPoly g' R (π c) (B c)) :=
      lt_of_band_lt g' hge_d' hge_c' (by rw [hbc', hbd']; exact hgt)
    exact ⟨fun h => (h.trans hgt2).false.elim, fun h => (h.trans hgt1).false.elim⟩

/-- **Multi-Point Realization Theorem**: For any two strong movers `g : Self ho`, `g' : Self ho'`
    at arbitrary limit ranks `o, o'`, and any finite family `x : I → Set.Iio o`, there exists
    `y : I → Set.Iio o'` preserving both the full linear order `<` on `I` and every equality
    `evalFaceAct · S (· i) = · k` across all `S : Finset ℕ`. -/
theorem realize_family_towerMonoid (g : Self ho) (g' : Self ho')
    {I : Type*} [Finite I] (x : I → Set.Iio o) :
    ∃ y : I → Set.Iio o',
      (∀ i k : I, y i < y k ↔ x i < x k) ∧
      (∀ S : Finset ℕ, ∀ i k : I, evalFaceAct g' S (y i) = y k ↔ evalFaceAct g S (x i) = x k) := by
  classical
  haveI : Fintype I := Fintype.ofFinite I
  -- Choose EZ normal form `(U_x i, p_x i)` for each `i : I` with `κ_0 ≤ x i`.
  have hez : ∀ i : I, ∃ U : Finset ℕ, ∃ p : Set.Iio o,
      kappa Alg g 0 ≤ x i →
        IsPrimitive g p ∧ U ⊆ Finset.range (faceMap U (band g p)) ∧ x i = evalFaceAct g U p := by
    intro i
    by_cases hx : kappa Alg g 0 ≤ x i
    · obtain ⟨U, p, hp, hU, hxeq⟩ := exists_ez_normal_form g hx
      have hU' : U ⊆ Finset.range (faceMap U (band g p)) := by
        rwa [hxeq, band_evalFaceAct g U hp.1] at hU
      exact ⟨U, p, fun _ => ⟨hp, hU', hxeq⟩⟩
    · exact ⟨∅, kappa Alg g 0, fun h => (hx h).elim⟩
  choose U_x p_x h_ez using hez
  -- Collect the finite set of distinct primitives appearing in `{x i | κ_0 ≤ x i}`.
  let Pset : Finset (Set.Iio o) :=
    (Finset.univ.filter (fun i : I => kappa Alg g 0 ≤ x i)).image p_x
  let m : ℕ := Pset.card
  let eP : Pset ≃ Fin m := Finset.equivFin Pset
  let p : Fin m → Set.Iio o := fun c => (eP.symm c).val
  have hp_inj : Function.Injective p := fun c d hcd =>
    eP.symm.injective (Subtype.ext hcd)
  have hp_prim : ∀ c : Fin m, IsPrimitive g (p c) := by
    intro c
    have hmem : p c ∈ Pset := (eP.symm c).prop
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
    rw [← heq]
    exact (h_ez i (Finset.mem_filter.mp hi).2).1
  -- Classify the induced monotone order-invariant strict linear order `primLt g p`.
  obtain ⟨π, B, hclass⟩ := classify_multi_order (primLt_isMultiMonoOrdInv g p hp_prim hp_inj)
  let R : ℕ := Finset.univ.sup (fun c : Fin m => band g (p c))
  have hR : ∀ c : Fin m, band g (p c) ≤ R := fun c =>
    Finset.le_sup (f := fun c : Fin m => band g (p c)) (Finset.mem_univ c)
  -- Build the polynomial primitive witnesses `p' c : Set.Iio o'`.
  let p' : Fin m → Set.Iio o' := fun c => primPoly g' R (π c) (B c)
  have hp'_band : ∀ c : Fin m, band g' (p' c) = band g (p c) := fun c =>
    (primPoly_band_and_primitive g' R (π c) (B c)).1
  have hp'_prim : ∀ c : Fin m, IsPrimitive g' (p' c) := fun c =>
    (primPoly_band_and_primitive g' R (π c) (B c)).2
  -- Verify `evalFaceAct g' U (p' c) < evalFaceAct g' V (p' d) ↔ evalFaceAct g U (p c) < evalFaceAct g V (p d)`.
  have hact_lt_iff : ∀ (c d : Fin m) (U V : Finset ℕ),
      evalFaceAct g' U (p' c) < evalFaceAct g' V (p' d) ↔
      evalFaceAct g U (p c) < evalFaceAct g V (p d) :=
    primPoly_act_lt_iff g g' p hp_prim hp_inj R hR π B hclass
  have hp'_inj : Function.Injective p' := by
    intro c d hcd
    by_contra hne
    have hpne : p c ≠ p d := fun h => hne (hp_inj h)
    rcases lt_trichotomy (p c) (p d) with hlt | heq | hgt
    · have := (hact_lt_iff c d ∅ ∅).mpr (by simpa [evalFaceAct_empty] using hlt)
      simp only [evalFaceAct_empty, hcd] at this
      exact lt_irrefl _ this
    · exact hpne heq
    · have := (hact_lt_iff d c ∅ ∅).mpr (by simpa [evalFaceAct_empty] using hgt)
      simp only [evalFaceAct_empty, hcd] at this
      exact lt_irrefl _ this
  -- Rank function for elements `< κ_0`.
  let belowRank : I → ℕ := fun i => (Finset.univ.filter (fun j : I => x j < x i)).card
  have hbelow_lt : ∀ i k : I, belowRank i < belowRank k ↔ x i < x k := by
    intro i k
    constructor
    · intro hcard
      by_contra hle
      have hsub : Finset.univ.filter (fun j : I => x j < x k) ⊆
          Finset.univ.filter (fun j : I => x j < x i) := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans_le (not_lt.mp hle)⟩
      exact (lt_of_lt_of_le hcard (Finset.card_le_card hsub)).false
    · intro hlt
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans hlt⟩,
        fun heq => ?_⟩
      have hi : i ∈ Finset.univ.filter (fun j : I => x j < x k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [← heq] at hi
      exact (Finset.mem_filter.mp hi).2.false
  -- Define `y : I → Set.Iio o'`.
  let cOf : (i : I) → kappa Alg g 0 ≤ x i → Fin m := fun i hi =>
    eP ⟨p_x i, Finset.mem_image_of_mem p_x (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩
  have hp_cOf : ∀ (i : I) (hi : kappa Alg g 0 ≤ x i), p (cOf i hi) = p_x i := by
    intro i hi; dsimp [p, cOf]; simp
  let y : I → Set.Iio o' := fun i =>
    if hi : kappa Alg g 0 ≤ x i then evalFaceAct g' (U_x i) (p' (cOf i hi))
    else natIio g' (belowRank i)
  refine ⟨y, ?_, ?_⟩
  · -- Order preservation: `y i < y k ↔ x i < x k`.
    intro i k
    by_cases hi : kappa Alg g 0 ≤ x i <;> by_cases hk : kappa Alg g 0 ≤ x k
    · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
      rw [hact_lt_iff (cOf i hi) (cOf k hk) (U_x i) (U_x k), hp_cOf i hi, hp_cOf k hk,
        ← (h_ez i hi).2.2, ← (h_ez k hk).2.2]
    · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
      have h1 : ¬ x i < x k := not_lt.mpr ((not_le.mp hk).le.trans hi)
      have h2 : ¬ evalFaceAct g' (U_x i) (p' (cOf i hi)) < natIio g' (belowRank k) :=
        not_lt.mpr ((natIio_lt_kappa_zero g' _).le.trans
          ((hp'_prim (cOf i hi)).1.trans (evalFaceAct_strictMono g' (U_x i)).le_apply))
      simp [h1, h2]
    · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
      have h1 : x i < x k := (not_le.mp hi).trans_le hk
      have h2 : natIio g' (belowRank i) < evalFaceAct g' (U_x k) (p' (cOf k hk)) :=
        (natIio_lt_kappa_zero g' _).trans_le
          ((hp'_prim (cOf k hk)).1.trans (evalFaceAct_strictMono g' (U_x k)).le_apply)
      simp [h1, h2]
    · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
      rw [natIio_lt_iff, hbelow_lt]
  · -- Action equality preservation: `evalFaceAct g' S (y i) = y k ↔ evalFaceAct g S (x i) = x k`.
    intro S i k
    by_cases hi : kappa Alg g 0 ≤ x i <;> by_cases hk : kappa Alg g 0 ≤ x k
    · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
      have hUi : U_x i ⊆ Finset.range (faceMap (U_x i) (band g (p (cOf i hi)))) := by
        rw [hp_cOf i hi]; exact (h_ez i hi).2.1
      have hUk : U_x k ⊆ Finset.range (faceMap (U_x k) (band g (p (cOf k hk)))) := by
        rw [hp_cOf k hk]; exact (h_ez k hk).2.1
      have hUi' : U_x i ⊆ Finset.range (faceMap (U_x i) (band g' (p' (cOf i hi)))) := by
        rw [hp'_band]; exact hUi
      have hUk' : U_x k ⊆ Finset.range (faceMap (U_x k) (band g' (p' (cOf k hk)))) := by
        rw [hp'_band]; exact hUk
      have hxi : x i = evalFaceAct g (U_x i) (p (cOf i hi)) := by
        rw [hp_cOf i hi]; exact (h_ez i hi).2.2
      have hxk : x k = evalFaceAct g (U_x k) (p (cOf k hk)) := by
        rw [hp_cOf k hk]; exact (h_ez k hk).2.2
      conv_rhs => rw [hxi, hxk]
      rw [evalFaceAct_eq_iff_ez g' S (hp'_prim (cOf i hi)) (hp'_prim (cOf k hk)) hUi' hUk',
        evalFaceAct_eq_iff_ez g S (hp_prim (cOf i hi)) (hp_prim (cOf k hk)) hUi hUk,
        hp'_band (cOf i hi), hp'_inj.eq_iff, hp_inj.eq_iff]
    · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
      have h1 : evalFaceAct g S (x i) ≠ x k :=
        ne_of_gt ((not_le.mp hk).trans_le (hi.trans (evalFaceAct_strictMono g S).le_apply))
      have h2 : evalFaceAct g' S (evalFaceAct g' (U_x i) (p' (cOf i hi))) ≠ natIio g' (belowRank k) :=
        ne_of_gt ((natIio_lt_kappa_zero g' _).trans_le
          (((hp'_prim (cOf i hi)).1.trans (evalFaceAct_strictMono g' (U_x i)).le_apply).trans
            (evalFaceAct_strictMono g' S).le_apply))
      simp [h1, h2]
    · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
      rw [evalFaceAct_natIio, evalFaceAct_fix_of_lt_kappa_zero g S (not_le.mp hi)]
      have h1 : x i ≠ x k := ne_of_lt ((not_le.mp hi).trans_le hk)
      have h2 : natIio g' (belowRank i) ≠ evalFaceAct g' (U_x k) (p' (cOf k hk)) :=
        ne_of_lt ((natIio_lt_kappa_zero g' _).trans_le
          ((hp'_prim (cOf k hk)).1.trans (evalFaceAct_strictMono g' (U_x k)).le_apply))
      simp [h1, h2]
    · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
      rw [evalFaceAct_natIio, evalFaceAct_fix_of_lt_kappa_zero g S (not_le.mp hi)]
      constructor
      · intro heq
        rcases lt_trichotomy (x i) (x k) with hlt | hxeq | hgt
        · exact ((natIio_lt_iff g').mpr ((hbelow_lt i k).mpr hlt) |>.ne heq).elim
        · exact hxeq
        · exact ((natIio_lt_iff g').mpr ((hbelow_lt k i).mpr hgt) |>.ne' heq).elim
      · intro hxeq
        have hbr : belowRank i = belowRank k := by dsimp [belowRank]; rw [hxeq]
        rw [hbr]

/-- **One-way `[Finite I]` transfer across arbitrary limit ranks and unrelated strong movers**
    for any (finite or infinite) subset `W` of the simplicial composition monoid `IsTowerMonoid w`. -/
theorem fin_transfer_towerMonoid
    (z : Self ho) (z' : Self ho') (w : Code)
    (W : Set Code) (hW : ∀ u ∈ W, IsTowerMonoid w u)
    {I : Type*} [Finite I] (P : Pattern I) :
    Observes (universeComp ho) z W P → Observes (universeComp ho') z' W P := by
  rintro ⟨x, hlt_x, hmove_x⟩
  let g := RealizeQiSource.eval (universeComp ho) z w
  let g' := RealizeQiSource.eval (universeComp ho') z' w
  obtain ⟨y, hy_lt, hy_act⟩ := realize_family_towerMonoid g g' x
  refine ⟨y, fun i k => (hy_lt i k).trans (hlt_x i k), fun u hu i k => ?_⟩
  obtain ⟨S, hS⟩ := hW u hu
  rw [eval_hasTowerFace_act z' w hS, hy_act S i k, ← eval_hasTowerFace_act z w hS]
  exact hmove_x u hu i k

/-- **Main Theorem (Unconditional Multi-Point `[Finite I]` Pattern Invariance for `IsTowerMonoid w`)**:
    for any two limit ranks `o, o'`, any two strong movers `z : Self ho`, `z' : Self ho'`,
    any code `w : Code`, any (finite or infinite) `W : Set Code` contained in the simplicial
    composition monoid `IsTowerMonoid w`, any finite index type `I` (`[Finite I]`), and any
    `P : Pattern I`,
    `Observes (universeComp ho) z W P ↔ Observes (universeComp ho') z' W P`. -/
theorem multi_invariant_towerMonoid
    (z : Self ho) (z' : Self ho') (w : Code)
    (W : Set Code) (hW : ∀ u ∈ W, IsTowerMonoid w u)
    {I : Type*} [Finite I] (P : Pattern I) :
    Observes (universeComp ho) z W P ↔ Observes (universeComp ho') z' W P :=
  ⟨fin_transfer_towerMonoid z z' w W hW P, fin_transfer_towerMonoid z' z w W hW P⟩

end MultiPointTransfer

#print axioms classify_single_order
#print axioms classify_multi_order
#print axioms primLt_isMultiMonoOrdInv
#print axioms primPoly_band_and_primitive
#print axioms realize_family_towerMonoid
#print axioms multi_invariant_towerMonoid

end LogicUnity.CrossRepo.GeminiRecoverTowerMonoidMulti
