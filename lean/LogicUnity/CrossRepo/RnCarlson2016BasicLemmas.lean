import LogicUnity.CrossRepo.RnCarlsonIncompressible
import LogicUnity.CrossRepo.RnRowKComponents
import R1Calculator.Correctness

/-!
# Carlson (2016) Structural Properties of `R₂`, Part I (§3, Lemmas 3.1–3.10) in Pure `R₂`

Formalizes unconditionally against `OriginalProblems.Patterns.presents (· ≤ 2) false rows`
(`ρ = 1`, pure `R₂`) the basic lemmas of Timothy J. Carlson,
*Structural Properties of `R₂`, Part I* (arXiv:1603.02106, §3, Lemmas 3.1–3.10),
reusing `IsCovering` and `IsIsoOn` from `RnCarlsonIncompressible`, `laws`/`closed` from
`RnKappaIndex`, and the `≤_k`-component / topological closure machinery from `RnRowKComponents`:

1. **Definitions (`CoversFixed`, `IsIsoFixed`, `CofinalCovers`, `Rel2Down`, `Rel2Up`, `Rel2`)**:
   Pure-`R₂` (`ρ = 1`, every finite set is closed) covering-on-`Y`-fixing-`X` relations,
   `≤₂↓`, `≤₂↑`, and `≤₂ := ≤₂↓ ∧ ≤₂↑`.
2. **Lemma 3.1 (`lemma_3_1`)**: `α <₁ β → IsSuccLimit α`.
3. **Lemma 3.3 (`lemma_3_3`)**: Finite pure-`R₂` isomorphism-type bound on sets of card `≤ n`.
4. **Lemma 3.4 (`lemma_3_4`)**: Cofinal-family characterization of `Rel2Up` (`≤₂↑`), proved both
   ways via `lemma_3_3` pigeonhole (with `𝒴.Nonempty` stated explicitly for the `α = 0` edge case).
5. **Lemma 3.5(2, 3) (`lemma_3_5_2`, `lemma_3_5_3`)**: Cofinal covering pullbacks for `Rel2Down`
   preserving `rows 1 · α`, and tail-isomorphism invariance of `Rel2Up`.
6. **Lemma 3.6(1, 2) (`lemma_3_6_1`, `lemma_3_6_2`)**: Limit targets & cofinal `<₁`-predecessors
   for `α <₂ β`, and cofinal `<₂`-successors for `α <₂ β <₂ γ`.
7. **Lemma 3.7(1–4) (`lemma_3_7_1`–`lemma_3_7_4_*`, `row_forest_linear`)**: Respect, partial orders,
   and forest linearity of `≤₁`, `≤₂↓`, `≤₂↑`, `≤₂`, and `rows 2`.
8. **Lemma 3.8(2–4) (`lemma_3_8_2`–`lemma_3_8_4`)**: Topological closedness of upper/lower cones.
9. **Lemma 3.9 (`lemma_3_9`) & Lemma 3.10 (`lemma_3_10`)**: Covering-extension lemmas for
   `X < Y₁ < Y₂` and `X < Y < α ≤₁ β`.
10. **`R1Calculator` `< ε₀` checks** (`endpoint`, `intervalCheck`, `by decide`) on `NONote`.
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

/-! ### Section 1: Pure-`R₂` Covering Helpers and `≤₂↓` / `≤₂↑` Definitions -/

/-- `h` is a covering of `X ∪ Y` fixing `X` pointwise. -/
def CoversFixed (rows : Rows) (X Y : Finset O) (h : O → O) : Prop :=
  IsCovering rows (X ∪ Y) h ∧ ∀ x ∈ X, h x = x

/-- `h` is a pure-`R₂` isomorphism on `X ∪ Y`, fixing `X` pointwise. -/
def IsIsoFixed (rows : Rows) (X Y : Finset O) (h : O → O) : Prop :=
  IsIsoOn rows (X ∪ Y) h ∧ ∀ x ∈ X, h x = x

/-- `X ∪ Y'` covers `X ∪ Y` via a covering `h` fixing `X` pointwise and mapping `Y` onto `Y'`. -/
def SetCoversFixed (rows : Rows) (X Y Y' : Finset O) : Prop :=
  ∃ h : O → O, CoversFixed rows X Y h ∧ Y.image h = Y'

/-- The image sets `Y'` covering `X ∪ Y` (fixing `X`) occur cofinally below `α`. -/
def CofinalCovers (rows : Rows) (X Y : Finset O) (α : O) : Prop :=
  ∀ u < α, ∃ Y' : Finset O, (∀ y' ∈ Y', u < y' ∧ y' < α) ∧ SetCoversFixed rows X Y Y'

/-- Pure-`R₂` (`ρ = 1`) isomorphism type of a finite set `Z` as `(Z, <, rows 1, rows 2)`. -/
def FinsetIso (rows : Rows) (Z₁ Z₂ : Finset O) : Prop :=
  ∃ h : O → O, IsIsoOn rows Z₁ h ∧ Z₁.image h = Z₂

/-- `X ∪ Y₁` and `X ∪ Y₂` are isomorphic as pure-`R₂` structures via a map fixing `X` pointwise. -/
def SetIsoFixed (rows : Rows) (X Y₁ Y₂ : Finset O) : Prop :=
  ∃ h : O → O, IsIsoFixed rows X Y₁ h ∧ Y₁.image h = Y₂

/-- Carlson (2016) §3 pure-`R₂` relation `α ≤₂↓ β` (every finite set is closed for `ρ = 1`). -/
def Rel2Down (rows : Rows) (α β : O) : Prop :=
  α ≤ β ∧ ∀ (X Y : Finset O),
    (∀ x ∈ X, x < α) → (∀ y ∈ Y, α ≤ y ∧ y < β) →
    ∃ h : O → O, CoversFixed rows X Y h ∧
      (∀ x ∈ X, ∀ y ∈ Y, x < h y) ∧
      (∀ y ∈ Y, h y < α) ∧
      (∀ y ∈ Y, rows 1 y β → rows 1 (h y) α)

/-- Carlson (2016) §3 pure-`R₂` relation `α ≤₂↑ β`. -/
def Rel2Up (rows : Rows) (α β : O) : Prop :=
  α ≤ β ∧ ∀ (X Y : Finset O),
    (∀ x ∈ X, x < α) → (∀ y ∈ Y, y < α) →
    (∀ x ∈ X, ∀ y ∈ Y, x < y) →
    CofinalCovers rows X Y α → CofinalCovers rows X Y β

/-- Carlson (2016) §3 combined relation `α ≤₂ β ↔ α ≤₂↓ β ∧ α ≤₂↑ β`. -/
def Rel2 (rows : Rows) (α β : O) : Prop :=
  Rel2Down rows α β ∧ Rel2Up rows α β

/-! ### Section 1b: Basic `rows 1` / `rows 2` laws from `presents (· ≤ 2) false rows` -/

private theorem row2_trans {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b c : O} (h1 : rows 2 a b) (h2 : rows 2 b c) : rows 2 a c := by
  have hiff1 := (hR.2 2 (by decide : 0 < 2) (by decide : 2 ≤ 2) a b).mp h1
  have hiff2 := (hR.2 2 (by decide : 0 < 2) (by decide : 2 ≤ 2) b c).mp h2
  refine (hR.2 2 (by decide : 0 < 2) (by decide : 2 ≤ 2) a c).mpr ⟨hiff1.1.trans hiff2.1, ?_⟩
  intro blocks hbl n p hsc v hv
  have hv' : ∀ i < n, v i < b := fun i hi => lt_of_lt_of_le (hv i hi) hiff1.1
  exact (hiff1.2 blocks hbl n p hsc v hv).trans (hiff2.2 blocks hbl n p hsc v hv')

private theorem row1_refl_zero_eq {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {β : O} (h1 : rows 1 0 β) : β = 0 := by
  by_contra hne
  have hpos : 0 < β := pos_iff_ne_zero.mpr hne
  have hiff := (hR.2 1 (by decide : 0 < 1) (by decide : 1 ≤ 2) 0 β).mp h1
  have hsat : sigma rows (fun x => x ≤ 2) false β (.neg (.le 0 0)) [1] (fun _ => 0) :=
    ⟨fun _ => 0, fun _ => hpos, by simp [sigma, Matrix.eval]⟩
  have hres := (hiff.2 [1] (by decide) 0 (.neg (.le 0 0)) (by simp [Matrix.inScope]) (fun _ => 0)
    (fun i hi => absurd hi (Nat.not_lt_zero i))).mpr hsat
  obtain ⟨x, hx0, _⟩ := hres
  exact not_lt_bot (hx0 0)

/-! ### Section 2: Lemma 3.1 (Every proper `<₁`-source is a limit ordinal) -/

/-- **Carlson (2016) Part I, Lemma 3.1 (`ρ = 1`)**:
If `α <₁ β` in a pure-`R₂` presentation, then `α` is a limit ordinal. -/
theorem lemma_3_1 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α β : O} (hαβ : α < β) (h1 : rows 1 α β) : IsSuccLimit α := by
  have hpos : 0 < α := by
    by_contra h0
    have hα0 : α = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    subst hα0
    exact hαβ.ne (row1_refl_zero_eq hR h1).symm
  rw [Order.isSuccLimit_iff]
  refine ⟨fun hmin => hpos.ne' (le_antisymm (hmin (bot_le : (0 : O) ≤ α)) bot_le), ?_⟩
  intro γ hγα
  have hγlt : γ < α := hγα.lt
  have hγ1 : Order.succ γ ≤ α := Order.succ_le_of_lt hγlt
  have hαeq : α = Order.succ γ := le_antisymm (by
    by_contra hne
    have : Order.succ γ < α := lt_of_le_of_ne hγ1 (fun heq => hne heq.symm.le)
    exact hγα.2 (Order.lt_succ γ) this) hγ1
  have hiff := (hR.2 1 (by decide : 0 < 1) (by decide : 1 ≤ 2) α β).mp h1
  have hsat : sigma rows (fun x => x ≤ 2) false β (.le 0 1) [1] (fun _ => γ) :=
    ⟨fun _ => α, fun _ => hαβ, by simp [sigma, Matrix.eval, not_le]; exact hγlt⟩
  obtain ⟨x, hxα, hxγ⟩ := (hiff.2 [1] (by decide) 1 (.le 0 1) (by simp [Matrix.inScope])
    (fun _ => γ) (fun _ _ => hγlt)).mpr hsat
  simp only [sigma, Matrix.eval, not_le] at hxγ
  exact not_lt.mpr (Order.le_of_lt_succ (hαeq ▸ hxα 0)) (by simpa using hxγ)

/-! ### Section 3: Lemma 3.3 (Finitely many isomorphism types on `≤ n` points) -/

/-- A pure-`R₂` relational structure on `Fin n` (recording the two binary predicates `r₁, r₂`). -/
structure PureR2Type (n : ℕ) where
  r1 : Fin n → Fin n → Bool
  r2 : Fin n → Fin n → Bool
  deriving DecidableEq

/-- `PureR2Type n` is finite (there are at most `2^(2n²)` boolean relation pairs). -/
instance instFinitePureR2Type (n : ℕ) : Finite (PureR2Type n) := by
  refine Finite.of_injective (fun t : PureR2Type n => (t.r1, t.r2)) ?_
  intro a b h
  cases a; cases b
  simp only [Prod.mk.injEq] at h
  exact congrArg₂ PureR2Type.mk h.1 h.2

/-- Extract the pure-`R₂` isomorphism type of a finite set `Z` via its unique order isomorphism
with `Fin Z.card`. -/
noncomputable def pureR2TypeOf (rows : Rows) (Z : Finset O) : PureR2Type Z.card where
  r1 i j := decide (rows 1 (Z.orderEmbOfFin rfl i) (Z.orderEmbOfFin rfl j))
  r2 i j := decide (rows 2 (Z.orderEmbOfFin rfl i) (Z.orderEmbOfFin rfl j))

/-- Reindex a `PureR2Type` along a cardinality equality. -/
def PureR2Type.cast {m n : ℕ} (h : m = n) (t : PureR2Type m) : PureR2Type n :=
  ⟨fun i j => t.r1 (Fin.cast h.symm i) (Fin.cast h.symm j),
   fun i j => t.r2 (Fin.cast h.symm i) (Fin.cast h.symm j)⟩

theorem PureR2Type.cast_rfl {n : ℕ} (t : PureR2Type n) : PureR2Type.cast rfl t = t := rfl

theorem PureR2Type.cast_cast {l m n : ℕ} (h1 : l = m) (h2 : m = n) (t : PureR2Type l) :
    PureR2Type.cast h2 (PureR2Type.cast h1 t) = PureR2Type.cast (h1.trans h2) t := rfl

/-- Two finite sets of the same cardinality with matching `pureR2TypeOf` are isomorphic as
pure-`R₂` structures via their unique order-preserving bijection. -/
theorem finsetIso_of_pureR2Type_eq {rows : Rows} {Z₁ Z₂ : Finset O}
    (hcard : Z₁.card = Z₂.card)
    (ht : pureR2TypeOf rows Z₁ = PureR2Type.cast hcard.symm (pureR2TypeOf rows Z₂)) :
    FinsetIso rows Z₁ Z₂ := by
  let e₁ := Z₁.orderIsoOfFin rfl
  let e₂ := Z₂.orderIsoOfFin hcard.symm
  let h : O → O := fun x =>
    if hx : x ∈ Z₁ then (e₂ (e₁.symm ⟨x, hx⟩)).1 else x
  refine ⟨h, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    simp only [h, dif_pos hx, dif_pos hy]
    exact e₂.strictMono (e₁.symm.strictMono (by exact hxy))
  · intro x hx y hy
    simp only [h, dif_pos hx, dif_pos hy]
    have h1 := congrFun (congrFun (congrArg PureR2Type.r1 ht) (e₁.symm ⟨x, hx⟩)) (e₁.symm ⟨y, hy⟩)
    simp only [pureR2TypeOf, PureR2Type.cast, decide_eq_decide] at h1
    have hL : (Z₁.orderEmbOfFin rfl (e₁.symm ⟨x, hx⟩)) = x := by
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨x, hx⟩)
    have hR' : (Z₁.orderEmbOfFin rfl (e₁.symm ⟨y, hy⟩)) = y := by
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
    rw [hL, hR'] at h1
    exact h1
  · intro x hx y hy
    simp only [h, dif_pos hx, dif_pos hy]
    have h2 := congrFun (congrFun (congrArg PureR2Type.r2 ht) (e₁.symm ⟨x, hx⟩)) (e₁.symm ⟨y, hy⟩)
    simp only [pureR2TypeOf, PureR2Type.cast, decide_eq_decide] at h2
    have hL : (Z₁.orderEmbOfFin rfl (e₁.symm ⟨x, hx⟩)) = x := by
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨x, hx⟩)
    have hR' : (Z₁.orderEmbOfFin rfl (e₁.symm ⟨y, hy⟩)) = y := by
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
    rw [hL, hR'] at h2
    exact h2
  · ext z
    simp only [Finset.mem_image, h]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [dif_pos hx]
      exact (e₂ (e₁.symm ⟨x, hx⟩)).2
    · intro hz
      refine ⟨(e₁ (e₂.symm ⟨z, hz⟩)).1, (e₁ (e₂.symm ⟨z, hz⟩)).2, ?_⟩
      simp only [dif_pos (e₁ (e₂.symm ⟨z, hz⟩)).2]
      rw [show (⟨(e₁ (e₂.symm ⟨z, hz⟩)).1, (e₁ (e₂.symm ⟨z, hz⟩)).2⟩ : Z₁) =
            e₁ (e₂.symm ⟨z, hz⟩) from rfl, e₁.symm_apply_apply]
      exact congrArg Subtype.val (e₂.apply_symm_apply ⟨z, hz⟩)

/-- **Carlson (2016) Part I, Lemma 3.3 (`ρ = 1`)**:
For every `n : ℕ`, there is a finite type `T` and invariant `τ : Finset O → T` such that any two
finite sets of cardinality `≤ n` with the same `τ` are pure-`R₂` isomorphic. -/
theorem lemma_3_3 (rows : Rows) (n : ℕ) :
    ∃ (T : Type) (_ : Finite T) (τ : Finset O → T),
      ∀ Z₁ Z₂ : Finset O, Z₁.card ≤ n → Z₂.card ≤ n →
        τ Z₁ = τ Z₂ → FinsetIso rows Z₁ Z₂ := by
  refine ⟨Σ k : Fin (n + 1), PureR2Type k.1, inferInstance,
    fun Z => if h : Z.card ≤ n then ⟨⟨Z.card, Nat.lt_succ_of_le h⟩, pureR2TypeOf rows Z⟩
             else ⟨⟨0, Nat.zero_lt_succ n⟩, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩, ?_⟩
  intro Z₁ Z₂ h1 h2 heq
  simp only [dif_pos h1, dif_pos h2] at heq
  have hcard : Z₁.card = Z₂.card :=
    congrArg (fun s : Σ k : Fin (n + 1), PureR2Type k.1 => s.1.1) heq
  refine finsetIso_of_pureR2Type_eq hcard ?_
  have hsig : (⟨⟨Z₁.card, Nat.lt_succ_of_le h1⟩, pureR2TypeOf rows Z₁⟩ :
      Σ k : Fin (n + 1), PureR2Type k.1) =
    ⟨⟨Z₂.card, Nat.lt_succ_of_le h2⟩, pureR2TypeOf rows Z₂⟩ := heq
  have hfun : ∀ {a b : Fin (n + 1)} {ta : PureR2Type a.1} {tb : PureR2Type b.1},
      (⟨a, ta⟩ : Σ k : Fin (n + 1), PureR2Type k.1) = ⟨b, tb⟩ →
      ∀ (hab : a.1 = b.1), ta = PureR2Type.cast hab.symm tb := by
    intro a b ta tb h hab
    cases h
    rfl
  exact hfun hsig hcard

/-! ### Section 4: Lemma 3.4 (Cofinal-family characterization of `≤₂↑`) -/

/-- Composition of two `SetCoversFixed` witnesses with fixed `X`. -/
theorem setCoversFixed_trans {rows : Rows} {X Y₁ Y₂ Y₃ : Finset O}
    (h12 : SetCoversFixed rows X Y₁ Y₂) (h23 : SetCoversFixed rows X Y₂ Y₃) :
    SetCoversFixed rows X Y₁ Y₃ := by
  obtain ⟨h, ⟨hcov, hfix⟩, himg⟩ := h12
  obtain ⟨g, ⟨gcov, gfix⟩, gimg⟩ := h23
  refine ⟨g ∘ h, ⟨?_, fun x hx => by simp [hfix x hx, gfix x hx]⟩, ?_⟩
  · have hsub : (X ∪ Y₁).image h ⊆ X ∪ Y₂ := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      rcases Finset.mem_union.mp hw with hx | hy
      · rw [hfix w hx]; exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (himg ▸ Finset.mem_image_of_mem h hy)
    exact hcov.comp (gcov.mono_set hsub)
  · rw [← Finset.image_image, himg, gimg]

/-- An isomorphism `X ∪ Y₁ ≅ X ∪ Y₂` fixing `X` induces a covering. -/
theorem SetIsoFixed.toSetCoversFixed {rows : Rows} {X Y₁ Y₂ : Finset O}
    (h : SetIsoFixed rows X Y₁ Y₂) : SetCoversFixed rows X Y₁ Y₂ := by
  obtain ⟨f, ⟨hf, hfix⟩, himg⟩ := h
  exact ⟨f, ⟨hf.toCovering, hfix⟩, himg⟩

/-- **Carlson (2016) Part I, Lemma 3.4 (`ρ = 1`)**:
`α ≤₂↑ β` iff `α ≤ β` and for every finite `X ⊆ α`, every nonempty cofinal family `𝒴` of
nonempty finite sets below `α` with `X < Y` for all `Y ∈ 𝒴` and pairwise isomorphic
`X ∪ Y₁ ≅ X ∪ Y₂` (fixing `X`), and every `β' < β`, there exist `Y ∈ 𝒴` and `Y' ⊆ (β', β)`
such that `X ∪ Y'` covers `X ∪ Y` (fixing `X`). -/
theorem lemma_3_4 {rows : Rows} {α β : O} :
    Rel2Up rows α β ↔
      α ≤ β ∧ ∀ (X : Finset O) (𝒴 : Set (Finset O)),
        𝒴.Nonempty →
        (∀ x ∈ X, x < α) →
        (∀ Y ∈ 𝒴, Y.Nonempty ∧ (∀ y ∈ Y, y < α) ∧ (∀ x ∈ X, ∀ y ∈ Y, x < y)) →
        (∀ u < α, ∃ Y ∈ 𝒴, ∀ y ∈ Y, u < y) →
        (∀ Y₁ ∈ 𝒴, ∀ Y₂ ∈ 𝒴, SetIsoFixed rows X Y₁ Y₂) →
        ∀ β' < β, ∃ Y ∈ 𝒴, ∃ Y' : Finset O,
          (∀ y' ∈ Y', β' < y' ∧ y' < β) ∧ SetCoversFixed rows X Y Y' := by
  constructor
  · rintro ⟨hαβ, hup⟩
    refine ⟨hαβ, fun X 𝒴 h𝒴ne hX hY hcof hpairwise β' hβ' => ?_⟩
    obtain ⟨Y₀, hY₀mem⟩ := h𝒴ne
    have hcofY₀ : CofinalCovers rows X Y₀ α := by
      intro u hu
      obtain ⟨Y₁, hY₁mem, hY₁gt⟩ := hcof u hu
      exact ⟨Y₁, fun y₁ hy₁ => ⟨hY₁gt y₁ hy₁, (hY Y₁ hY₁mem).2.1 y₁ hy₁⟩,
        (hpairwise Y₀ hY₀mem Y₁ hY₁mem).toSetCoversFixed⟩
    obtain ⟨Y', hY'bd, hcov⟩ := hup X Y₀ hX (hY Y₀ hY₀mem).2.1 (hY Y₀ hY₀mem).2.2 hcofY₀ β' hβ'
    exact ⟨Y₀, hY₀mem, Y', hY'bd, hcov⟩
  · rintro ⟨hαβ, hfam⟩
    refine ⟨hαβ, fun X Y hX hY hXY hcof β' hβ' => ?_⟩
    by_cases hYne : Y.Nonempty
    · let T := PureR2Type (X.card + Y.card)
      let color : Finset O → T := fun Y' =>
        if h : (X ∪ Y').card = X.card + Y.card then
          PureR2Type.cast h (pureR2TypeOf rows (X ∪ Y'))
        else
          ⟨fun _ _ => false, fun _ _ => false⟩
      let S : T → Set (Finset O) := fun t =>
        {Y' : Finset O | Y'.Nonempty ∧ (∀ y' ∈ Y', y' < α) ∧
          (∀ x ∈ X, ∀ y' ∈ Y', x < y') ∧
          SetCoversFixed rows X Y Y' ∧ color Y' = t}
      have hex_cof : ∃ t : T, ∀ u < α, ∃ Y' ∈ S t, ∀ y' ∈ Y', u < y' := by
        by_contra hnone
        push Not at hnone
        choose bound hbound using hnone
        haveI : Fintype T := Fintype.ofFinite T
        let u₀ : O := Finset.univ.sup (fun t : T => bound t)
        have hu₀ : u₀ < α := by
          by_cases hα0 : α = 0
          · subst hα0
            obtain ⟨y, hy⟩ := hYne
            exact absurd (hY y hy) not_lt_bot
          · refine (Finset.sup_lt_iff (pos_iff_ne_zero.mpr hα0)).mpr fun t _ => (hbound t).1
        obtain ⟨Y', hY'bd, hcov⟩ := hcof u₀ hu₀
        have hY'ne : Y'.Nonempty := by
          obtain ⟨y, hy⟩ := hYne
          obtain ⟨h, -, himg⟩ := hcov
          exact ⟨h y, himg ▸ Finset.mem_image_of_mem h hy⟩
        have hY'lt : ∀ y' ∈ Y', y' < α := fun y' hy' => (hY'bd y' hy').2
        have hXY' : ∀ x ∈ X, ∀ y' ∈ Y', x < y' := fun x hx y' hy' => by
          obtain ⟨h, ⟨hcov', hfix⟩, himg⟩ := hcov
          rw [← himg] at hy'
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
          have := hcov'.1 x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy) (hXY x hx y hy)
          simpa [hfix x hx] using this
        have hmemS : Y' ∈ S (color Y') := ⟨hY'ne, hY'lt, hXY', hcov, rfl⟩
        have hle : bound (color Y') ≤ u₀ := Finset.le_sup (f := bound) (Finset.mem_univ (color Y'))
        obtain ⟨y', hy', hyle⟩ := (hbound (color Y')).2 Y' hmemS
        exact not_lt.mpr (hyle.trans hle) (hY'bd y' hy').1
      obtain ⟨t, ht_cof⟩ := hex_cof
      have hSne : (S t).Nonempty := by
        obtain ⟨y, hy⟩ := hYne
        obtain ⟨Y', hY'mem, _⟩ := ht_cof 0 ((bot_le : 0 ≤ y).trans_lt (hY y hy))
        exact ⟨Y', hY'mem⟩
      have hpairwise : ∀ Y₁ ∈ S t, ∀ Y₂ ∈ S t, SetIsoFixed rows X Y₁ Y₂ := by
        intro Y₁ h1 Y₂ h2
        have hcard_eq : ∀ Y' ∈ S t, (X ∪ Y').card = X.card + Y.card := by
          intro Y' hY'
          have hdisj : Disjoint X Y' := Finset.disjoint_left.mpr fun x hx hy' =>
            lt_irrefl x (hY'.2.2.1 x hx x hy')
          rw [Finset.card_union_of_disjoint hdisj]
          obtain ⟨h, ⟨hcov', -⟩, himg⟩ := hY'.2.2.2.1
          rw [← himg, Finset.card_image_of_injOn]
          intro a ha b hb hab
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact absurd hab (hcov'.1 a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb) hlt).ne
          · rfl
          · exact absurd hab (hcov'.1 b (Finset.mem_union_right _ hb) a (Finset.mem_union_right _ ha) hgt).ne'
        have hc1 := hcard_eq Y₁ h1
        have hc2 := hcard_eq Y₂ h2
        have htype_eq : PureR2Type.cast hc1 (pureR2TypeOf rows (X ∪ Y₁)) =
            PureR2Type.cast hc2 (pureR2TypeOf rows (X ∪ Y₂)) := by
          have e1 := h1.2.2.2.2
          have e2 := h2.2.2.2.2
          simp only [color, dif_pos hc1] at e1
          simp only [color, dif_pos hc2] at e2
          exact e1.trans e2.symm
        have hc12 : (X ∪ Y₁).card = (X ∪ Y₂).card := hc1.trans hc2.symm
        have htype12 : pureR2TypeOf rows (X ∪ Y₁) = PureR2Type.cast hc12.symm (pureR2TypeOf rows (X ∪ Y₂)) := by
          have := congrArg (PureR2Type.cast hc1.symm) htype_eq
          simpa [PureR2Type.cast_cast, PureR2Type.cast_rfl] using this
        obtain ⟨f, hfiso, hfimg⟩ := finsetIso_of_pureR2Type_eq hc12 htype12
        have hXlt1 := h1.2.2.1
        have hXlt2 := h2.2.2.1
        have hf_fixes_X : ∀ x ∈ X, f x = x := by
          intro x hx
          have hcard_lt : (X.filter (· < x)).card = ((X ∪ Y₁).filter (· < x)).card := by
            congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hz, hzx⟩; exact ⟨Or.inl hz, hzx⟩
            · rintro ⟨hz | hz, hzx⟩
              · exact ⟨hz, hzx⟩
              · exact absurd (hzx.trans (hXlt1 x hx z hz)) (lt_irrefl z)
          have hcard_lt2 : (X.filter (· < x)).card = ((X ∪ Y₂).filter (· < x)).card := by
            congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hz, hzx⟩; exact ⟨Or.inl hz, hzx⟩
            · rintro ⟨hz | hz, hzx⟩
              · exact ⟨hz, hzx⟩
              · exact absurd (hzx.trans (hXlt2 x hx z hz)) (lt_irrefl z)
          have himg_lt : ((X ∪ Y₁).filter (· < x)).image f = (X ∪ Y₂).filter (· < f x) := by
            ext w; simp only [Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨z, ⟨hz, hzx⟩, rfl⟩
              exact ⟨hfimg ▸ Finset.mem_image_of_mem f hz,
                hfiso.1 z hz x (Finset.mem_union_left _ hx) hzx⟩
            · rintro ⟨hw, hwf⟩
              rw [← hfimg] at hw
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
              refine ⟨z, ⟨hz, ?_⟩, rfl⟩
              rcases lt_trichotomy z x with hlt | rfl | hgt
              · exact hlt
              · exact absurd hwf (lt_irrefl _)
              · exact absurd (hwf.trans (hfiso.1 x (Finset.mem_union_left _ hx) z hz hgt)) (lt_irrefl _)
          have hfinj : Set.InjOn f ↑((X ∪ Y₁).filter (· < x)) := by
            intro a ha b hb hab
            have ha' : a ∈ X ∪ Y₁ := (Finset.mem_filter.mp ha).1
            have hb' : b ∈ X ∪ Y₁ := (Finset.mem_filter.mp hb).1
            rcases lt_trichotomy a b with hlt | rfl | hgt
            · exact absurd hab (hfiso.1 a ha' b hb' hlt).ne
            · rfl
            · exact absurd hab (hfiso.1 b hb' a ha' hgt).ne'
          have hcard_fx : ((X ∪ Y₂).filter (· < f x)).card = ((X ∪ Y₂).filter (· < x)).card := by
            rw [← himg_lt, Finset.card_image_of_injOn hfinj, ← hcard_lt, hcard_lt2]
          rcases lt_trichotomy (f x) x with hlt | heq | hgt
          · have hss : (X ∪ Y₂).filter (· < f x) ⊂ (X ∪ Y₂).filter (· < x) :=
              Finset.ssubset_iff_subset_ne.mpr
                ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hlt⟩,
                 fun heq' => by
                   have hxmem : f x ∈ (X ∪ Y₂).filter (· < x) :=
                     Finset.mem_filter.mpr ⟨hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_union_left _ hx), hlt⟩
                   rw [← heq'] at hxmem; exact lt_irrefl (f x) (Finset.mem_filter.mp hxmem).2⟩
            exact absurd hcard_fx (Finset.card_lt_card hss).ne
          · exact heq
          · have hss : (X ∪ Y₂).filter (· < x) ⊂ (X ∪ Y₂).filter (· < f x) :=
              Finset.ssubset_iff_subset_ne.mpr
                ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hgt⟩,
                 fun heq' => by
                   have hxmem : x ∈ (X ∪ Y₂).filter (· < f x) :=
                     Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hx, hgt⟩
                   rw [← heq'] at hxmem; exact lt_irrefl x (Finset.mem_filter.mp hxmem).2⟩
            exact absurd hcard_fx.symm (Finset.card_lt_card hss).ne
        refine ⟨f, ⟨hfiso, hf_fixes_X⟩, ?_⟩
        ext w; simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hw : f y ∈ X ∪ Y₂ := hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_union_right _ hy)
          rcases Finset.mem_union.mp hw with hx | hy2
          · exfalso
            have hlt_fy : f y < y := hXlt1 (f y) hx y hy
            have hstep : f (f y) < f y :=
              hfiso.1 (f y) (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy) hlt_fy
            rw [hf_fixes_X (f y) hx] at hstep
            exact lt_irrefl (f y) hstep
          · exact hy2
        · intro hw
          have hw' : w ∈ (X ∪ Y₁).image f := hfimg.symm ▸ Finset.mem_union_right _ hw
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw'
          rcases Finset.mem_union.mp hz with hx | hy1
          · exfalso
            rw [hf_fixes_X z hx] at hw
            exact lt_irrefl z (hXlt2 z hx z hw)
          · exact ⟨z, hy1, rfl⟩
      obtain ⟨Y₁, hY₁mem, Y', hY'bd, hcov1⟩ :=
        hfam X (S t) hSne hX (fun Y' hY' => ⟨hY'.1, hY'.2.1, hY'.2.2.1⟩) ht_cof hpairwise β' hβ'
      exact ⟨Y', hY'bd, setCoversFixed_trans hY₁mem.2.2.2.1 hcov1⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hYne
      subst hYne
      exact ⟨∅, fun _ h => absurd h (Finset.notMem_empty _),
        ⟨id, ⟨LogicUnity.CrossRepo.RnCarlsonIncompressible.isCovering_id rows _, fun _ _ => rfl⟩,
          Finset.image_empty id⟩⟩

/-! ### Section 5: Lemma 3.5 (Cofinal covering pullbacks & tail-isomorphism invariance) -/

/-- **Carlson (2016) Part I, Lemma 3.5(2) (`ρ = 1`)**:
If `α ≤₂↓ β`, `X ⊆ α`, and `Y ⊆ [α, β)` are finite, then there are cofinally many `Ỹ ⊆ α`
such that `X ∪ Ỹ` covers `X ∪ Y` (fixing `X`) and every `y ∈ Y` with `rows 1 y β` maps to
an ordinal `ỹ` with `rows 1 ỹ α`. -/
theorem lemma_3_5_2 {rows : Rows}
    {α β : O} (hd : Rel2Down rows α β) {X Y : Finset O}
    (hX : ∀ x ∈ X, x < α) (hY : ∀ y ∈ Y, α ≤ y ∧ y < β) :
    ∀ u < α, ∃ h : O → O, CoversFixed rows X Y h ∧
      (∀ y ∈ Y, u < h y ∧ h y < α) ∧
      (∀ y ∈ Y, rows 1 y β → rows 1 (h y) α) := by
  intro u hu
  have hX' : ∀ x ∈ insert u X, x < α := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu
    · exact hX x hx'
  obtain ⟨h, ⟨hcov, hfix⟩, hgt, hlt, hrow⟩ := hd.2 (insert u X) Y hX' hY
  have hsub : X ∪ Y ⊆ insert u X ∪ Y :=
    Finset.union_subset_union_left (Finset.subset_insert u X)
  refine ⟨h, ⟨hcov.mono_set hsub, fun x hx => hfix x (Finset.mem_insert_of_mem hx)⟩,
    fun y hy => ⟨hgt u (Finset.mem_insert_self u X) y hy, hlt y hy⟩, hrow⟩

/-- **Carlson (2016) Part I, Lemma 3.5(3) (`ρ = 1`)**:
If `α ≤ β₁, β₂` and `γ₁ ∈ [α, β₁)`, `γ₂ ∈ [α, β₂)` are such that `α ∪ (γ₁, β₁) ≅ α ∪ (γ₂, β₂)`
via mutually cofinal order- and row-preserving bijections fixing `[0, α)` pointwise, then
`α ≤₂↑ β₁ ↔ α ≤₂↑ β₂`. -/
theorem lemma_3_5_3 {rows : Rows} {α β₁ β₂ γ₁ γ₂ : O}
    (hαβ₁ : α ≤ β₁) (hαβ₂ : α ≤ β₂)
    (hγ₁ : α ≤ γ₁ ∧ γ₁ < β₁) (hγ₂ : α ≤ γ₂ ∧ γ₂ < β₂)
    (φ ψ : O → O)
    (hφ_fix : ∀ x < α, φ x = x) (hψ_fix : ∀ x < α, ψ x = x)
    (hφ_map : ∀ z, γ₁ < z → z < β₁ → γ₂ < φ z ∧ φ z < β₂)
    (hψ_map : ∀ z, γ₂ < z → z < β₂ → γ₁ < ψ z ∧ ψ z < β₁)
    (hφ_lt : ∀ a b, (a < α ∨ (γ₁ < a ∧ a < β₁)) → (b < α ∨ (γ₁ < b ∧ b < β₁)) → a < b → φ a < φ b)
    (hψ_lt : ∀ a b, (a < α ∨ (γ₂ < a ∧ a < β₂)) → (b < α ∨ (γ₂ < b ∧ b < β₂)) → a < b → ψ a < ψ b)
    (hφ_inv : ∀ z, γ₂ < z → z < β₂ → φ (ψ z) = z)
    (hψ_inv : ∀ z, γ₁ < z → z < β₁ → ψ (φ z) = z)
    (hφ_r : ∀ k ∈ ({1, 2} : Set ℕ), ∀ a b,
      (a < α ∨ (γ₁ < a ∧ a < β₁)) → (b < α ∨ (γ₁ < b ∧ b < β₁)) → rows k a b → rows k (φ a) (φ b))
    (hψ_r : ∀ k ∈ ({1, 2} : Set ℕ), ∀ a b,
      (a < α ∨ (γ₂ < a ∧ a < β₂)) → (b < α ∨ (γ₂ < b ∧ b < β₂)) → rows k a b → rows k (ψ a) (ψ b)) :
    Rel2Up rows α β₁ ↔ Rel2Up rows α β₂ := by
  have transport : ∀ {b₁ b₂ c₁ c₂ : O} (hc₁ : α ≤ c₁ ∧ c₁ < b₁) (hc₂ : α ≤ c₂ ∧ c₂ < b₂)
      (f g : O → O)
      (hf_fix : ∀ x < α, f x = x)
      (hf_map : ∀ z, c₁ < z → z < b₁ → c₂ < f z ∧ f z < b₂)
      (hg_map : ∀ z, c₂ < z → z < b₂ → c₁ < g z ∧ g z < b₁)
      (hf_lt : ∀ a b, (a < α ∨ (c₁ < a ∧ a < b₁)) → (b < α ∨ (c₁ < b ∧ b < b₁)) → a < b → f a < f b)
      (hfg_inv : ∀ z, c₂ < z → z < b₂ → f (g z) = z)
      (hf_r : ∀ k ∈ ({1, 2} : Set ℕ), ∀ a b,
        (a < α ∨ (c₁ < a ∧ a < b₁)) → (b < α ∨ (c₁ < b ∧ b < b₁)) → rows k a b → rows k (f a) (f b))
      (X Y : Finset O),
      (∀ x ∈ X, x < α) → (∀ y ∈ Y, y < α) →
      CofinalCovers rows X Y b₁ → CofinalCovers rows X Y b₂ := by
    intro b₁ b₂ c₁ c₂ hc₁ hc₂ f g hf_fix hf_map hg_map hf_lt hfg_inv hf_r X Y hX hY hcof u hu
    let u' : O := if hu_gt : c₂ < u then g u else c₁
    have hu'_lt : u' < b₁ := by
      by_cases hu_gt : c₂ < u
      · simp only [u', dif_pos hu_gt]; exact (hg_map u hu_gt hu).2
      · simp only [u', dif_neg hu_gt]; exact hc₁.2
    obtain ⟨Y', hY'bd, h, ⟨hcov, hfix⟩, himg⟩ := hcof u' hu'_lt
    have hY'_gt_c1 : ∀ y' ∈ Y', c₁ < y' := fun y' hy' => by
      have hy1 := (hY'bd y' hy').1
      by_cases hu_gt : c₂ < u
      · simp only [u', dif_pos hu_gt] at hy1
        exact (hg_map u hu_gt hu).1.trans hy1
      · simpa [u', dif_neg hu_gt] using hy1
    refine ⟨Y'.image f, ?_, ?_⟩
    · intro w hw
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hw
      have hy'bd := hY'bd y' hy'
      have hy'c1 := hY'_gt_c1 y' hy'
      refine ⟨?_, (hf_map y' hy'c1 hy'bd.2).2⟩
      by_cases hu_gt : c₂ < u
      · simp only [u', dif_pos hu_gt] at hy'bd
        have hstep : f (g u) < f y' :=
          hf_lt (g u) y' (Or.inr (hg_map u hu_gt hu)) (Or.inr ⟨hy'c1, hy'bd.2⟩) hy'bd.1
        rwa [hfg_inv u hu_gt hu] at hstep
      · exact (not_lt.mp hu_gt).trans_lt (hf_map y' hy'c1 hy'bd.2).1
    · refine ⟨f ∘ h, ⟨⟨?_, ?_, ?_⟩, fun x hx => by simp [hfix x hx, hf_fix x (hX x hx)]⟩, by
        rw [← Finset.image_image, himg]⟩
      · intro a ha b hb hab
        have hdom : ∀ z ∈ X ∪ Y, h z < α ∨ (c₁ < h z ∧ h z < b₁) := fun z hz => by
          rcases Finset.mem_union.mp hz with hx | hy
          · left; rw [hfix z hx]; exact hX z hx
          · right
            have hmem : h z ∈ Y' := himg ▸ Finset.mem_image_of_mem h hy
            exact ⟨hY'_gt_c1 (h z) hmem, (hY'bd (h z) hmem).2⟩
        exact hf_lt (h a) (h b) (hdom a ha) (hdom b hb) (hcov.1 a ha b hb hab)
      · intro a ha b hb hr1
        have hdom : ∀ z ∈ X ∪ Y, h z < α ∨ (c₁ < h z ∧ h z < b₁) := fun z hz => by
          rcases Finset.mem_union.mp hz with hx | hy
          · left; rw [hfix z hx]; exact hX z hx
          · right
            have hmem : h z ∈ Y' := himg ▸ Finset.mem_image_of_mem h hy
            exact ⟨hY'_gt_c1 (h z) hmem, (hY'bd (h z) hmem).2⟩
        exact hf_r 1 (Or.inl rfl) (h a) (h b) (hdom a ha) (hdom b hb) (hcov.2.1 a ha b hb hr1)
      · intro a ha b hb hr2
        have hdom : ∀ z ∈ X ∪ Y, h z < α ∨ (c₁ < h z ∧ h z < b₁) := fun z hz => by
          rcases Finset.mem_union.mp hz with hx | hy
          · left; rw [hfix z hx]; exact hX z hx
          · right
            have hmem : h z ∈ Y' := himg ▸ Finset.mem_image_of_mem h hy
            exact ⟨hY'_gt_c1 (h z) hmem, (hY'bd (h z) hmem).2⟩
        exact hf_r 2 (Or.inr rfl) (h a) (h b) (hdom a ha) (hdom b hb) (hcov.2.2 a ha b hb hr2)
  exact ⟨fun ⟨_, hup⟩ => ⟨hαβ₂, fun X Y hX hY hXY hcof =>
      transport hγ₁ hγ₂ φ ψ hφ_fix hφ_map hψ_map hφ_lt hφ_inv hφ_r X Y hX hY (hup X Y hX hY hXY hcof)⟩,
    fun ⟨_, hup⟩ => ⟨hαβ₁, fun X Y hX hY hXY hcof =>
      transport hγ₂ hγ₁ ψ φ hψ_fix hψ_map hφ_map hψ_lt hψ_inv hψ_r X Y hX hY (hup X Y hX hY hXY hcof)⟩⟩

/-! ### Section 6: Lemma 3.6 (Limit targets and cofinal `<₁`-predecessors) -/

/-- **Carlson (2016) Part I, Lemma 3.6(1) (`ρ = 1`)**:
If `α <₂ β` in a pure-`R₂` presentation, then `α` is a limit of ordinals `γ <₁ α`, and `β` is a
limit ordinal. -/
theorem lemma_3_6_1 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α β : O} (hαβ : α < β) (h2 : rows 2 α β) :
    IsSuccLimit β ∧ (∀ u < α, ∃ γ, u < γ ∧ γ < α ∧ rows 1 γ α) := by
  have h1αβ : rows 1 α β := rows2_rows1 hR h2
  have hlimα : IsSuccLimit α := lemma_3_1 hR hαβ h1αβ
  have hiff := (hR.2 2 (by decide : 0 < 2) (by decide : 2 ≤ 2) α β).mp h2
  constructor
  · have hpos : 0 < β := hlimα.bot_lt.trans hαβ
    rw [Order.isSuccLimit_iff]
    refine ⟨fun hmin => hpos.ne' (le_antisymm (hmin (bot_le : (0 : O) ≤ β)) bot_le), ?_⟩
    intro δ hδβ
    have hδlt : δ < β := hδβ.lt
    have hδ1 : Order.succ δ ≤ β := Order.succ_le_of_lt hδlt
    have hβeq : β = Order.succ δ := le_antisymm (by
      by_contra hne
      have : Order.succ δ < β := lt_of_le_of_ne hδ1 (fun heq => hne heq.symm.le)
      exact hδβ.2 (Order.lt_succ δ) this) hδ1
    obtain ⟨w, hwα, hwmax⟩ := (hiff.2 [1, 1] (by decide) 0 (.le 0 1)
      (by simp [Matrix.inScope]) (fun _ => 0)
      (fun i hi => absurd hi (Nat.not_lt_zero i))).mpr (by
        refine ⟨fun _ => δ, fun _ => hβeq ▸ Order.lt_succ δ, ?_⟩
        rintro ⟨z, hz, h⟩
        simp only [sigma, Matrix.eval, not_le] at h
        exact not_le.mpr (by simpa using h) (Order.le_of_lt_succ (hβeq ▸ hz 0)))
    have hsw : Order.succ (w 0) < α := hlimα.succ_lt (hwα 0)
    exact hwmax ⟨fun _ => Order.succ (w 0), fun _ => hsw, by
      simp [sigma, Matrix.eval]⟩
  · intro u hu
    let p : Matrix := .conj (.neg (.le 1 2)) (.neg (.conj (.le 1 0) (.neg (.row 1 1 0))))
    have hsc : Matrix.inScope ([1, 1].sum + 1) p := by simp [p, Matrix.inScope]
    obtain ⟨γ, hγα, hγall⟩ := (hiff.2 [1, 1] (by decide) 1 p hsc (fun _ => u)
      (fun _ _ => hu)).mpr (by
        refine ⟨fun _ => α, fun _ => hαβ, ?_⟩
        rintro ⟨z, hz, hnot⟩
        simp only [p, sigma, Matrix.eval] at hnot
        apply hnot
        refine ⟨?_, ?_⟩
        · simpa using hu
        · rintro ⟨hαz, hnr⟩
          exact hnr ⟨by decide, (laws hR).between h1αβ (by simpa using hαz) (le_of_lt (hz 0))⟩)
    have huγ : u < γ 0 := by
      by_contra hnot
      have hγu : γ 0 ≤ u := not_lt.mp hnot
      apply hγall
      refine ⟨fun _ => γ 0, fun _ => hγα 0, ?_⟩
      simp only [p, sigma, Matrix.eval]
      intro h
      exact h.1 (by simpa using hγu)
    have hγz : ∀ z, γ 0 ≤ z → z < α → rows 1 (γ 0) z := by
      intro z hle hz
      by_contra hnotr
      apply hγall
      refine ⟨fun _ => z, fun _ => hz, ?_⟩
      simp only [p, sigma, Matrix.eval]
      intro h
      exact h.2 ⟨by simpa using hle, by simpa using hnotr⟩
    have hγr1 : rows 1 (γ 0) α := by
      refine (hR.2 1 (by decide : 0 < 1) (by decide : 1 ≤ 2) (γ 0) α).mpr ⟨le_of_lt (hγα 0), ?_⟩
      intro blocks hbl n q hqsc v hv
      cases blocks with
      | nil => exact Iff.rfl
      | cons k bs =>
        have hbs : bs = [] := by
          cases bs with
          | nil => rfl
          | cons _ _ => simp at hbl
        subst hbs
        constructor
        · rintro ⟨w, hw, hholds⟩
          exact ⟨w, fun i => lt_trans (hw i) (hγα 0), hholds⟩
        · rintro ⟨w, hw, hholds⟩
          let s : Finset O := insert (γ 0) (Finset.univ.image (fun i : Fin k => Order.succ (w i)))
          have hsne : s.Nonempty := Finset.insert_nonempty _ _
          let z : O := s.sup' hsne id
          have hγ_le_z : γ 0 ≤ z := Finset.le_sup' id (Finset.mem_insert_self _ _)
          have hz_lt_α : z < α := by
            rw [Finset.sup'_lt_iff]
            intro a ha
            rcases Finset.mem_insert.mp ha with rfl | himg
            · exact hγα 0
            · rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
              exact hlimα.succ_lt (hw i)
          have hw_lt_z : ∀ i : Fin k, w i < z := fun i =>
            lt_of_lt_of_le (Order.lt_succ (w i))
              (Finset.le_sup' (f := id)
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun i : Fin k => Order.succ (w i)) (Finset.mem_univ i))))
          have hiffz := (hR.2 1 (by decide : 0 < 1) (by decide : 1 ≤ 2) (γ 0) z).mp (hγz z hγ_le_z hz_lt_α)
          exact (hiffz.2 [k] (by simp) n q hqsc v hv).mpr ⟨w, hw_lt_z, hholds⟩
    exact ⟨γ 0, huγ, hγα 0, hγr1⟩

/-! ### Section 7: Lemma 3.7 (Respect, partial orders, and the forest property) -/

/-- **Carlson (2016) Part I, Lemma 3.7(1) (`ρ = 1`)**: `≤₁` respects `≤`. -/
theorem lemma_3_7_1 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b c : O} (hab : a ≤ b) (hbc : b ≤ c) (hac : rows 1 a c) : rows 1 a b :=
  (laws hR).between hac hab hbc

/-- **Carlson (2016) Part I, Lemma 3.7(3) (`ρ = 1`)**: `≤₁` is a partial order on `Ord`. -/
theorem lemma_3_7_3 {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    IsPartialOrder O (rows 1) where
  refl := (laws hR).refl
  trans _ _ _ := (laws hR).trans
  antisymm _ _ h1 h2 := le_antisymm ((laws hR).le h1) ((laws hR).le h2)

/-- **Carlson (2016) Part I, Lemma 3.7(4) (`ρ = 1`)**: `rows 2` and `Rel2Up` are partial orders. -/
theorem lemma_3_7_4_rows2 {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    IsPartialOrder O (rows 2) where
  refl := rows_refl hR (by decide : 0 < 2) (by decide : 2 ≤ 2)
  trans _ _ _ h1 h2 := row2_trans hR h1 h2
  antisymm _ _ h1 h2 :=
    le_antisymm (rows_le hR (by decide : 2 ≤ 2) h1) (rows_le hR (by decide : 2 ≤ 2) h2)

theorem lemma_3_7_4_rel2Up {rows : Rows} : IsPartialOrder O (Rel2Up rows) where
  refl _ := ⟨le_rfl, fun _ _ _ _ _ h => h⟩
  trans _ _ _ h1 h2 :=
    ⟨h1.1.trans h2.1, fun X Y hX hY hXY hcof =>
      h2.2 X Y (fun x hx => (hX x hx).trans_le h1.1) (fun y hy => (hY y hy).trans_le h1.1)
        hXY (h1.2 X Y hX hY hXY hcof)⟩
  antisymm _ _ h1 h2 := le_antisymm h1.1 h2.1

/-- **Forest property** (consequence of Lemma 3.7): the `≤_k`-predecessors of any ordinal
are linearly ordered for `k = 1, 2`. -/
theorem row_forest_linear {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2) {a b c : O}
    (ha : rows k a c) (hb : rows k b c) :
    rows k a b ∨ rows k b a := by
  rcases le_total a b with hab | hba
  · exact Or.inl (rowK_preds_related hR hk (fun _ _ hjk => hjk.trans hk2) hab ha hb)
  · exact Or.inr (rowK_preds_related hR hk (fun _ _ hjk => hjk.trans hk2) hba hb ha)

/-! ### Section 8: Lemma 3.8 (Topological closedness) -/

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

theorem lemma_3_8_4 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2)
    {β : O} {S : Set O} (hne : S.Nonempty) (hS : ∀ α ∈ S, rows k α β) :
    rows k (sSup S) β :=
  rowK_closed_left hR hk (fun _ _ hjk => hjk.trans hk2) hne hS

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

/-! ### Section 10: `R1Calculator` `< ε₀` Verification (`by decide`) -/

section SubEps0Checks

private def noteZero : NONote := ⟨ONote.zero, by decide⟩
private def noteOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def noteTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def noteOmega : NONote := ⟨ONote.oadd noteOne.val 1 ONote.zero, by decide⟩
private def noteOmegaPlus1 : NONote := ⟨ONote.oadd noteOne.val 1 noteOne.val, by decide⟩
private def noteOmegaPlus2 : NONote := ⟨ONote.oadd noteOne.val 1 noteTwo.val, by decide⟩
private def noteOmegaSq : NONote := ⟨ONote.oadd noteTwo.val 1 ONote.zero, by decide⟩
private def noteOmegaSqPlus1 : NONote := ⟨ONote.oadd noteTwo.val 1 noteOne.val, by decide⟩
private def noteOmegaSqPlus2 : NONote := ⟨ONote.oadd noteTwo.val 1 noteTwo.val, by decide⟩

/-- Lemma 3.1 shadow: `0`, finite successors `1, 2`, and `ω + 1` have trivial `≤₁`-reach. -/
theorem r1_endpoint_zero : endpoint noteZero.val = noteZero.val := by decide
theorem r1_endpoint_one : endpoint noteOne.val = noteOne.val := by decide
theorem r1_endpoint_two : endpoint noteTwo.val = noteTwo.val := by decide
theorem r1_endpoint_omegaPlus1 : endpoint noteOmegaPlus1.val = noteOmegaPlus1.val := by decide

/-- Lemma 3.1 / 3.7(1) / 3.8(2) shadows: `ω` reaches `ω + 1` (not `ω + 2`), and
`ω²` reaches `ω² + 1` and `ω² + 2`. -/
theorem r1_endpoint_omega : endpoint noteOmega.val = noteOmegaPlus1.val := by decide
theorem r1_interval_omega_omegaPlus1 : intervalCheck noteOmega noteOmegaPlus1 = true := by decide
theorem r1_interval_omega_omegaPlus2 : intervalCheck noteOmega noteOmegaPlus2 = false := by decide
theorem r1_endpoint_omegaSq : endpoint noteOmegaSq.val = noteOmegaSqPlus2.val := by decide
theorem r1_interval_omegaSq_omegaSqPlus1 : intervalCheck noteOmegaSq noteOmegaSqPlus1 = true := by decide
theorem r1_interval_omegaSq_omegaSqPlus2 : intervalCheck noteOmegaSq noteOmegaSqPlus2 = true := by decide

end SubEps0Checks

/-! ### Axiom Audit -/

#print axioms lemma_3_1
#print axioms lemma_3_3
#print axioms lemma_3_4
#print axioms lemma_3_5_2
#print axioms lemma_3_5_3
#print axioms lemma_3_6_1
#print axioms lemma_3_7_1
#print axioms lemma_3_7_3
#print axioms lemma_3_7_4_rows2
#print axioms lemma_3_7_4_rel2Up
#print axioms row_forest_linear
#print axioms lemma_3_8_2
#print axioms lemma_3_8_3
#print axioms lemma_3_8_4
#print axioms lemma_3_9
#print axioms lemma_3_10
#print axioms r1_endpoint_zero
#print axioms r1_endpoint_one
#print axioms r1_endpoint_omega
#print axioms r1_interval_omega_omegaPlus1
#print axioms r1_interval_omega_omegaPlus2
#print axioms r1_endpoint_omegaSq
#print axioms r1_interval_omegaSq_omegaSqPlus2

end LogicUnity.CrossRepo.RnCarlson2016BasicLemmas
