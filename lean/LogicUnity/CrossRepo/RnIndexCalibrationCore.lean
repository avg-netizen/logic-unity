import LogicUnity.CrossRepo.RnUnmarkedCore313
import LogicUnity.CrossRepo.RnII3Canonical313
import LogicUnity.CrossRepo.RnCanonicalValueLimit
import LogicUnity.CrossRepo.RnAnFamilyLaws

/-!
# Index calibration of the complete order-two image: general laws

Lane: I-1 / II-3 / component 8. Draft note:
`tracks/A-reflection-algebra/notes/drafts/I1-RN-INDEX-CALIBRATION-draft.md`.

`ι = valueIndex` is the position of a value in the complete original unmarked
canonical image `S = canonicalRange 2` (Astra's `RnCanonicalValueLimit`). The image is
the set of Wilken hard walls below `coreBound` (`RnUnmarkedCore313`, Gemini, A-R1048).
This module proves, with no numerical input:

* `mem_iff`, `add_mem`, **`sub_mem`** (hard-wall shift in both directions: for `a ∈ S`,
  `a + d ∈ S ↔ d ∈ S`), `mul_mem`, `zero_mem`.
* `valueIndex_le_of` (the position is the least ordinal above all earlier positions),
  `valueIndex_le_val` (`ι v ≤ v`).
* **`valueIndex_add`**: `ι (a + b) = ι a + ι b` for `a, b ∈ S`.
* **`valueIndex_mul_nat`**: `ι (a·k) = ι a · k`.
* `valueIndex_nat`: `ι k = k` once `1 ∈ S`.
* **`valueIndex_block`** (block law): if `H ∈ S`, `H > 0`, every `H·k` lies below `X ∈ S`
  and no value lies in `[H·ω, X)`, then `ι X = ι H · ω`.
* `valueIndex_ge_of_strictMono`: a strictly monotone map from `Iio γ` into the values
  below `v` forces `γ ≤ ι v`.

The proof of additivity is a well-founded induction on the right summand using only
the order isomorphism and the two shift directions; it replaces the `ToType`/`Sum.Lex`
route of the (non-compiling) Gemini blueprint `2026-12-15-RnCanonicalOrderTypeLaws.lean`.
-/

namespace LogicUnity.CrossRepo.RnIndexCalibration

open OriginalProblems.Patterns Ordinal Proofs.N61
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall shift_row hardWall_add hardWall_zero)

/-- The complete original order-two image. -/
abbrev S : Set Ord := canonicalRange 2

/-! ### 1. Membership: hard walls below the core bound, closed under shifts -/

theorem mem_iff {x : Ord} :
    x ∈ S ↔ x < Alexander313.Carlson.coreBound ∧ HardWall RnWilken313.rows x := by
  show x ∈ canonicalRange 2 ↔ _
  rw [← RnII3Canonical313.image_eq_canonicalRange]
  exact RnUnmarkedCore313.mem_unmarkedMaxima_iff_wilkenHardWall

theorem hardWall_of_mem {x : Ord} (hx : x ∈ S) : HardWall RnWilken313.rows x :=
  (mem_iff.1 hx).2

theorem add_mem {a b : Ord} (ha : a ∈ S) (hb : b ∈ S) : a + b ∈ S := by
  change a ∈ canonicalRange 2 at ha
  change b ∈ canonicalRange 2 at hb
  show a + b ∈ canonicalRange 2
  rw [← RnII3Canonical313.image_eq_canonicalRange] at ha hb ⊢
  exact RnUnmarkedCore313.add_mem_unmarkedMaxima ha hb

/-- **Backward shift.** Translating down by a value keeps the hard-wall property. -/
theorem sub_mem {a d : Ord} (ha : a ∈ S) (had : a + d ∈ S) : d ∈ S := by
  have hR := RnWilken313.presents_rows
  obtain ⟨hlt, hW⟩ := mem_iff.1 had
  refine mem_iff.2 ⟨le_add_self.trans_lt hlt, ?_⟩
  intro u hu y hy h1
  have hle : u ≤ y := RnSerialCalibration.rows_le hR (show (1 : ℕ) ≤ 2 by decide) h1
  have h1' := (shift_row hR (hardWall_of_mem ha) (Or.inl rfl) hle).2 h1
  exact hW (a + u) ((add_le_add_iff_left a).2 hu) (a + y) ((add_lt_add_iff_left a).2 hy) h1'

theorem add_mem_iff {a d : Ord} (ha : a ∈ S) : a + d ∈ S ↔ d ∈ S :=
  ⟨sub_mem ha, add_mem ha⟩

theorem zero_mem {a : Ord} (ha : a ∈ S) : (0 : Ord) ∈ S :=
  mem_iff.2 ⟨zero_le.trans_lt (mem_iff.1 ha).1, hardWall_zero RnWilken313.presents_rows⟩

theorem mul_mem {a : Ord} (ha : a ∈ S) : ∀ k : ℕ, a * (k : Ord) ∈ S
  | 0 => by simpa using zero_mem ha
  | k + 1 => by
    rw [Nat.cast_succ, mul_add_one]
    exact add_mem (mul_mem ha k) ha

/-! ### 2. Positions -/

/-- The position of `v` is at most any ordinal above the positions of all earlier values. -/
theorem valueIndex_le_of {n : ℕ} (v : canonicalRange n) (β : Ord)
    (h : ∀ w : canonicalRange n, w.val < v.val → valueIndex w < β) : valueIndex v ≤ β := by
  by_contra hlt
  push Not at hlt
  obtain ⟨w, hw⟩ := valueIndex_surjective_below (hlt.trans (valueIndex_lt_answer v))
  have hwv : valueIndex w < valueIndex v := by rw [hw]; exact hlt
  have := h w ((valueIndex_lt_iff w v).1 hwv)
  rw [hw] at this
  exact lt_irrefl _ this

/-- Positions never exceed values. -/
theorem valueIndex_le_val {n : ℕ} (v : canonicalRange n) : valueIndex v ≤ v.val := by
  suffices key : ∀ α : Ord, ∀ v : canonicalRange n, v.val = α → valueIndex v ≤ α from
    key _ v rfl
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro v hv
    apply valueIndex_le_of
    intro w hw
    exact (ih w.val (hv ▸ hw) w rfl).trans_lt (hv ▸ hw)

theorem valueIndex_eq_zero_of_val {n : ℕ} (v : canonicalRange n) (h : v.val = 0) :
    valueIndex v = 0 :=
  le_antisymm ((valueIndex_le_val v).trans h.le) zero_le

/-- A strictly monotone map from `Iio γ` into the values below `v` forces `γ ≤ ι v`. -/
theorem valueIndex_ge_of_strictMono {n : ℕ} (v : canonicalRange n) (γ : Ord)
    (f : Ord → canonicalRange n) (hf : ∀ α β, α < β → β < γ → f α < f β)
    (hv : ∀ α < γ, f α < v) : γ ≤ valueIndex v := by
  have hge : ∀ α < γ, α ≤ valueIndex (f α) := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro hα
      apply le_of_forall_lt
      intro β hβ
      exact (ih β hβ (hβ.trans hα)).trans_lt ((valueIndex_lt_iff _ _).2 (hf β α hβ hα))
  apply le_of_forall_lt
  intro α hα
  exact (hge α hα).trans_lt ((valueIndex_lt_iff _ _).2 (hv α hα))

/-! ### 3. Additivity -/

/-- **Index additivity.** For values `a, b`, the value `a + b` sits at position
`ι a + ι b`. -/
theorem valueIndex_add (a b c : canonicalRange 2) (hc : c.val = a.val + b.val) :
    valueIndex c = valueIndex a + valueIndex b := by
  suffices key : ∀ β : Ord, ∀ b c : canonicalRange 2, b.val = β → c.val = a.val + b.val →
      valueIndex c = valueIndex a + valueIndex b from key _ b c rfl hc
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro b c hb hc
    apply le_antisymm
    · apply valueIndex_le_of
      intro w hw
      by_cases hwa : w.val < a.val
      · exact ((valueIndex_lt_iff w a).2 hwa).trans_le le_self_add
      · have haw : a.val ≤ w.val := not_lt.1 hwa
        have hsum : a.val + (w.val - a.val) = w.val := Ordinal.add_sub_cancel_of_le haw
        have hd : w.val - a.val ∈ S := sub_mem a.property (by rw [hsum]; exact w.property)
        let d : canonicalRange 2 := ⟨w.val - a.val, hd⟩
        have hdb : d.val < b.val := by
          apply (add_lt_add_iff_left a.val).1
          change a.val + (w.val - a.val) < a.val + b.val
          rw [hsum, ← hc]; exact hw
        have hiw := ih d.val (hb ▸ hdb) d w rfl hsum.symm
        rw [hiw]
        exact (add_lt_add_iff_left _).2 ((valueIndex_lt_iff d b).2 hdb)
    · apply le_of_forall_lt
      intro γ hγ
      have hac : a.val ≤ c.val := hc ▸ le_self_add
      by_cases hγa : γ < valueIndex a
      · obtain ⟨w, hw⟩ := valueIndex_surjective_below (hγa.trans (valueIndex_lt_answer a))
        have hwa : w.val < a.val := (valueIndex_lt_iff w a).1 (hw ▸ hγa)
        rw [← hw]
        exact (valueIndex_lt_iff w c).2 (hwa.trans_le hac)
      · have hle : valueIndex a ≤ γ := not_lt.1 hγa
        have hsum : valueIndex a + (γ - valueIndex a) = γ := Ordinal.add_sub_cancel_of_le hle
        have hδ : γ - valueIndex a < valueIndex b := by
          apply (add_lt_add_iff_left (valueIndex a)).1
          rw [hsum]; exact hγ
        obtain ⟨w, hw⟩ := valueIndex_surjective_below (hδ.trans (valueIndex_lt_answer b))
        have hwb : w.val < b.val := (valueIndex_lt_iff w b).1 (hw ▸ hδ)
        let e : canonicalRange 2 := ⟨a.val + w.val, add_mem a.property w.property⟩
        have hie := ih w.val (hb ▸ hwb) w e rfl rfl
        have hec : e.val < c.val := by
          change a.val + w.val < c.val
          rw [hc]; exact (add_lt_add_iff_left _).2 hwb
        calc γ = valueIndex a + (γ - valueIndex a) := hsum.symm
          _ = valueIndex e := by rw [hie, hw]
          _ < valueIndex c := (valueIndex_lt_iff e c).2 hec

/-- **Index of natural multiples.** -/
theorem valueIndex_mul_nat (a : canonicalRange 2) :
    ∀ (k : ℕ) (c : canonicalRange 2), c.val = a.val * (k : Ord) →
      valueIndex c = valueIndex a * (k : Ord)
  | 0, c, hc => by
    rw [Nat.cast_zero, mul_zero] at hc ⊢
    exact valueIndex_eq_zero_of_val c hc
  | k + 1, c, hc => by
    let d : canonicalRange 2 := ⟨a.val * (k : Ord), mul_mem a.property k⟩
    have hc' : c.val = d.val + a.val := by
      rw [hc, Nat.cast_succ, mul_add_one]
    rw [valueIndex_add d a c hc', valueIndex_mul_nat a k d rfl, Nat.cast_succ, mul_add_one]

/-- Once `1` is a value, every natural number is a value at its own position. -/
theorem nat_mem (h1 : (1 : Ord) ∈ S) (k : ℕ) : (k : Ord) ∈ S := by
  simpa using mul_mem h1 k

theorem valueIndex_nat (h1 : (1 : Ord) ∈ S) (k : ℕ) (c : canonicalRange 2)
    (hc : c.val = (k : Ord)) : valueIndex c = k := by
  let one : canonicalRange 2 := ⟨1, h1⟩
  let zero : canonicalRange 2 := ⟨0, zero_mem h1⟩
  have h0 : valueIndex zero = 0 := valueIndex_eq_zero_of_val zero rfl
  have hone : valueIndex one = 1 := by
    apply le_antisymm (valueIndex_le_val one)
    have := (valueIndex_lt_iff zero one).2 (show (0 : Ord) < 1 from zero_lt_one)
    rw [h0] at this
    exact Order.one_le_iff_pos.2 this
  rw [valueIndex_mul_nat one k c (by rw [hc]; change (k : Ord) = 1 * (k : Ord); rw [one_mul]),
    hone, one_mul]

/-! ### 4. The block law -/

/-- **Block law for positions.** If `H > 0` is a value, every multiple `H·k` lies below
the value `X`, and no value lies in `[H·ω, X)`, then `ι X = ι H · ω`. -/
theorem valueIndex_block (H X : canonicalRange 2) (hH : 0 < H.val)
    (hbelow : ∀ k : ℕ, H.val * (k : Ord) < X.val)
    (hgap : ∀ w : canonicalRange 2, w.val < X.val → w.val < H.val * ω) :
    valueIndex X = valueIndex H * ω := by
  let M : ℕ → canonicalRange 2 := fun k => ⟨H.val * (k : Ord), mul_mem H.property k⟩
  have hM : ∀ k, valueIndex (M k) = valueIndex H * (k : Ord) := fun k =>
    valueIndex_mul_nat H k (M k) rfl
  have hHpos : 0 < valueIndex H := by
    let zero : canonicalRange 2 := ⟨0, zero_mem H.property⟩
    exact (valueIndex_lt_iff zero H).2 hH |>.trans_le' zero_le
  apply le_antisymm
  · apply valueIndex_le_of
    intro w hw
    obtain ⟨k, hk⟩ := RnAnFamily.exists_mul_above (hgap w hw)
    have h1 : valueIndex w < valueIndex (M k) := (valueIndex_lt_iff w (M k)).2 hk
    rw [hM] at h1
    exact h1.trans (RnAnFamily.mul_nat_lt_mul_omega hHpos k)
  · apply le_of_forall_lt
    intro γ hγ
    obtain ⟨k, hk⟩ := RnAnFamily.exists_mul_above hγ
    rw [← hM] at hk
    exact hk.trans ((valueIndex_lt_iff (M k) X).2 (hbelow k))

end LogicUnity.CrossRepo.RnIndexCalibration

#print axioms LogicUnity.CrossRepo.RnIndexCalibration.sub_mem
#print axioms LogicUnity.CrossRepo.RnIndexCalibration.valueIndex_le_val
#print axioms LogicUnity.CrossRepo.RnIndexCalibration.valueIndex_ge_of_strictMono
#print axioms LogicUnity.CrossRepo.RnIndexCalibration.valueIndex_add
#print axioms LogicUnity.CrossRepo.RnIndexCalibration.valueIndex_mul_nat
#print axioms LogicUnity.CrossRepo.RnIndexCalibration.valueIndex_nat
#print axioms LogicUnity.CrossRepo.RnIndexCalibration.valueIndex_block
