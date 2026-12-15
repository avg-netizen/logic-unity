import LogicUnity.CrossRepo.DeepTermCompare7

/-! # Where `InV` stops: two stems in one forest

`InV` reads one block of chain markers (one stem `lit γ`). Its calls leave it when a forest
holds two blocks with different stems: a leaf limit repeats a chain marker
(`Lim.markLeaf`), then a limit inside the kids of the last marker (`Lim.deep`) lowers that
marker's stem.

* **General law (`blocks_two`, PROVED):** for limit stems `γ₁, γ₂` and counts `α₁, α₂ ≠ 0`,
  `it (lit γ₂) α₂ (it (lit γ₁) α₁ (action 0))` steps in the range of
  `Sec γ₂ (Sec γ₁ F α₁) α₂`, the two-entry Klammersymbol `φ(α₁@γ₁, α₂@γ₂, ·)`. The one-block
  step over any stepping base is `lit_over_next`.
* **Witness (`two_is_call`, `two_not_inV`, `two_val`, PROVED):**
  `t₀ = unit nil (mark nil (node (copy nil K) nil))` (`K` of value `ω`) is in `InV`; its leaf
  limit `t₁` (two markers of stem `lit ω^ω`) is in `InV`; `t₁` calls
  `t₂ = unit nil (mark (mark nil (copy nil K)) (copy nil K₂))` (`K₂` of value `2`), which is
  not in `InV`, and whose value is the first point of `FixAll (ω^2) (Sec (ω^ω) F 1)`, i.e.
  `φ(1@ω^ω, 1@ω^2, 0)`.

So the next blocking lemma is the executable next value of a Klammersymbol with several
entries (transfinite `nextK`), together with the forest state that carries the blocks. -/
namespace LogicUnity.CrossRepo.DeepTermCompare7

open Ordinal Order
open LogicUnity.TrackA (Delta lt_Hier)
open LogicUnity.Lanes.AstraA (action calibrates Calibrates)
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (iter_one iter_add)
open LogicUnity.Lanes.AstraA5 (NextRange calibrate_next)
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare (root TermCall lim_call)
open LogicUnity.CrossRepo.DeepTermCompare6 (InU)
open LogicUnity.CrossRepo.DeepCalibration (lit lit_zero lit_raises lit_delta deepStem_lit
  deepStem_congr iter_congr)
open LogicUnity.CrossRepo.TransfiniteVeblenCodeSem (Sec FixAll sec_normal sec_pos)
open LogicUnity.CrossRepo.TransfiniteVeblenCode (F F_normal F_pos power)

/-! ## 1. One block over a stepping base, and two blocks -/

/-- A block of `α ≠ 0` markers of a limit stem `γ` over an operator stepping in the range of
an epsilon base `Φ` steps in the range of `Sec γ Φ α`. -/
theorem lit_over_next {Φ g : O → O} (hn : IsNormal Φ) (hp : 0 < Φ 0)
    (he : ∀ z, Φ z = z → ω ^ z = z) (hg : NextRange Φ g) {γ : O} (lγ : IsSuccLimit γ)
    {α : O} (hα : α ≠ 0) : NextRange (Sec γ Φ α) (it (lit γ) α g) := by
  have c := calibrate_next hn hp he hg
  have eg : Exp g := fun s => (hg s).1.1
  have g1 : (1 : O) ≤ γ := (Ordinal.one_lt_of_isSuccLimit lγ).le
  have one : (1 : O) ≤ α := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hα)
  have e : it (lit γ) α g = it (lit γ) α (Delta g) := by
    rw [← Ordinal.add_sub_cancel_of_le one, ← iter_add (lit_raises γ) eg,
      ← iter_add (lit_raises γ) c.expansive, iter_one, iter_one, lit_delta γ g1 g eg]
  rw [e]
  exact it_lit_lim_all lγ c hα

/-- **Two blocks of limit stems read the two-entry Klammersymbol.** -/
theorem blocks_two {γ₁ γ₂ α₁ α₂ : O} (l₁ : IsSuccLimit γ₁) (l₂ : IsSuccLimit γ₂) (h₁ : α₁ ≠ 0)
    (h₂ : α₂ ≠ 0) :
    NextRange (Sec γ₂ (Sec γ₁ F α₁) α₂) (it (lit γ₂) α₂ (it (lit γ₁) α₁ (action 0))) := by
  have B := it_lit_lim_all l₁ (calibrates 0) h₁
  have sn := sec_normal γ₁ F_normal F_pos α₁
  have sp := sec_pos γ₁ F_normal F_pos α₁
  have he : ∀ z, Sec γ₁ F α₁ z = z → ω ^ z = z := fun z hz =>
    TransfiniteVeblenCodeSem.base_fix_of_sec γ₁ F_normal F_pos (pos_iff_ne_zero.2 h₁) ⟨z, hz⟩
  exact lit_over_next sn sp he B l₂ h₂

/-! ## 2. The witness -/

/-- Kids of value `ω`. -/
def K : Term .kids := .node .nil (.node .nil .nil)

/-- Kids of value `2`. -/
def K₂ : Term .kids := .node (.node .nil .nil) .nil

def B₁ : Body := .copy .nil K

def t₀ : Items := .unit .nil (.mark .nil (.node B₁ .nil))

def t₁ : Items := .unit .nil (.mark (.mark .nil B₁) B₁)

def t₂ : Items := .unit .nil (.mark (.mark .nil B₁) (.copy .nil K₂))

theorem K_val : K.eval.val = ω := by
  change (0 : O) + ω ^ ((0 : O) + ω ^ (0 : O)) = ω
  simp

theorem K₂_val : K₂.eval.val = 2 := by
  change ((0 : O) + ω ^ (0 : O)) + ω ^ (0 : O) = 2
  simp [one_add_one_eq_two]

theorem B₁_ch : ∃ g0, (nfV B₁).ch = some (g0, 0, .zero) ∧ g0 ≠ .zero := by
  obtain ⟨g1, h1 | h1⟩ := copy_ch (b := .nil) (k := K) rfl rfl
  · exact ⟨g1, h1⟩
  · exfalso
    have C := (nfV_spec B₁).2.1 _ _ _ h1
    -- the stem of `B₁` is `lit ω^ω`, a limit, not `lit 1`
    have e1 : ∀ g, Exp g → B₁.eval.stem g = lit (ω ^ ω) g := by
      intro g hg
      change LogicUnity.CrossRepo.DeepStem.deepStem K.eval.val Delta 0 g = _
      rw [← lit_zero, deepStem_lit _ _ hg, K_val, zero_add]
    have e2 := C.2.2.2.2 (action 0) (calibrates 0).expansive
    rw [e1 _ (calibrates 0).expansive, LogicUnity.CrossRepo.TransfiniteVeblenCode.eval_zero,
      zero_add, Nat.cast_one] at e2
    have := congrFun e2 0
    have lt := LogicUnity.CrossRepo.DeepCalibration.lit_mono (calibrates 0).expansive 0
      (ω ^ ω) (show (2 : O) ≤ ω ^ ω from ?_)
    · have s := LogicUnity.CrossRepo.DeepCalibration.lit_lt_succ 1 (calibrates 0).expansive 0
      rw [one_add_one_eq_two] at s
      exact (lt_irrefl _) ((this ▸ s).trans_le lt)
    · exact (Ordinal.lt_omega0.2 ⟨2, rfl⟩).le.trans
        (le_of_lt (by simpa using (opow_lt_opow_iff_right one_lt_omega0).2 one_lt_omega0))

theorem t₀_inV : InV t₀ = true := by
  obtain ⟨g0, h, ne⟩ := B₁_ch
  exact countNode_inV (i := .nil) (s := .nil) rfl h rfl (Or.inl ne)

theorem t₁_inV : InV t₁ = true := by
  obtain ⟨g0, h, ne⟩ := B₁_ch
  have := markLeaf_inV (i := .nil) (b := B₁) rfl h (Or.inl ⟨rfl, ne⟩) 1
  show InV (Term.unit .nil (.mark (.mark .nil B₁) B₁)) = true
  simpa [Term.rep] using this

/-- `root t₀` calls `root t₁` (the leaf limit of the marker). -/
theorem t₁_is_call : TermCall (root t₀) (root t₁) :=
  lim_call (f := fun m => root (.unit .nil (Term.rep (fun j => .mark j B₁) (2^m) .nil)))
    (.node (.node (.unit (.markLeaf .nil B₁)))) 0

/-- `root t₁` calls `root t₂` (a limit inside the kids of the last marker). -/
theorem two_is_call : TermCall (root t₁) (root t₂) :=
  lim_call (f := fun m => root (.unit .nil (.mark (.mark .nil B₁)
      (.copy .nil (Term.rep (fun j => .node j .nil) (2^m) .nil)))))
    (.node (.node (.unit (.mark (.deep (.nodeLeaf .nil .nil)))))) 0

/-- The stem of the outer marker of `t₂`. -/
theorem K₂_stem : ∀ g, Exp g → (Term.copy .nil K₂ : Body).eval.stem g = lit (ω ^ (2 : O)) g := by
  intro g hg
  change LogicUnity.CrossRepo.DeepStem.deepStem K₂.eval.val Delta 0 g = _
  rw [← lit_zero, deepStem_lit _ _ hg, K₂_val, zero_add]

theorem B₁_stem : ∀ g, Exp g → B₁.eval.stem g = lit (ω ^ ω) g := by
  intro g hg
  change LogicUnity.CrossRepo.DeepStem.deepStem K.eval.val Delta 0 g = _
  rw [← lit_zero, deepStem_lit _ _ hg, K_val, zero_add]

/-- **The value of `t₂`:** the first point of `FixAll (ω^2) (Sec (ω^ω) F 1)`, i.e. the first
value of the two-entry Klammersymbol `φ(1@ω^ω, 1@ω^2, ·)`. -/
theorem two_val :
    IsLeast {z : O | 0 < z ∧ z ∈ Set.range (Sec (ω ^ (2 : O)) (Sec (ω ^ ω) F 1) 1)} t₂.eval.val := by
  have l1 : IsSuccLimit (ω ^ ω : O) := isSuccLimit_opow_left isSuccLimit_omega0 omega0_ne_zero
  have l2 : IsSuccLimit (ω ^ (2 : O)) := isSuccLimit_opow_left isSuccLimit_omega0 two_ne_zero
  have B := blocks_two l1 l2 one_ne_zero one_ne_zero 0
  have ex := (calibrates 0).expansive
  have v : t₂.eval.val = it (lit (ω ^ (2 : O))) 1 (it (lit (ω ^ ω)) 1 (action 0)) 0 := by
    change it (Term.copy .nil K₂ : Body).eval.stem (ω ^ (0 : O))
      (it B₁.eval.stem (ω ^ (0 : O)) (action 0)) 0 = _
    rw [opow_zero, iter_congr (lit_raises _) B₁_stem ex,
      iter_congr (lit_raises _) K₂_stem (it_exp (lit_raises _) ex 1)]
  rw [v]
  exact B

theorem lit_sep : lit (ω ^ (2 : O)) (action 0) 0 < lit (ω ^ ω) (action 0) 0 := by
  have ex := (calibrates 0).expansive
  have s := LogicUnity.CrossRepo.DeepCalibration.lit_lt_succ (ω ^ (2 : O)) ex 0
  refine s.trans_le (LogicUnity.CrossRepo.DeepCalibration.lit_mono ex 0 _ ?_)
  refine Order.add_one_le_of_lt ((opow_lt_opow_iff_right one_lt_omega0).2 ?_)
  exact Ordinal.lt_omega0.2 ⟨2, rfl⟩

/-- The two markers of `t₂` have different stems, so `InV` has no state for the forest. -/
theorem t₂_mc : (nfV (Term.mark (Term.mark .nil B₁) (Term.copy .nil K₂) : Forest)).mc = none := by
  obtain ⟨g0, h1, -⟩ := B₁_ch
  have ex := (calibrates 0).expansive
  have hm : (nfV (Term.mark .nil B₁ : Forest)).mc = some (g0, 0, power .zero, 1, .zero) := by
    simp [nfV, markMc, isNil, h1]
  have C1 := (nfV_spec B₁).2.1 _ _ _ h1
  have s1 := C1.2.2.2.2 (action 0) ex
  rw [B₁_stem _ ex, Nat.cast_zero, add_zero] at s1
  show markMc false (nfV (Term.mark .nil B₁ : Forest)).mc (nfV (Term.copy .nil K₂ : Body)).ch = none
  rw [hm]
  obtain ⟨g2, h2 | h2⟩ := copy_ch (b := .nil) (k := K₂) rfl rfl
  · rw [h2.1]
    simp only [markMc, Bool.false_eq_true, ↓reduceIte]
    rw [if_neg]
    rintro ⟨rfl, -⟩
    have C2 := (nfV_spec (Term.copy .nil K₂ : Body)).2.1 _ _ _ h2.1
    have s2 := C2.2.2.2.2 (action 0) ex
    rw [K₂_stem _ ex, Nat.cast_zero, add_zero, ← s1] at s2
    have := congrFun s2 0
    exact (lt_irrefl _) (this ▸ lit_sep)
  · rw [h2]
    simp [markMc]

theorem node_val_none {i : Term z} {k : Term z.under} (h : (nfV k).val = none) :
    (nfV (Term.node i k)).val = none := by
  simp only [nfV]
  split
  next a b _ eb => rw [h] at eb; exact absurd eb (by simp)
  next => rfl

theorem unit_val_none {i : Items} {l : Forest} (hu : InU (Term.unit i l) = false)
    (hm : (nfV l).mc = none) : (nfV (Term.unit i l)).val = none := by
  simp [nfV, hu, hm]

/-- **`t₂` is outside `InV`.** -/
theorem two_not_inV : InV (root t₂) = false := by
  have hu : InU t₂ = false := by decide
  have hv : (nfV t₂).val = none := unit_val_none hu t₂_mc
  simp only [InV, root]
  rw [node_val_none (node_val_none hv)]
  rfl

end LogicUnity.CrossRepo.DeepTermCompare7

#print axioms LogicUnity.CrossRepo.DeepTermCompare7.lit_over_next
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.blocks_two
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.t₀_inV
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.t₁_inV
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.t₁_is_call
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.two_is_call
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.two_val
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.two_not_inV
