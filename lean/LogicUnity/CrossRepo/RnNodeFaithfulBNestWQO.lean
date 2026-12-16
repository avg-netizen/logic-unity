import LogicUnity.CrossRepo.RnNodeFaithfulBNest
import R1Calculator

/-!
# Covering-WQO and pattern validity for `E'`, and refutation of unnormalized `EmbL → CodeCovers`

Closes the open WQO and `EmbL`-covering questions of A-R1105 (`RnNodeFaithfulBNest`) and
A-R1096 (`RnNodeFaithful`) in I-1 Component 5 (II-4).

## Main results

1. **General well-formedness and valid order-two codes for `lay'` / `E'`.**
   * `lay'_wf`: every nested-init layout `lay' x` satisfies `WF'` (bounded laminar spans,
     valid targets `tg' ≤ sp'` with `(0, 0)` at the target, and the non-crossing init
     invariant `i < y < i + tg' i → y + sp' y < i + tg' i`).
   * `layCode'_pattern` and `E'_pattern`: `pattern 2 (layCode' (lay' x))` and
     `pattern 2 (E' x)` for every `x ≠ .nil`.
2. **Covering functoriality and WQO for `E'`.**
   * `embL_lcov'` and `embL_layCode'_covers`: `EmbL x y → CodeCovers (layCode' (lay' x)) (layCode' (lay' y))`
     on all of `UnitForest.U`.
   * `embL_E'_covers`: `EmbL (N x) (N y) → CodeCovers (E' x) (E' y)` on all of `U`.
   * `E'_value_mono_of_embL`: in every pure-`R₂` presentation, `EmbL (N x) (N y)` (with
     `x ≠ .nil`) implies `canonicalValue 2 (E' x) ≤ canonicalValue 2 (E' y)`.
   * `E'_wqo` and `E'_wqo_value`: every sequence `x : ℕ → U` has `m < n` with
     `EmbL (N (x m)) (N (x n))`, `CodeCovers (E' (x m)) (E' (x n))`, `U.t (x m) ≤ U.t (x n)`,
     and (for nonempty terms) `canonicalValue 2 (E' (x m)) ≤ canonicalValue 2 (E' (x n))`.
3. **Refutation of unnormalized `EmbL x y → CodeCovers (E x) (E y)` (and for `E'`).**
   * `not_embL_E_covers` and `not_embL_E'_covers`: for `wrap3Leaf = wrap 3 leaf` (rank
     `ω^(ω^ω) < ε₀`) and `wrap3pEp = wrap 3 pEp` (rank `ε₀`), `EmbL wrap3Leaf wrap3pEp`
     holds via `diveLimit`, yet `size (E wrap3Leaf) = size (E' wrap3Leaf) = 4 > 3 = size (E wrap3pEp) = size (E' wrap3pEp)`,
     making any covering impossible.
-/

namespace LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO

open Ordinal
open OriginalProblems.Patterns
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnKruskalCover
open LogicUnity.CrossRepo.RnNodeEncoder
open LogicUnity.CrossRepo.RnNodeEncoderWQO
open LogicUnity.CrossRepo.RnNodeFaithful
open LogicUnity.CrossRepo.RnNodeFaithfulBNest
open LogicUnity.CrossRepo.RnUnitWrapping
open Proofs.N61

/-! ### 1. `getD` bookkeeping for `Lay'` -/

section getD'
variable {A B : Lay'} {x : ℕ × ℕ} {i : ℕ}

theorem sp'_append_left (h : i < A.length) : sp' (A ++ B) i = sp' A i := by
  simp [sp', List.getElem?_append_left h]

theorem tg'_append_left (h : i < A.length) : tg' (A ++ B) i = tg' A i := by
  simp [tg', List.getElem?_append_left h]

theorem sp'_append_right (h : A.length ≤ i) : sp' (A ++ B) i = sp' B (i - A.length) := by
  simp [sp', List.getElem?_append_right h]

theorem tg'_append_right (h : A.length ≤ i) : tg' (A ++ B) i = tg' B (i - A.length) := by
  simp [tg', List.getElem?_append_right h]

@[simp] theorem sp'_cons_zero : sp' (x :: A) 0 = x.1 := rfl
@[simp] theorem tg'_cons_zero : tg' (x :: A) 0 = x.2 := rfl
@[simp] theorem sp'_cons_succ : sp' (x :: A) (i + 1) = sp' A i := rfl
@[simp] theorem tg'_cons_succ : tg' (x :: A) (i + 1) = tg' A i := rfl

end getD'

/-! ### 2. Well-formed nested-init layouts (`WF'`) and `pattern 2` validity -/

/-- Well-formed nested-init layout: bounded laminar row-one spans, valid row-two pair
offsets ending at `(0, 0)`, and no interior point strictly between a pair's source and
target can reach the target in row one. -/
structure WF' (L : Lay') : Prop where
  bound : ∀ i < L.length, i + sp' L i < L.length
  lam : ∀ i j, i ≤ j → j ≤ i + sp' L i → j < L.length → j + sp' L j ≤ i + sp' L i
  pr : ∀ i < L.length, 0 < tg' L i →
    tg' L i ≤ sp' L i ∧ i + tg' L i < L.length ∧
    sp' L (i + tg' L i) = 0 ∧ tg' L (i + tg' L i) = 0 ∧
    ∀ y, i < y → y < i + tg' L i → y + sp' L y < i + tg' L i

theorem WF'.nil : WF' [] := ⟨by simp, by simp, by simp⟩

theorem WF'.append {A B : Lay'} (hA : WF' A) (hB : WF' B) : WF' (A ++ B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [List.length_append] at hi ⊢
    rcases Nat.lt_or_ge i A.length with h | h
    · rw [sp'_append_left h]; have := hA.bound i h; omega
    · rw [sp'_append_right h]; have := hB.bound (i - A.length) (by omega); omega
  · intro i j hij hj hjl
    rw [List.length_append] at hjl
    rcases Nat.lt_or_ge i A.length with h | h
    · rw [sp'_append_left h] at hj ⊢
      have := hA.bound i h
      have hjA : j < A.length := by omega
      rw [sp'_append_left hjA]
      exact hA.lam i j hij hj hjA
    · rw [sp'_append_right h] at hj ⊢
      rw [sp'_append_right (by omega : A.length ≤ j)]
      have := hB.lam (i - A.length) (j - A.length) (by omega) (by omega) (by omega)
      omega
  · intro i hi hs
    rw [List.length_append] at hi ⊢
    rcases Nat.lt_or_ge i A.length with h | h
    · rw [tg'_append_left h] at hs ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := hA.pr i h hs
      rw [sp'_append_left h, sp'_append_left h2, tg'_append_left h2]
      refine ⟨h1, by omega, h3, h4, fun y hy1 hy2 => ?_⟩
      rw [sp'_append_left (by omega : y < A.length)]
      exact h5 y hy1 hy2
    · rw [tg'_append_right h] at hs ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := hB.pr (i - A.length) (by omega) hs
      have hge : A.length ≤ i + tg' B (i - A.length) := by omega
      have hsub : i + tg' B (i - A.length) - A.length = i - A.length + tg' B (i - A.length) := by
        omega
      rw [sp'_append_right h, sp'_append_right hge, tg'_append_right hge, hsub]
      refine ⟨h1, by omega, h3, h4, fun y hy1 hy2 => ?_⟩
      rw [sp'_append_right (by omega : A.length ≤ y)]
      have := h5 (y - A.length) (by omega) (by omega)
      omega

theorem WF'.node {A : Lay'} (hA : WF' A) : WF' ((A.length, 0) :: A) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | i) hi
    · simp
    · simp only [List.length_cons, sp'_cons_succ] at hi ⊢
      have := hA.bound i (by omega); omega
  · rintro (_ | i) (_ | j) hij hj hjl
    · simp
    · simp only [List.length_cons, sp'_cons_succ, sp'_cons_zero] at hj hjl ⊢
      have := hA.bound j (by omega); omega
    · omega
    · simp only [List.length_cons, sp'_cons_succ] at hj hjl ⊢
      have := hA.lam i j (by omega) (by omega) (by omega); omega
  · rintro (_ | i) hi hs
    · simp at hs
    · simp only [List.length_cons, tg'_cons_succ, sp'_cons_succ] at hi hs ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := hA.pr i (by omega) hs
      refine ⟨h1, by omega, ?_, ?_, ?_⟩
      · rw [show i + 1 + tg' A i = (i + tg' A i) + 1 by omega]; exact h3
      · rw [show i + 1 + tg' A i = (i + tg' A i) + 1 by omega]; exact h4
      · rintro (_ | y) hy1 hy2
        · omega
        · simp only [sp'_cons_succ]
          have := h5 y (by omega) (by omega); omega

theorem WF'.zero_cons {A : Lay'} (hA : WF' A) : WF' ((0, 0) :: A) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | i) hi
    · simp
    · simp only [List.length_cons, sp'_cons_succ] at hi ⊢
      have := hA.bound i (by omega); omega
  · rintro (_ | i) (_ | j) hij hj hjl
    · simp
    · simp only [sp'_cons_zero] at hj; omega
    · omega
    · simp only [List.length_cons, sp'_cons_succ] at hj hjl ⊢
      have := hA.lam i j (by omega) (by omega) (by omega); omega
  · rintro (_ | i) hi hs
    · simp at hs
    · simp only [List.length_cons, tg'_cons_succ, sp'_cons_succ] at hi hs ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := hA.pr i (by omega) hs
      refine ⟨h1, by omega, ?_, ?_, ?_⟩
      · rw [show i + 1 + tg' A i = (i + tg' A i) + 1 by omega]; exact h3
      · rw [show i + 1 + tg' A i = (i + tg' A i) + 1 by omega]; exact h4
      · rintro (_ | y) hy1 hy2
        · omega
        · simp only [sp'_cons_succ]
          have := h5 y (by omega) (by omega); omega

theorem WF'.unit {I L : Lay'} (hI : WF' I) (hL : WF' L) :
    WF' ((I.length + 1 + L.length, I.length + 1) :: (I ++ (0, 0) :: L)) := by
  have hB : WF' (I ++ (0, 0) :: L) := hI.append hL.zero_cons
  have hlen : (I ++ (0, 0) :: L).length = I.length + 1 + L.length := by simp; omega
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | i) hi
    · simp [hlen]
    · simp only [List.length_cons, sp'_cons_succ] at hi ⊢
      have := hB.bound i (by omega); omega
  · rintro (_ | i) (_ | j) hij hj hjl
    · simp
    · simp only [List.length_cons, sp'_cons_succ, sp'_cons_zero] at hj hjl ⊢
      have := hB.bound j (by omega); omega
    · omega
    · simp only [List.length_cons, sp'_cons_succ] at hj hjl ⊢
      have := hB.lam i j (by omega) (by omega) (by omega); omega
  · rintro (_ | i) hi hs
    · simp only [tg'_cons_zero, sp'_cons_zero, zero_add, List.length_cons, hlen]
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · change sp' (I ++ (0, 0) :: L) I.length = 0
        rw [sp'_append_right le_rfl, Nat.sub_self]; rfl
      · change tg' (I ++ (0, 0) :: L) I.length = 0
        rw [tg'_append_right le_rfl, Nat.sub_self]; rfl
      · rintro (_ | y) hy1 hy2
        · omega
        · simp only [sp'_cons_succ]
          rw [sp'_append_left (by omega : y < I.length)]
          have := hI.bound y (by omega); omega
    · simp only [List.length_cons, tg'_cons_succ, sp'_cons_succ] at hi hs ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := hB.pr i (by omega) hs
      refine ⟨h1, by omega, ?_, ?_, ?_⟩
      · rw [show i + 1 + tg' (I ++ (0, 0) :: L) i = (i + tg' (I ++ (0, 0) :: L) i) + 1 by omega]
        exact h3
      · rw [show i + 1 + tg' (I ++ (0, 0) :: L) i = (i + tg' (I ++ (0, 0) :: L) i) + 1 by omega]
        exact h4
      · rintro (_ | y) hy1 hy2
        · omega
        · simp only [sp'_cons_succ]
          have := h5 y (by omega) (by omega); omega

theorem lay'_wf : ∀ x : U, WF' (lay' x)
  | .nil => WF'.nil
  | .child i c => (lay'_wf i).append (lay'_wf c).node
  | .unit i l => (lay'_wf i).unit (lay'_wf l)

theorem lay'_length_pos : ∀ {x : U}, x ≠ .nil → 0 < (lay' x).length
  | .nil, h => (h rfl).elim
  | .child _ _, _ => by simp [lay']
  | .unit _ _, _ => by simp [lay']

/-- Every nonempty well-formed nested-init layout gives a valid original order-two code. -/
theorem layCode'_pattern {L : Lay'} (hL : WF' L) (hne : 0 < L.length) :
    pattern 2 (layCode' L) := by
  refine ⟨by rw [layCode'_size]; exact hne, ?_⟩
  intro r hr x hx y hy z hz
  rw [layCode'_size] at hx hy hz
  have h0 (a b : ℕ) : rel (layCode' L) 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, layCode'_one hx hx, layCode'_one hx hy, layCode'_one hy hz,
      layCode'_one hx hz, h0]
    refine ⟨⟨le_rfl, by omega⟩, fun h => h.1, fun h1 h2 => ?_, fun hxy _ h => ⟨hxy, by
      unfold R1' at h; omega⟩⟩
    have := hL.lam x y h1.1 h1.2 hy
    exact ⟨h1.1.trans h2.1, h2.2.trans this⟩
  · simp only [show 1 + 1 = 2 from rfl, layCode'_two hx hx, layCode'_two hx hy,
      layCode'_two hy hz, layCode'_two hx hz, layCode'_one hx hy, layCode'_one hy hz]
    refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
    · rintro (rfl | ⟨hpos, rfl⟩)
      · exact ⟨le_rfl, by omega⟩
      · have := (hL.pr x hx hpos).1; exact ⟨by omega, by omega⟩
    · rintro (rfl | ⟨hpos, rfl⟩) (rfl | ⟨hpos', rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hpos', rfl⟩
      · exact Or.inr ⟨hpos, rfl⟩
      · have h0 := (hL.pr x hx hpos).2.2.2.1; omega
    · rintro ⟨hxy, -⟩ ⟨hyz, hyz_sp⟩ (rfl | ⟨hpos, rfl⟩)
      · exact Or.inl (by omega)
      · rcases eq_or_lt_of_le hxy with rfl | hlt1
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le hyz with rfl | hlt2
          · exact Or.inr ⟨hpos, rfl⟩
          · have hnc := (hL.pr x hx hpos).2.2.2.2 y hlt1 hlt2
            omega

/-- **`E' x` is a valid original order-two code** for every nonempty unit forest `x`. -/
theorem E'_pattern {x : U} (hx : x ≠ .nil) : pattern 2 (E' x) :=
  layCode'_pattern (lay'_wf (N x)) (lay'_length_pos (N_ne_nil hx))

/-! ### 3. Node-preserving coverings of nested-init layouts (`LCov'`) -/

/-- A strictly increasing map `g : L → M` of nested-init layouts carrying row one and
row-two pairs forward. -/
structure LCov' (L M : Lay') (g : ℕ → ℕ) : Prop where
  lt : ∀ i < L.length, g i < M.length
  mono : ∀ i j, i < j → j < L.length → g i < g j
  r1 : ∀ i j, j < L.length → i ≤ j → j ≤ i + sp' L i → g j ≤ g i + sp' M (g i)
  r2 : ∀ i < L.length, 0 < tg' L i → 0 < tg' M (g i) ∧ g (i + tg' L i) = g i + tg' M (g i)

theorem LCov'.nil (M : Lay') (g : ℕ → ℕ) : LCov' [] M g :=
  ⟨by simp, by simp, by simp, by simp⟩

theorem LCov'.append {A A' B B' : Lay'} {g h : ℕ → ℕ} (hA : WF' A)
    (cA : LCov' A A' g) (cB : LCov' B B' h) :
    LCov' (A ++ B) (A' ++ B')
      (fun i => if i < A.length then g i else A'.length + h (i - A.length)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [List.length_append] at hi ⊢
    split_ifs with h1
    · have := cA.lt i h1; omega
    · have := cB.lt (i - A.length) (by omega); omega
  · intro i j hij hj
    rw [List.length_append] at hj
    split_ifs with h1 h2 h2
    · exact cA.mono i j hij h2
    · have := cA.lt i h1; omega
    · omega
    · have := cB.mono (i - A.length) (j - A.length) (by omega) (by omega); omega
  · intro i j hj hij hji
    rw [List.length_append] at hj
    rcases Nat.lt_or_ge i A.length with h1 | h1
    · rw [sp'_append_left h1] at hji
      have := hA.bound i h1
      have h2 : j < A.length := by omega
      simp only [if_pos h1, if_pos h2]
      rw [sp'_append_left (cA.lt i h1)]
      exact cA.r1 i j h2 hij hji
    · rw [sp'_append_right h1] at hji
      have h2 : ¬ j < A.length := by omega
      simp only [if_neg (not_lt.2 h1), if_neg h2]
      rw [sp'_append_right (by omega), Nat.add_sub_cancel_left]
      have := cB.r1 (i - A.length) (j - A.length) (by omega) (by omega) (by omega)
      omega
  · intro i hi hpos
    rw [List.length_append] at hi
    rcases Nat.lt_or_ge i A.length with h1 | h1
    · rw [tg'_append_left h1] at hpos ⊢
      have h2 : i + tg' A i < A.length := (hA.pr i h1 hpos).2.1
      simp only [if_pos h1, if_pos h2]
      rw [tg'_append_left (cA.lt i h1)]
      exact cA.r2 i h1 hpos
    · rw [tg'_append_right h1] at hpos ⊢
      have h2 : ¬ i + tg' B (i - A.length) < A.length := by omega
      simp only [if_neg (not_lt.2 h1), if_neg h2]
      rw [tg'_append_right (by omega), Nat.add_sub_cancel_left]
      have hsub : i + tg' B (i - A.length) - A.length = i - A.length + tg' B (i - A.length) := by
        omega
      rw [hsub]
      obtain ⟨hpos', heq⟩ := cB.r2 (i - A.length) (by omega) hpos
      exact ⟨hpos', by omega⟩

theorem LCov'.shift {A B : Lay'} (C : Lay') {h : ℕ → ℕ} (cB : LCov' A B h) :
    LCov' A (C ++ B) (fun i => C.length + h i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi; rw [List.length_append]; have := cB.lt i hi; omega
  · intro i j hij hj; have := cB.mono i j hij hj; omega
  · intro i j hj hij hji
    rw [sp'_append_right (by omega), Nat.add_sub_cancel_left]
    have := cB.r1 i j hj hij hji; omega
  · intro i hi hpos
    rw [tg'_append_right (by omega), Nat.add_sub_cancel_left]
    obtain ⟨hpos', heq⟩ := cB.r2 i hi hpos
    exact ⟨hpos', by omega⟩

theorem LCov'.incl {A B : Lay'} (C : Lay') {g : ℕ → ℕ} (c : LCov' A B g) :
    LCov' A (B ++ C) g := by
  refine ⟨?_, c.mono, ?_, ?_⟩
  · intro i hi; rw [List.length_append]; have := c.lt i hi; omega
  · intro i j hj hij hji
    have hi : i < A.length := by omega
    rw [sp'_append_left (c.lt i hi)]
    exact c.r1 i j hj hij hji
  · intro i hi hpos
    rw [tg'_append_left (c.lt i hi)]
    exact c.r2 i hi hpos

theorem LCov'.node {A A' : Lay'} {g : ℕ → ℕ} (c : LCov' A A' g) :
    LCov' ((A.length, 0) :: A) ((A'.length, 0) :: A')
      (fun i => if i = 0 then 0 else g (i - 1) + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | i) hi
    · simp
    · simp only [List.length_cons] at hi
      have := c.lt i (by omega); simp; omega
  · rintro (_ | i) (_ | j) hij hj
    · omega
    · simp
    · omega
    · simp only [List.length_cons] at hj
      have := c.mono i j (by omega) (by omega); simp; omega
  · rintro (_ | i) (_ | j) hj hij hji
    · simp
    · simp only [List.length_cons, sp'_cons_zero] at hj hji
      have := c.lt j (by omega); simp; omega
    · omega
    · simp only [List.length_cons, sp'_cons_succ] at hj hji
      have := c.r1 i j (by omega) (by omega) (by omega)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sp'_cons_succ]
      omega
  · rintro (_ | i) hi hpos
    · simp at hpos
    · simp only [List.length_cons, tg'_cons_succ] at hi hpos
      obtain ⟨hpos', heq⟩ := c.r2 i (by omega) hpos
      have hne : i + 1 + tg' A i ≠ 0 := by omega
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, tg'_cons_succ, hne]
      have hsub : i + 1 + tg' A i - 1 = i + tg' A i := by omega
      rw [hsub, heq]
      exact ⟨hpos', by omega⟩

theorem LCov'.zero_cons {A A' : Lay'} {g : ℕ → ℕ} (c : LCov' A A' g) :
    LCov' ((0, 0) :: A) ((0, 0) :: A')
      (fun i => if i = 0 then 0 else g (i - 1) + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | i) hi
    · simp
    · simp only [List.length_cons] at hi
      have := c.lt i (by omega); simp; omega
  · rintro (_ | i) (_ | j) hij hj
    · omega
    · simp
    · omega
    · simp only [List.length_cons] at hj
      have := c.mono i j (by omega) (by omega); simp; omega
  · rintro (_ | i) (_ | j) hj hij hji
    · simp
    · simp only [sp'_cons_zero] at hji; omega
    · omega
    · simp only [List.length_cons, sp'_cons_succ] at hj hji
      have := c.r1 i j (by omega) (by omega) (by omega)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sp'_cons_succ]
      omega
  · rintro (_ | i) hi hpos
    · simp at hpos
    · simp only [List.length_cons, tg'_cons_succ] at hi hpos
      obtain ⟨hpos', heq⟩ := c.r2 i (by omega) hpos
      have hne : i + 1 + tg' A i ≠ 0 := by omega
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, tg'_cons_succ, hne]
      have hsub : i + 1 + tg' A i - 1 = i + tg' A i := by omega
      rw [hsub, heq]
      exact ⟨hpos', by omega⟩

theorem LCov'.unit {I I' L L' : Lay'} {g h : ℕ → ℕ} (hI : WF' I)
    (cI : LCov' I I' g) (cL : LCov' L L' h) :
    ∃ f, LCov' ((I.length + 1 + L.length, I.length + 1) :: (I ++ (0, 0) :: L))
      ((I'.length + 1 + L'.length, I'.length + 1) :: (I' ++ (0, 0) :: L')) f := by
  let b : ℕ → ℕ := fun i =>
    if i < I.length then g i
    else I'.length + (if i - I.length = 0 then 0 else h (i - I.length - 1) + 1)
  have cb : LCov' (I ++ (0, 0) :: L) (I' ++ (0, 0) :: L') b :=
    LCov'.append hI cI cL.zero_cons
  have hb_tgt : b I.length = I'.length := by simp [b]
  have hlen' : (I' ++ (0, 0) :: L').length = I'.length + 1 + L'.length := by simp; omega
  refine ⟨fun i => if i = 0 then 0 else b (i - 1) + 1, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) hi
    · simp
    · simp only [List.length_cons] at hi
      have := cb.lt i (by omega); simp; omega
  · rintro (_ | i) (_ | j) hij hj
    · omega
    · simp
    · omega
    · simp only [List.length_cons] at hj
      have := cb.mono i j (by omega) (by omega); simp; omega
  · rintro (_ | i) (_ | j) hj hij hji
    · simp
    · simp only [List.length_cons, sp'_cons_zero] at hj hji
      have := cb.lt j (by omega)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sp'_cons_zero, zero_add]
      omega
    · omega
    · simp only [List.length_cons, sp'_cons_succ] at hj hji
      have := cb.r1 i j (by omega) (by omega) (by omega)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sp'_cons_succ]
      omega
  · rintro (_ | i) hi hpos
    · simp only [tg'_cons_zero, zero_add, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel,
        hb_tgt]
      exact ⟨Nat.succ_pos _, trivial⟩
    · simp only [List.length_cons, tg'_cons_succ] at hi hpos
      obtain ⟨hpos', heq⟩ := cb.r2 i (by omega) hpos
      have hne : i + 1 + tg' (I ++ (0, 0) :: L) i ≠ 0 := by omega
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, tg'_cons_succ, hne]
      have hsub : i + 1 + tg' (I ++ (0, 0) :: L) i - 1 = i + tg' (I ++ (0, 0) :: L) i := by omega
      rw [hsub, heq]
      exact ⟨hpos', by omega⟩

theorem lay'_app (x : U) : ∀ y : U, TopChild y → lay' (app x y) = lay' x ++ lay' y
  | .nil, _ => by simp [app, lay']
  | .child i c, h => by
    simp only [app, lay', lay'_app x i h, List.append_assoc]
  | .unit _ _, h => h.elim

/-- **`EmbL` induces nested-init layout coverings on all of `UnitForest.U`.** -/
theorem embL_lcov' {x y : U} (h : EmbL x y) : ∃ g, LCov' (lay' x) (lay' y) g := by
  induction h with
  | nil y => exact ⟨id, LCov'.nil _ _⟩
  | @split x₁ x₂ j d hx _ _ ih1 ih2 =>
    obtain ⟨g, hg⟩ := ih1
    obtain ⟨h, hh⟩ := ih2
    rw [lay'_app _ _ hx]
    exact ⟨_, LCov'.append (lay'_wf x₁) hg (hh.shift [((lay' d).length, 0)])⟩
  | @child i c j d _ _ ih1 ih2 =>
    obtain ⟨g, hg⟩ := ih1
    obtain ⟨h, hh⟩ := ih2
    exact ⟨_, LCov'.append (lay'_wf i) hg hh.node⟩
  | @unit i l j m _ _ ih1 ih2 =>
    obtain ⟨g, hg⟩ := ih1
    obtain ⟨h, hh⟩ := ih2
    exact LCov'.unit (lay'_wf i) hg hh
  | @dive x j d _ ih =>
    obtain ⟨h, hh⟩ := ih
    exact ⟨_, (hh.shift [((lay' d).length, 0)]).shift (lay' j)⟩
  | @skipUnit x j m _ ih =>
    obtain ⟨h, hh⟩ := ih
    exact ⟨_, (hh.incl ((0, 0) :: lay' m)).shift
      [((lay' j).length + 1 + (lay' m).length, (lay' j).length + 1)]⟩
  | @diveLimit x j m _ ih =>
    obtain ⟨h, hh⟩ := ih
    have h1 : LCov' (lay' x) (lay' j ++ (0, 0) :: lay' m) _ :=
      (hh.shift [(0, 0)]).shift (lay' j)
    exact ⟨_, h1.shift [((lay' j).length + 1 + (lay' m).length, (lay' j).length + 1)]⟩

theorem codeCovers_of_lcov' {L M : Lay'} {g : ℕ → ℕ} (c : LCov' L M g) :
    CodeCovers (layCode' L) (layCode' M) := by
  refine codeCovers_of g ?_ ?_ ?_
  · intro i hi; rw [layCode'_size] at hi ⊢; exact c.lt i hi
  · intro i j hij hj; rw [layCode'_size] at hj; exact c.mono i j hij hj
  · intro r hr i hi j hj h
    rw [layCode'_size] at hi hj
    have gi := c.lt i hi
    have gj := c.lt j hj
    rcases hr with rfl | rfl
    · rw [layCode'_one hi hj] at h
      rw [layCode'_one gi gj]
      refine ⟨?_, c.r1 i j hj h.1 h.2⟩
      rcases h.1.lt_or_eq with h' | rfl
      · exact (c.mono i j h' hj).le
      · exact le_rfl
    · rw [layCode'_two hi hj] at h
      rw [layCode'_two gi gj]
      rcases h with rfl | ⟨hpos, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (c.r2 i hi hpos)

/-- **`EmbL` implies covering for raw nested-init codes on all of `UnitForest.U`.** -/
theorem embL_layCode'_covers {x y : U} (h : EmbL x y) :
    CodeCovers (layCode' (lay' x)) (layCode' (lay' y)) := by
  obtain ⟨g, hg⟩ := embL_lcov' h
  exact codeCovers_of_lcov' hg

/-- **`EmbL` on normal forms implies covering for `E'` on all of `UnitForest.U`.** -/
theorem embL_E'_covers {x y : U} (h : EmbL (N x) (N y)) : CodeCovers (E' x) (E' y) :=
  embL_layCode'_covers h

theorem embL_ne_nil {x y : U} (h : EmbL x y) (hx : x ≠ .nil) : y ≠ .nil := by
  rintro rfl
  cases h with
  | nil => exact hx rfl

/-- **`EmbL` on normal forms orders the original unmarked values of `E'`** in every
pure-`R₂` presentation. -/
theorem E'_value_mono_of_embL {rows : Rows} (hR : presents (· ≤ 2) false rows) {x y : U}
    (h : EmbL (N x) (N y)) (hx : x ≠ .nil) :
    canonicalValue 2 (E' x) ≤ canonicalValue 2 (E' y) := by
  have hy : y ≠ .nil := by
    intro hy0
    subst hy0
    exact embL_ne_nil h (N_ne_nil hx) rfl
  have vs : ∀ {z}, z ≠ U.nil → valueIs rows 2 (E' z) (canonicalValue 2 (E' z)) := by
    intro z hz
    rw [← RnCodedMinima.codeValue_eq_canonical hR (E'_pattern hz)]
    exact RnCodedMinima.codeValue_valueIs hR (E'_pattern hz)
  exact value_le_of_codeCovers (E'_pattern hx).1 (embL_E'_covers h) (vs hx) (vs hy)

/-! ### 4. Covering-WQO for `E'` on all of `UnitForest.U` -/

/-- **Covering-WQO for the nested-init normalized encoder `E'` (closes A-R1105 open WQO).**
Every sequence of unit forests has `m < n` whose normal forms embed (`EmbL`), whose `E'`
codes cover, and whose ranks increase. -/
theorem E'_wqo (x : ℕ → U) :
    ∃ m n, m < n ∧ EmbL (N (x m)) (N (x n)) ∧ CodeCovers (E' (x m)) (E' (x n)) ∧
      U.t (x m) ≤ U.t (x n) := by
  obtain ⟨g, hg⟩ :=
    (Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set Ordinal.{0})).exists_monotone_subseq
      (f := fun n => U.t (x n)) (fun _ => Set.mem_univ _)
  obtain ⟨m, n, hmn, h⟩ := embL_wqo (fun k => N (x (g k)))
  exact ⟨g m, g n, g.strictMono hmn, h, embL_E'_covers h, hg hmn.le⟩

/-- **Covering-WQO with simultaneous pure-`R₂` value monotonicity for nonempty unit forests.** -/
theorem E'_wqo_value {rows : Rows} (hR : presents (· ≤ 2) false rows) (x : ℕ → U)
    (hne : ∀ k, x k ≠ .nil) :
    ∃ m n, m < n ∧ EmbL (N (x m)) (N (x n)) ∧ CodeCovers (E' (x m)) (E' (x n)) ∧
      U.t (x m) ≤ U.t (x n) ∧ canonicalValue 2 (E' (x m)) ≤ canonicalValue 2 (E' (x n)) := by
  obtain ⟨m, n, hmn, he, hc, ht⟩ := E'_wqo x
  exact ⟨m, n, hmn, he, hc, ht, E'_value_mono_of_embL hR he (hne m)⟩

/-! ### 5. Refutation of unnormalized `EmbL x y → CodeCovers (E x) (E y)` (and for `E'`) -/

/-- Three wrappers over a leaf: `N`-fixed, 4 layout points, rank `ω ^ (ω ^ ω) < ε₀`. -/
def wrap3Leaf : U := RnUnitWrapping.wrap 3 (.child .nil .nil)

/-- One wrapper over `pEp` (three wrappers total over `unit nil leaf`): `strip` collapses
all inner wrappers and `dropFirst` drops the limit leaf, leaving `N wrap1pEp = child nil (unit nil nil)`
with only 3 layout points. -/
def wrap1pEp : U := RnUnitWrapping.wrap 1 pEp

theorem embL_wrap3Leaf_wrap1pEp : EmbL wrap3Leaf wrap1pEp := by
  have h0 : EmbL (.child .nil .nil) (.unit .nil (.child .nil .nil)) :=
    .diveLimit (H.refl _).toEmbL
  exact .child (.nil _) (.child (.nil _) (.child (.nil _) h0))

theorem size_E_wrap3Leaf : size (E wrap3Leaf) = 4 := by
  simp [E, nodeCode, layCode_size, wrap3Leaf, RnUnitWrapping.wrap, N, strip, epsB, lay]

theorem size_E_wrap1pEp : size (E wrap1pEp) = 3 := by
  simp [E, nodeCode, layCode_size, wrap1pEp, RnUnitWrapping.wrap, pEp, N, strip, epsB, dropFirst,
    lay]

theorem size_E'_wrap3Leaf : size (E' wrap3Leaf) = 4 := by
  simp [E', layCode'_size, wrap3Leaf, RnUnitWrapping.wrap, N, strip, epsB, lay']

theorem size_E'_wrap1pEp : size (E' wrap1pEp) = 3 := by
  simp [E', layCode'_size, wrap1pEp, RnUnitWrapping.wrap, pEp, N, strip, epsB, dropFirst, lay']

theorem codeCovers_size_le {c d : ℕ} (h : CodeCovers c d) : size c ≤ size d := by
  obtain ⟨f, hmono, -⟩ := h
  have hle := Fintype.card_le_of_injective f hmono.injective
  simp only [Fintype.card_fin] at hle
  exact hle

theorem not_codeCovers_E_wrap3 : ¬ CodeCovers (E wrap3Leaf) (E wrap1pEp) := by
  intro h
  have hle := codeCovers_size_le h
  rw [size_E_wrap3Leaf, size_E_wrap1pEp] at hle
  omega

theorem not_codeCovers_E'_wrap3 : ¬ CodeCovers (E' wrap3Leaf) (E' wrap1pEp) := by
  intro h
  have hle := codeCovers_size_le h
  rw [size_E'_wrap3Leaf, size_E'_wrap1pEp] at hle
  omega

/-- **Refutation of A-R1096's open conjecture on `E`**: `EmbL x y` does NOT imply
`CodeCovers (E x) (E y)` on all of `UnitForest.U`. -/
theorem not_embL_E_covers : ¬ (∀ x y : U, EmbL x y → CodeCovers (E x) (E y)) :=
  fun h => not_codeCovers_E_wrap3 (h wrap3Leaf wrap1pEp embL_wrap3Leaf_wrap1pEp)

/-- **Refutation of the analogous conjecture on `E'`**: `EmbL x y` does NOT imply
`CodeCovers (E' x) (E' y)` on all of `UnitForest.U`. -/
theorem not_embL_E'_covers : ¬ (∀ x y : U, EmbL x y → CodeCovers (E' x) (E' y)) :=
  fun h => not_codeCovers_E'_wrap3 (h wrap3Leaf wrap1pEp embL_wrap3Leaf_wrap1pEp)

theorem rank_wrap3Leaf : U.t wrap3Leaf = ω ^ (ω ^ ω) := by
  simp [wrap3Leaf, RnUnitWrapping.wrap, U.t]

/-- Corroboration below `ε₀` via `R1Calculator` (`by decide`): `ω ^ (ω ^ ω) < ε₀` has
pure-`R₁` row-1 endpoint `ω ^ (ω ^ ω) + ω ^ ω + ω + 1`. -/
theorem r1calc_omega_tower3_endpoint :
    let n1 : ONote := ONote.oadd .zero 1 .zero
    let nw : ONote := ONote.oadd n1 1 .zero
    let nww : ONote := ONote.oadd nw 1 .zero
    let nwww : ONote := ONote.oadd nww 1 .zero
    R1Calculator.endpoint nwww =
      ONote.oadd nww 1 (ONote.oadd nw 1 (ONote.oadd n1 1 n1)) := by
  decide

end LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO

#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO.lay'_wf
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO.layCode'_pattern
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO.E'_pattern
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO.embL_lcov'
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO.embL_layCode'_covers
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO.embL_E'_covers
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO.E'_value_mono_of_embL
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO.E'_wqo
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO.E'_wqo_value
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO.embL_wrap3Leaf_wrap1pEp
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO.not_codeCovers_E_wrap3
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO.not_codeCovers_E'_wrap3
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO.not_embL_E_covers
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO.not_embL_E'_covers
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO.rank_wrap3Leaf
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO.r1calc_omega_tower3_endpoint
