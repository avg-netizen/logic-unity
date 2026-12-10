import LogicUnity.TrackC.ProofsReal

/-!
# LogicUnity.TrackC.ProofsBitMoments

The bit-moment engine of C-R16 in every dimension and every degree (C-R17).

For a binary word `w` (`f` for 0, `t` for 1) the value `V(w)` is the top-right entry of the
matrix of `◁ w ▷`.  Writing every binary letter as `F + b·E` (`F` the matrix of `f`,
`E` = matrix of `t` − matrix of `f`) expands `V(w)` as a sum over the sub-masks `m` of the
bits of `w` of coefficients `c(m)` that do not depend on `w` (`value_expand`).

* `BitDegree I D` — the coefficient of every mask with more than `D` ones is zero: then
  `V` is a polynomial of degree `≤ D` in the bits, for words of every length.
* `moment_balance` — a family of pairs of words of one length with weights, whose sources
  and targets have the same weighted moments for every mask with at most `D` ones, has
  equal weighted value sums at both ends.
* `no_strict_of_moments` — with derivations from every source to its target, one of them
  replayed and using every rule, no rule is strict.
* `triangular_bitDegree` — an upper triangular interpretation of dimension `d` in which `f`
  and `t` have the same diagonal satisfies `BitDegree I d` (a path of states can rise at
  most `d` times).
-/

namespace LogicUnity.TrackC

open Matrix

variable {d : ℕ}

/-! ### Words, masks and the expansion -/

/-- The binary word of a list of bits: `f` for `false`, `t` for `true`. -/
def binWord (w : List Bool) : List Sym := w.map (fun b => if b then Sym.t else Sym.f)

/-- The product along a mask: `E` at `true`, `F` at `false`. -/
def bitTerm {n : ℕ} (F E : Matrix (Fin n) (Fin n) ℝ) (m : List Bool) : Matrix (Fin n) (Fin n) ℝ :=
  (m.map (fun b => if b then E else F)).prod

/-- `m` is a sub-mask of `w` (same length, `m ≤ w` bitwise). -/
def fitsB : List Bool → List Bool → Bool
  | [], [] => true
  | a :: m, b :: w => (!a || b) && fitsB m w
  | _, _ => false

/-- All masks of length `n`. -/
def allMasks : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allMasks n).map (false :: ·) ++ (allMasks n).map (true :: ·)

theorem list_sum_apply {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℝ)) (i j : Fin n) :
    L.sum i j = (L.map (fun A => A i j)).sum := by
  induction L with
  | nil => simp
  | cons A L ih => simp [ih]

theorem sum_map_mul_left' {n : ℕ} {α : Type} (L : List α) (A : Matrix (Fin n) (Fin n) ℝ)
    (g : α → Matrix (Fin n) (Fin n) ℝ) :
    (L.map (fun x => A * g x)).sum = A * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih, Matrix.mul_add]

theorem sum_map_mul_right' {n : ℕ} {α : Type} (L : List α) (A : Matrix (Fin n) (Fin n) ℝ)
    (g : α → Matrix (Fin n) (Fin n) ℝ) :
    (L.map (fun x => g x * A)).sum = (L.map g).sum * A := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih, Matrix.add_mul]

/-- **Expansion of a binary word.** -/
theorem eval_binWord (I : MatrixInterp d) (w : List Bool) :
    I.eval (binWord w) = ((allMasks w.length).map (fun m =>
      if fitsB m w then bitTerm (I.mat .f) (I.mat .t - I.mat .f) m else 0)).sum := by
  induction w with
  | nil => simp [binWord, allMasks, fitsB, bitTerm, MatrixInterp.eval]
  | cons b w ih =>
    set F := I.mat .f
    set E := I.mat .t - I.mat .f
    have hF : ((allMasks w.length).map (fun m =>
        if fitsB (false :: m) (b :: w) then bitTerm F E (false :: m) else 0)).sum =
        F * I.eval (binWord w) := by
      rw [ih, ← sum_map_mul_left']
      congr 1
      apply List.map_congr_left
      intro m _
      simp only [fitsB, Bool.not_false, Bool.true_or, Bool.true_and, bitTerm, List.map_cons,
        List.prod_cons, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp
    have hE : ((allMasks w.length).map (fun m =>
        if fitsB (true :: m) (b :: w) then bitTerm F E (true :: m) else 0)).sum =
        if b then E * I.eval (binWord w) else 0 := by
      cases b
      · simp [fitsB]
      · rw [ih, ← sum_map_mul_left']
        simp only [↓reduceIte]
        congr 1
        apply List.map_congr_left
        intro m _
        simp only [fitsB, Bool.not_true, Bool.false_or, Bool.true_and, bitTerm, List.map_cons,
          List.prod_cons, ↓reduceIte]
        split_ifs <;> simp
    have hl : (b :: w).length = w.length + 1 := rfl
    rw [hl, allMasks, List.map_append, List.sum_append, List.map_map, List.map_map]
    have e1 : ((allMasks w.length).map ((fun m => if fitsB m (b :: w) then
        bitTerm (I.mat .f) (I.mat .t - I.mat .f) m else 0) ∘ (false :: ·))).sum =
        F * I.eval (binWord w) := hF
    have e2 : ((allMasks w.length).map ((fun m => if fitsB m (b :: w) then
        bitTerm (I.mat .f) (I.mat .t - I.mat .f) m else 0) ∘ (true :: ·))).sum =
        if b then E * I.eval (binWord w) else 0 := hE
    rw [e1, e2]
    show I.mat (if b then Sym.t else Sym.f) * I.eval (binWord w) = _
    cases b
    · simp [F]
    · simp only [↓reduceIte, E, F]
      rw [← Matrix.add_mul]
      simp

/-! ### Values and coefficients -/

/-- The value of a binary word. -/
def MatrixInterp.bval (I : MatrixInterp d) (w : List Bool) : ℝ :=
  I.eval ([.lmark] ++ binWord w ++ [.rmark]) 0 (Fin.last d)

/-- The coefficient of a mask. -/
def MatrixInterp.coef (I : MatrixInterp d) (m : List Bool) : ℝ :=
  (I.mat .lmark * bitTerm (I.mat .f) (I.mat .t - I.mat .f) m * I.mat .rmark) 0 (Fin.last d)

theorem value_expand (I : MatrixInterp d) (w : List Bool) :
    I.bval w = ((allMasks w.length).map (fun m => if fitsB m w then I.coef m else 0)).sum := by
  have e : I.eval ([.lmark] ++ binWord w ++ [.rmark]) =
      I.mat .lmark * I.eval (binWord w) * I.mat .rmark := by
    rw [I.eval_append, I.eval_append]
    simp [MatrixInterp.eval]
  unfold MatrixInterp.bval
  rw [e, eval_binWord, ← sum_map_mul_left', ← sum_map_mul_right', list_sum_apply, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, MatrixInterp.coef]
  split_ifs <;> simp

/-- **Bit degree at most `D`**: masks with more than `D` ones have coefficient zero. -/
def BitDegree (I : MatrixInterp d) (D : ℕ) : Prop :=
  ∀ m : List Bool, D < m.count true → I.coef m = 0

theorem BitDegree.mono {I : MatrixInterp d} {D D' : ℕ} (h : BitDegree I D) (hD : D ≤ D') :
    BitDegree I D' := fun m hm => h m (lt_of_le_of_lt hD hm)

/-! ### Certificates -/

/-- A weighted pair of bit words. -/
structure MomentEdge where
  src : List Bool
  dst : List Bool
  weight : ℕ

/-- The weighted number of words of one side having ones on the mask. -/
def moment (data : List MomentEdge) (side : MomentEdge → List Bool) (m : List Bool) : ℕ :=
  (data.map (fun e => if fitsB m (side e) then e.weight else 0)).sum

theorem swap_sums {α β : Type} (L : List α) (M : List β) (w : α → ℝ) (g : β → ℝ)
    (P : β → α → Bool) :
    (L.map (fun e => w e * (M.map (fun m => if P m e then g m else 0)).sum)).sum =
    (M.map (fun m => g m * (L.map (fun e => if P m e then w e else 0)).sum)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, List.sum_map_add, ih]
    congr 1
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro m _
    split_ifs <;> ring

/-- **Moment balance.**  With `BitDegree I D`, a family of pairs of words of length `k`
whose weighted moments agree on every mask with at most `D` ones has equal weighted value
sums at both ends. -/
theorem moment_balance (I : MatrixInterp d) {D : ℕ} (hdeg : BitDegree I D) (k : ℕ)
    (data : List MomentEdge) (hlen : ∀ e ∈ data, e.src.length = k ∧ e.dst.length = k)
    (hbal : ∀ m ∈ allMasks k, m.count true ≤ D →
      moment data MomentEdge.src m = moment data MomentEdge.dst m) :
    (data.map (fun e => (e.weight : ℝ) * I.bval e.dst)).sum =
      (data.map (fun e => (e.weight : ℝ) * I.bval e.src)).sum := by
  have expand : ∀ (side : MomentEdge → List Bool), (∀ e ∈ data, (side e).length = k) →
      (data.map (fun e => (e.weight : ℝ) * I.bval (side e))).sum =
      ((allMasks k).map (fun m => I.coef m * (moment data side m : ℝ))).sum := by
    intro side hs
    have h1 : (data.map (fun e => (e.weight : ℝ) * I.bval (side e))).sum =
        (data.map (fun e => (e.weight : ℝ) * ((allMasks k).map (fun m =>
          if fitsB m (side e) then I.coef m else 0)).sum)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro e he
      rw [value_expand, hs e he]
    rw [h1, swap_sums data (allMasks k) (fun e => (e.weight : ℝ)) I.coef (fun m e => fitsB m (side e))]
    apply congrArg List.sum
    apply List.map_congr_left
    intro m _
    congr 1
    unfold moment
    rw [Nat.cast_list_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply]
    split_ifs <;> simp
  rw [expand MomentEdge.dst (fun e he => (hlen e he).2),
    expand MomentEdge.src (fun e he => (hlen e he).1)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  by_cases hc : m.count true ≤ D
  · rw [hbal m hm hc]
  · rw [hdeg m (not_le.1 hc), zero_mul, zero_mul]

/-- A certificate edge with its derivation. -/
structure RoutedMomentEdge where
  edge : MomentEdge
  path : List (Rule × ℕ)

/-- The marked word of a list of bits. -/
def markedWord (w : List Bool) : List Sym := [.lmark] ++ binWord w ++ [.rmark]

/-- **No strict rule from a moment certificate**, every dimension: `BitDegree I D`, a
first edge whose replayed derivation uses every rule and has positive weight, and further
edges with replayed derivations, all of one length and with balanced moments up to `D`. -/
theorem no_strict_of_moments (I : MatrixInterp d) (hw : I.WeaklyOrients)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) {D : ℕ} (hdeg : BitDegree I D) (k : ℕ)
    (e0 : RoutedMomentEdge) (rest : List RoutedMomentEdge)
    (hlen : ∀ e ∈ (e0 :: rest).map RoutedMomentEdge.edge, e.src.length = k ∧ e.dst.length = k)
    (hbal : ∀ m ∈ allMasks k, m.count true ≤ D →
      moment ((e0 :: rest).map RoutedMomentEdge.edge) MomentEdge.src m =
        moment ((e0 :: rest).map RoutedMomentEdge.edge) MomentEdge.dst m)
    (h0 : runDerivation e0.path (markedWord e0.edge.src) = some (markedWord e0.edge.dst))
    (pos : Rule → ℕ) (hmem : ∀ r, (r, pos r) ∈ e0.path) (hpos : 0 < e0.edge.weight)
    (hrest : ∀ e ∈ rest, runDerivation e.path (markedWord e.edge.src) = some (markedWord e.edge.dst)) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  intro r hs
  have heq := moment_balance I hdeg k _ hlen hbal
  have weak : ∀ e ∈ rest, (e.edge.weight : ℝ) * I.bval e.edge.dst ≤
      (e.edge.weight : ℝ) * I.bval e.edge.src := by
    intro e he
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact I.rewrites_matGE hw (runDerivation_sound _ _ _ (hrest e he)) 0 (Fin.last d)
  have strict : I.bval e0.edge.dst < I.bval e0.edge.src :=
    lt_of_not_ge fun hn => no_strict_of_cert I hw h00 e0.path _ _ h0 pos hmem hn r hs
  have hp : (0 : ℝ) < e0.edge.weight := by exact_mod_cast hpos
  have lt := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left strict hp) (List.sum_le_sum weak)
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at heq
  linarith

/-! ### Triangular interpretations with equal binary diagonals -/

/-- Products of upper triangular matrices of which `s` are strictly upper triangular
vanish below the `s`-th superdiagonal. -/
theorem prod_entry_zero {n : ℕ} :
    ∀ (L : List (Matrix (Fin n) (Fin n) ℝ)),
      (∀ A ∈ L, ∀ i j : Fin n, j < i → A i j = 0) →
      ∀ (s : ℕ), s ≤ (L.filter (fun A => decide (∀ i : Fin n, A i i = 0))).length →
      ∀ i j : Fin n, j.val < i.val + s → L.prod i j = 0
  | [], _, s, hs, i, j, hij => by
    simp at hs
    subst hs
    simp only [List.prod_nil, Matrix.one_apply]
    rw [if_neg (by intro h; rw [h] at hij; omega)]
  | A :: L, hU, s, hs, i, j, hij => by
    simp only [List.prod_cons, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hA : ∀ i j : Fin n, j < i → A i j = 0 := hU A (List.mem_cons_self ..)
    have hL : ∀ B ∈ L, ∀ i j : Fin n, j < i → B i j = 0 := fun B hB => hU B (List.mem_cons_of_mem _ hB)
    by_cases hd : ∀ i : Fin n, A i i = 0
    · -- strictly upper: `A i k ≠ 0` needs `i < k`
      have hs' : s - 1 ≤ (L.filter (fun A => decide (∀ i : Fin n, A i i = 0))).length := by
        rw [List.filter_cons_of_pos (by simpa using hd)] at hs
        simp at hs
        omega
      by_cases hki : k.val ≤ i.val
      · rcases Nat.eq_or_lt_of_le hki with e | e
        · have : k = i := Fin.ext e
          rw [this, hd i, zero_mul]
        · rw [hA i k (by exact e), zero_mul]
      · rcases Nat.eq_zero_or_pos s with h0 | h0
        · subst h0
          rcases lt_or_ge j.val k.val with hjk | hjk
          · rw [prod_entry_zero L hL 0 (Nat.zero_le _) k j (by omega), mul_zero]
          · omega
        · rw [prod_entry_zero L hL (s - 1) hs' k j (by omega), mul_zero]
    · have hs' : s ≤ (L.filter (fun A => decide (∀ i : Fin n, A i i = 0))).length := by
        rw [List.filter_cons_of_neg (by simpa using hd)] at hs
        exact hs
      by_cases hki : k.val < i.val
      · rw [hA i k hki, zero_mul]
      · rw [prod_entry_zero L hL s hs' k j (by omega), mul_zero]

theorem count_le_filter {n : ℕ} (F E : Matrix (Fin n) (Fin n) ℝ) (hE : ∀ i, E i i = 0) :
    ∀ m : List Bool, m.count true ≤ ((m.map (fun b => if b then E else F)).filter
      (fun A => decide (∀ i : Fin n, A i i = 0))).length
  | [] => by simp
  | b :: m => by
    have ih := count_le_filter F E hE m
    cases b
    · simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte]
      by_cases h : ∀ i, F i i = 0
      · rw [List.filter_cons_of_pos (by simpa using h)]
        simp only [List.length_cons, List.count_cons]
        simp
        omega
      · rw [List.filter_cons_of_neg (by simpa using h)]
        simpa [List.count_cons] using ih
    · simp only [List.map_cons, ↓reduceIte]
      rw [List.filter_cons_of_pos (by simpa using hE)]
      simp only [List.length_cons, List.count_cons_self]
      omega

/-- **Upper triangular, equal binary diagonals: bit degree at most `d`.** -/
theorem triangular_bitDegree (I : MatrixInterp d) (ht : I.IsUpperTriangular)
    (hdiag : ∀ i, I.mat .t i i = I.mat .f i i) : BitDegree I d := by
  intro m hm
  have hzero : bitTerm (I.mat .f) (I.mat .t - I.mat .f) m = 0 := by
    ext i j
    have hU : ∀ A ∈ m.map (fun b => if b then I.mat .t - I.mat .f else I.mat .f),
        ∀ i j : Fin (d + 1), j < i → A i j = 0 := by
      intro A hA i j hij
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hA
      cases b
      · exact ht .f i j hij
      · simp [ht .t i j hij, ht .f i j hij]
    have hcount := count_le_filter (I.mat .f) (I.mat .t - I.mat .f)
      (fun i => by simp [hdiag i]) m
    exact prod_entry_zero _ hU (m.count true) hcount i j (by have := j.isLt; omega)
  unfold MatrixInterp.coef
  rw [hzero]
  simp

end LogicUnity.TrackC

#print axioms LogicUnity.TrackC.eval_binWord
#print axioms LogicUnity.TrackC.value_expand
#print axioms LogicUnity.TrackC.moment_balance
#print axioms LogicUnity.TrackC.no_strict_of_moments
#print axioms LogicUnity.TrackC.prod_entry_zero
#print axioms LogicUnity.TrackC.triangular_bitDegree
