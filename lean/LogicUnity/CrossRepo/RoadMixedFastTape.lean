import LogicUnity.CrossRepo.RoadMixedFastExpr

/-!
# MIXED, FAST 6: canonical tapes and comparison of tapes in polynomial time

* `rewriteFast B D U` is the library's `rewriteTape B D U` with a counter (`rewriteFast_eq`): from a Mixed tape over the base step `B` to the canonical tape of the same source over `D`. At most `43 * (2 * ℓ + |B| + 20) ^ 6 + 30 * ((|D| + 1) * ℓ) ^ 5` steps for `ℓ` rows (`rewriteFast_cost`).
* `compareFast B D U V` is the library's `compareTapes B D U V` with a counter (`compareFast_eq`), at most `85 * (2 * (ℓ + m) + |B| + |D| + 20) ^ 6` steps (`compareFast_cost`).

The equalities and the bounds hold for all inputs `U`, `V`, also for those that are not accepted. The hypothesis `Base` on the base steps is a finite check for the steps of the library (`base_of`); `eps_base` is the epsilon step.

## Cost model

One step is one pass over one row (parser and printer), one visit of a node of a script or of a notation, one recursive call of a comparison, or one letter of a word written. See the heads of `RoadMixedFastParse` and `RoadMixedFastEval` for the charges. The printer counts the rows that it writes, moves or appends, and the labels of a row count as one. The numbers that occur are

* labels: at most the number of rows of the input or the output, plus 5, or labels of the input moved by such a number;
* coefficients of notations: at most the number of letters of the word (`read_val`);
* stages: at most the number of rows;
* the counter itself, below the bound.

Not counted: hashing collisions, memory management, and the arithmetic on the numbers above.
-/

namespace LogicUnity.CrossRepo.RoadMixedFast

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open LogicUnity.CrossRepo.RoadMixedCost
open BOPath.Above BOPath.Above.Product
open Diagram (baseStep)
open LogicUnity.CrossRepo.RoadFiniteProof.Sec (copies_length)

/-! ## Tidying -/

mutual
/-- `tidy` with counter. Both comparisons of `collapse` are charged. -/
def tidyF : Expr → Expr × ℕ
  | .seed => (.seed, 1)
  | .move i a b s =>
    let a' := tidyF a
    let b' := tidyF b
    let s' := tidySumF s
    let w := Expr.move i a'.1 b'.1 s'.1
    (collapse i a'.1 b'.1 s'.1, 1 + a'.2 + b'.2 + s'.2 + chE w b'.1 + chE w (leading s'.1))
def tidySumF : Cnf → Cnf × ℕ
  | [] => ([], 1)
  | (none, f) :: s => let r := tidySumF s; ((none, f) :: r.1, 1 + r.2)
  | (some a, f) :: s => let a' := tidyF a; let r := tidySumF s; ((some a'.1, f) :: r.1, 1 + a'.2 + r.2)
end

theorem tidyF_eq (u : Expr) : (tidyF u).1 = tidy u := by
  induction u using tidy.induct (motive_2 := fun s => (tidySumF s).1 = tidySum s) with
  | case1 => rfl
  | case2 i a b s ha hb hs => rw [tidyF, tidy]; dsimp only; rw [ha, hb, hs]
  | case3 => rfl
  | case4 f s h => rw [tidySumF, tidySum]; dsimp only; rw [h]
  | case5 a f s ha hs => rw [tidySumF, tidySum]; dsimp only; rw [ha, hs]

theorem tidySumF_eq : ∀ s : Cnf, (tidySumF s).1 = tidySum s
  | [] => rfl
  | (none, f) :: s => by rw [tidySumF, tidySum]; dsimp only; rw [tidySumF_eq s]
  | (some a, f) :: s => by rw [tidySumF, tidySum]; dsimp only; rw [tidySumF_eq s, tidyF_eq]

theorem eS_tidy (c L : ℕ) : ∀ s : Cnf, eS c L (tidySum s) ≤ eS c L s
  | [] => le_rfl
  | (none, f) :: s => by have := eS_tidy c L s; rw [tidySum, eS, eS]; omega
  | (some a, f) :: s => by have := eS_tidy c L s; have := el_tidy c a; rw [tidySum, eS, eS]; omega

theorem el_parts (c i : ℕ) (a b : Expr) (s : Cnf) : el c (.move i (tidy a) (tidy b) (tidySum s)) ≤ el c (.move i a b s) := by
  have h1 := el_tidy c a
  have h2 := el_tidy c b
  have h3 := eS_tidy c (c + 6 * i + 4 + el c a + el c b) s
  have h4 := eS_mono c (show c + 6 * i + 4 + el c (tidy a) + el c (tidy b) ≤ c + 6 * i + 4 + el c a + el c b by omega) (tidySum s)
  rw [el, el]; omega

theorem tidyF_nodes (c M : ℕ) (u : Expr) : el c u ≤ M → (tidyF u).2 ≤ u.wt * (2 * ((2 * M * M + M + M + 1) * (2 * (M + M) + 3)) + 2) := by
  set Z := (2 * M * M + M + M + 1) * (2 * (M + M) + 3)
  induction u using el.induct (c := c) (motive_2 := fun L s => eS c L s ≤ M → (tidySumF s).2 ≤ 1 + cnfWt s * (2 * Z + 2)) with
  | case1 => intro _; rw [tidyF, Expr.wt]; omega
  | case2 j a b s ha hb hs =>
    intro h
    have w := (el_parts c j a b s).trans h
    rw [el] at h
    have h1 := ha (by omega)
    have h2 := hb (by omega)
    have h3 := hs (by omega)
    have hb' : el c (tidy b) ≤ M := (el_tidy c b).trans (by omega)
    have hl : el c (leading (tidySum s)) ≤ M := by
      have := el_leading c (c + 6 * j + 4 + el c a + el c b) (tidySum s)
      have := eS_tidy c (c + 6 * j + 4 + el c a + el c b) s
      have := el_five c a
      omega
    have c1 : chE _ _ ≤ Z := chE_le w hb'
    have c2 : chE _ _ ≤ Z := chE_le w hl
    rw [tidyF, Expr.wt]; dsimp only
    rw [tidyF_eq, tidyF_eq, tidySumF_eq, Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
  | case3 => rw [tidySumF]; omega
  | case4 L e t h => rename_i b; rw [eS] at b; have := h (by omega); rw [tidySumF, cnfWt, Nat.add_mul]; dsimp only; omega
  | case5 L u e t hu ht =>
    rename_i b; rw [eS] at b
    have := hu (by omega); have := ht (by omega)
    rw [tidySumF, cnfWt, Nat.add_mul, Nat.add_mul]; dsimp only; omega

/-! ## Words of sums -/

/-- `powerWord` with counter. -/
def pwF : ONote → Word × ℕ
  | .zero => ([], 1)
  | .oadd a k b =>
    let x := pwF a
    let y := pwF b
    let c := copies (0 :: BOPath.Above.Words.rise 4 x.1) k.val
    (PointerCover.join c y.1, x.2 + y.2 + (k.val + 1) * (c.length + 1) + c.length + y.1.length + 1)

/-- `digits` with counter. -/
def digF (d : ℕ) : ℕ → Cnf → Word × ℕ
  | _, [] => ([], 1)
  | i, (_, f) :: s =>
    let x := pwF f.1
    let w := term d i x.1
    let r := digF d (i + 1) s
    (plus d w r.1, x.2 + r.2 + 2 * w.length + 2 * r.1.length + 1)

theorem pwF_eq : ∀ o, (pwF o).1 = powerWord o
  | .zero => rfl
  | .oadd a k b => by rw [pwF, powerWord]; dsimp only; rw [pwF_eq a, pwF_eq b]

theorem digF_eq (d : ℕ) : ∀ (s : Cnf) (i : ℕ), (digF d i s).1 = digits d i s
  | [], _ => rfl
  | (_, f) :: s, i => by rw [digF, digits]; dsimp only; rw [digF_eq d s, pwF_eq]; rfl

theorem pwF_cost : ∀ o, (pwF o).2 ≤ 4 * (RoadMixedCost.pl o + 1) ^ 3
  | .zero => by rw [pwF, pl_zero]; omega
  | .oadd a k b => by
    have ha := pwF_cost a
    have hb := pwF_cost b
    have hk := k.pos
    have hc : (copies (0 :: BOPath.Above.Words.rise 4 (pwF a).1) k.val).length = k * (1 + RoadMixedCost.pl a) := by
      rw [copies_length, List.length_cons, BOPath.Above.Words.rise_len, pwF_eq]; unfold RoadMixedCost.pl; ring
    have hy : (pwF b).1.length = RoadMixedCost.pl b := by rw [pwF_eq]; rfl
    rw [pwF, pl_oadd]; dsimp only
    rw [hc, hy]
    generalize RoadMixedCost.pl a = x at *
    generalize RoadMixedCost.pl b = y at *
    set z := (k : ℕ) * (1 + x) with hz
    have z1 : 1 + x ≤ z := by rw [hz]; exact Nat.le_mul_of_pos_left _ hk
    have z2 : (k : ℕ) ≤ z := by rw [hz]; exact Nat.le_mul_of_pos_right _ (by omega)
    have h1 : 4 * (x + 1) ^ 3 ≤ 4 * z ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    have h2 : ((k : ℕ) + 1) * (z + 1) ≤ (z + 1) * (z + 1) := Nat.mul_le_mul_right _ (by omega)
    have h3 : 1 ≤ z := by omega
    have e : 4 * (z + y + 1) ^ 3 = 4 * z ^ 3 + 4 * (y + 1) ^ 3 + 12 * z * z * (y + 1) + 12 * z * (y + 1) * (y + 1) := by ring
    have e1 : z * z ≤ z * z * (y + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have e2 : z ≤ z * z := Nat.le_mul_of_pos_left _ h3
    have e3 : (y + 1) * 1 ≤ (y + 1) * (z * (y + 1)) := Nat.mul_le_mul_left _ (Nat.mul_pos h3 (by omega))
    have e4 : 12 * z * z * (y + 1) = 12 * (z * z * (y + 1)) := by ring
    have e5 : 12 * z * (y + 1) * (y + 1) = 12 * ((y + 1) * (z * (y + 1))) := by ring
    have e6 : (z + 1) * (z + 1) = z * z + 2 * z + 1 := by ring
    rw [e, e4, e5]; omega

/-- Number of letters of a sum. -/
def letters (s : Cnf) : ℕ := (s.map fun x => 1 + RoadMixedCost.pl x.2.1).sum

theorem digits_len (d : ℕ) : ∀ (s : Cnf) (i : ℕ), (digits d i s).length = letters s
  | [], _ => rfl
  | (o, f) :: s, i => by
    rw [digits, plus, List.length_append, List.length_map, digits_len d s, digit, term, List.length_cons, List.length_map, letters, letters, List.map_cons, List.sum_cons]
    unfold RoadMixedCost.pl; dsimp only; omega

theorem digF_cost (d M : ℕ) : ∀ (s : Cnf) (i : ℕ), letters s ≤ M → (digF d i s).2 ≤ 1 + s.length * (4 * M ^ 3 + 4 * M + 1)
  | [], _, _ => by rw [digF]; omega
  | (o, f) :: s, i, h => by
    rw [letters, List.map_cons, List.sum_cons] at h
    change 1 + RoadMixedCost.pl f.1 + letters s ≤ M at h
    have a := digF_cost d M s (i + 1) (by omega)
    have b := (pwF_cost f.1).trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show RoadMixedCost.pl f.1 + 1 ≤ M by omega) 3))
    have l1 : (term d i (pwF f.1).1).length = 1 + RoadMixedCost.pl f.1 := by rw [term, List.length_cons, List.length_map, pwF_eq]; unfold RoadMixedCost.pl; omega
    have l2 : (digF d (i + 1) s).1.length = letters s := by rw [digF_eq, digits_len]
    rw [digF, List.length_cons, Nat.add_mul]; dsimp only; rw [l1, l2]; omega

/-! ## Printing -/

/-- The step after `n` more raises, with counter. -/
def raiseN (B : Pat) : ℕ → Pat × ℕ
  | 0 => (B, 1)
  | n + 1 => let r := raiseN (raiseBlock B 5) n; (r.1, B.length + 6 + r.2)

/-- The rows of a word, with counter; `kid i` are the rows of the child `i`, `L` the step at slot `o`. -/
def writeF (L : Pat) (o d : ℕ) (kid : ℕ → Pat) : List ℕ → List ℕ → Pat × ℕ
  | _, [] => ([], 1)
  | xs, i :: w =>
    let r := if i < d then liftAt o xs.sum (L ++ relabel (o - 3) (o - 4 + L.length) (kid i)) else [nodeRow (o + (xs.take (i - d)).sum) (o + xs.sum)]
    let t := writeF L o d kid (xs ++ [r.length]) w
    (r ++ t.1, 2 * r.length + xs.length + 1 + t.2)

mutual
/-- The rows of `realize i u` over the step `B` of stage `i`, with counter. -/
def printF (i : ℕ) (B : Pat) : Expr → Pat × ℕ
  | .seed => (factorRows, 5)
  | .move j a b s =>
    let r := raiseN B (j - i)
    let P := printF j r.1 a
    let Q := printF j r.1 b
    let ks := kidsF j r.1 s
    let K := ks.1.toArray
    let u := digF s.length 0 s
    let T := extendBase r.1
    let F := P.1 ++ baseStep T P.1 Q.1 (4 + P.1.length)
    let o := 4 + F.length
    let L := baseStep T P.1 Q.1 o
    let w := writeF L o s.length (fun i => K.getD i []) [] u.1
    (F ++ w.1, 1 + r.2 + P.2 + Q.2 + ks.2 + u.2 + 3 * (F.length + L.length) + s.length + w.2)
/-- The rows of all children. -/
def kidsF (i : ℕ) (B : Pat) : Cnf → List Pat × ℕ
  | [] => ([], 1)
  | (none, _) :: s => let r := kidsF i B s; (factorRows :: r.1, 6 + r.2)
  | (some u, _) :: s => let P := printF i B u; let r := kidsF i B s; (P.1 :: r.1, 1 + P.2 + r.2)
end

def Seg (B : Pat) : Prop := Product.Segment (extendBase B)

theorem seg_raise {B : Pat} (g : Seg B) : Agree (largeRows (extendBase B)) (extendBase (raiseBlock B 5)) ∧ Seg (raiseBlock B 5) := by
  have h : Product.Segment (largeRows (extendBase B)) := g.movePosition.cap
  have e : largeRows (extendBase B) 5 = raiseBlock B 5 := by rw [← nextBase_eq, nextBase, base_self]
  have a := stored h
  rw [e] at a
  exact ⟨a, a.segment h⟩

theorem raise_len (B : Pat) : (raiseBlock B 5).length = B.length + 6 := by
  have h : (largeRows (extendBase B) 5).length = _ := large_length (extendBase B) 5
  rw [base_self] at h
  rw [← h, ← nextBase_eq, nextBase, base_self]

theorem raiseN_facts (p : Mixed) : ∀ (n : ℕ) {B : Pat}, Seg B →
    Seg (raiseN B n).1 ∧ (raises p n).rows (extendBase B) = p.rows (extendBase (raiseN B n).1) ∧ (raiseN B n).1.length = B.length + 6 * n ∧
      (raiseN B n).2 ≤ 1 + n * (B.length + 6 * n)
  | 0, B, g => ⟨g, rfl, rfl, by rw [raiseN]; omega⟩
  | n + 1, B, g => by
    obtain ⟨a, h⟩ := seg_raise g
    obtain ⟨q1, q2, q3, q4⟩ := raiseN_facts p n h
    rw [raise_len] at q3 q4
    refine ⟨q1, ?_, by rw [raiseN]; dsimp only; rw [q3]; ring, ?_⟩
    · rw [raises, Mixed.rows, a.rows, q2]; rfl
    · rw [raiseN]; dsimp only
      have e : (n + 1) * (B.length + 6 * (n + 1)) = n * (B.length + 6 + 6 * n) + (B.length + 6 * (n + 1)) := by ring
      omega

theorem writeF_eq {T L : ℕ → Pat} {o d : ℕ} {kids : Fin d → Mixed} {kid : ℕ → Pat} (h : ∀ i : Fin d, kid i = (kids i).rows T) :
    ∀ (w xs : List ℕ), (writeF (L o) o d kid xs w).1 = stream T L o xs (events kids w)
  | [], _ => rfl
  | i :: w, xs => by
    rw [writeF, events, List.map_cons, stream]; dsimp only
    have e : (if i < d then liftAt o xs.sum (L o ++ relabel (o - 3) (o - 4 + (L o).length) (kid i)) else [nodeRow (o + (xs.take (i - d)).sum) (o + xs.sum)]) =
        line T L o xs (event kids i) := by
      unfold event
      split
      · next l => rw [h ⟨i, l⟩]; rfl
      · rfl
    rw [e, writeF_eq h w]; rfl

theorem writeF_cost (L : Pat) (o d : ℕ) (kid : ℕ → Pat) : ∀ (w xs : List ℕ),
    (writeF L o d kid xs w).2 ≤ 2 * (writeF L o d kid xs w).1.length + w.length * (xs.length + w.length + 1) + 1
  | [], _ => by rw [writeF]; simp
  | i :: w, xs => by
    rw [writeF]; dsimp only
    set r := if i < d then liftAt o xs.sum (L ++ relabel (o - 3) (o - 4 + L.length) (kid i)) else [nodeRow (o + (xs.take (i - d)).sum) (o + xs.sum)]
    have := writeF_cost L o d kid w (xs ++ [r.length])
    rw [List.length_append, List.length_singleton] at this
    rw [List.length_append, List.length_cons]
    have e : (w.length + 1) * (xs.length + (w.length + 1) + 1) = w.length * (xs.length + 1 + w.length + 1) + (xs.length + (w.length + 1) + 1) := by ring
    omega

theorem arr_getD (l : List Pat) (k : ℕ) : l.toArray.getD k [] = l.getD k [] := by
  by_cases h : k < l.length <;> simp [Array.getD, List.getD, h]

theorem print_facts (n : ℕ) :
    (∀ (u : Expr), u.wt < n → ∀ (i : ℕ) {B : Pat}, Seg B → (printF i B u).1 = (realize i u).rows (extendBase B)) ∧
    (∀ (s : Cnf), cnfWt s < n → ∀ (i : ℕ) {B : Pat}, Seg B → (kidsF i B s).1.length = s.length ∧ ∀ k, k < s.length → (kidsF i B s).1.getD k [] = (realizeKid i s k).rows (extendBase B)) := by
  induction n with
  | zero => exact ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    obtain ⟨p, q⟩ := ih
    constructor
    · intro u l i B g
      cases u with
      | seed => rfl
      | move j a b s =>
        rw [Expr.wt] at l
        obtain ⟨g', e, _, _⟩ := raiseN_facts (.move (realize j a) (realize j b) s.length (fun k => realizeKid j s k.val) (digits s.length 0 s)) (j - i) g
        rw [realize, e, printF, following_eq, Mixed.Parse.assemble]; dsimp only
        rw [p a (by omega) j g', p b (by omega) j g', digF_eq]
        obtain ⟨_, qk⟩ := q s (by omega) j g'
        rw [firstRows, slot_eq, slot_eq]
        congr 1
        exact writeF_eq (L := baseStep _ _ _) (fun k => by rw [← qk k k.isLt, arr_getD]) _ _
    · intro s l i B g
      match s, l with
      | [], _ => exact ⟨rfl, fun k h => absurd h (by simp)⟩
      | (none, f) :: s, l =>
        rw [cnfWt] at l
        obtain ⟨q1, q2⟩ := q s (by omega) i g
        rw [kidsF]; dsimp only
        refine ⟨by rw [List.length_cons, List.length_cons, q1], fun k h => ?_⟩
        cases k with
        | zero => rfl
        | succ k => rw [realizeKid, List.getD_cons_succ]; exact q2 k (by simpa using h)
      | (some u, f) :: s, l =>
        rw [cnfWt] at l
        obtain ⟨q1, q2⟩ := q s (by omega) i g
        rw [kidsF]; dsimp only
        refine ⟨by rw [List.length_cons, List.length_cons, q1], fun k h => ?_⟩
        cases k with
        | zero => rw [realizeKid, List.getD_cons_zero]; exact p u (by omega) i g
        | succ k => rw [realizeKid, List.getD_cons_succ]; exact q2 k (by simpa using h)

theorem printF_eq (u : Expr) (i : ℕ) {B : Pat} (g : Seg B) : (printF i B u).1 = (realize i u).rows (extendBase B) := (print_facts (u.wt + 1)).1 u (by omega) i g

theorem letters_le (c L : ℕ) (hL : 1 ≤ L) : ∀ s : Cnf, letters s ≤ eS c L s ∧ s.length ≤ eS c L s
  | [] => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | (none, e) :: s => by have := letters_le c L hL s; rw [eS]; simp only [letters, List.map_cons, List.sum_cons, List.length_cons] at *; omega
  | (some u, e) :: s => by have := letters_le c L hL s; rw [eS]; simp only [letters, List.map_cons, List.sum_cons, List.length_cons] at *; omega

/-- The rows of a printed expression. -/
theorem print_len {c i : ℕ} {B : Pat} {u : Expr} (g : Seg B) (h : Printable i u) (hB : B.length = c + 6 * i) : (printF i B u).1.length = el c u := by
  rw [printF_eq u i g, rows_len g, base_self, hB, rl_realize c u i h]

theorem print_cost (c M : ℕ) (n : ℕ) :
    (∀ (u : Expr), u.wt < n → ∀ (i : ℕ) {B : Pat}, Seg B → Printable i u → B.length = c + 6 * i → el c u ≤ M → (printF i B u).2 ≤ u.wt * (30 * M ^ 4)) ∧
    (∀ (s : Cnf), cnfWt s < n → ∀ (i L : ℕ) {B : Pat}, Seg B → PrintableSum i s → B.length = c + 6 * i → 5 ≤ M → eS c L s ≤ M → (kidsF i B s).2 ≤ 1 + cnfWt s * (30 * M ^ 4)) := by
  induction n with
  | zero => exact ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    obtain ⟨p, q⟩ := ih
    constructor
    · intro u l i B g pr hB hM
      have M5 : 5 ≤ M := (el_five c u).trans hM
      have p1 : 1 ≤ M := by omega
      have p2 : 5 * M ≤ M ^ 2 := by nlinarith
      have p3 : 5 * M ^ 2 ≤ M ^ 3 := by have := Nat.mul_le_mul_right (M ^ 2) M5; rwa [show M * M ^ 2 = M ^ 3 by ring] at this
      have p4 : 5 * M ^ 3 ≤ M ^ 4 := by have := Nat.mul_le_mul_right (M ^ 3) M5; rwa [show M * M ^ 3 = M ^ 4 by ring] at this
      cases u with
      | seed => rw [printF, Expr.wt]; omega
      | move j a b s =>
        have len := print_len g pr hB
        rw [printF] at len; dsimp only at len
        obtain ⟨hj, pa, pb, ps⟩ := pr
        rw [Expr.wt] at l
        obtain ⟨g', _, l3, l4⟩ := raiseN_facts .seed (j - i) g
        have hB' : (raiseN B (j - i)).1.length = c + 6 * j := by rw [l3]; omega
        have hM' := hM
        rw [el] at hM'
        have ca := p a (by omega) j g' pa hB' (by omega)
        have cb := p b (by omega) j g' pb hB' (by omega)
        have ck := q s (by omega) j (c + 6 * j + 4 + el c a + el c b) g' ps hB' M5 (by omega)
        have ll := letters_le c (c + 6 * j + 4 + el c a + el c b) (by omega) s
        have cd := digF_cost s.length M s 0 (by omega)
        have cd' : s.length * (4 * M ^ 3 + 4 * M + 1) ≤ M * (4 * M ^ 3 + 4 * M + 1) := Nat.mul_le_mul_right _ (by omega)
        have cd'' : M * (4 * M ^ 3 + 4 * M + 1) = 4 * M ^ 4 + 4 * M ^ 2 + M := by ring
        have cr : (j - i) * (B.length + 6 * (j - i)) ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
        have dl : (digF s.length 0 s).1.length ≤ M := by rw [digF_eq, digits_len]; omega
        rw [printF, Expr.wt]; dsimp only
        set P := printF j (raiseN B (j - i)).1 a
        set Q := printF j (raiseN B (j - i)).1 b
        set u := digF s.length 0 s
        set T := extendBase (raiseN B (j - i)).1
        set F := P.1 ++ baseStep T P.1 Q.1 (4 + P.1.length) with hF
        set K := (kidsF j (raiseN B (j - i)).1 s).1.toArray
        have cw := writeF_cost (baseStep T P.1 Q.1 (4 + F.length)) (4 + F.length) s.length (fun i => K.getD i []) u.1 []
        have cw' : u.1.length * (([] : List ℕ).length + u.1.length + 1) ≤ M * (M + 1) := by
          rw [List.length_nil, Nat.zero_add]; exact Nat.mul_le_mul dl (by omega)
        have e2 : M * (M + 1) = M ^ 2 + M := by ring
        have e3 : M * M = M ^ 2 := by ring
        rw [List.length_append] at len
        have lb : ∀ k, (baseStep T P.1 Q.1 k).length = (raiseN B (j - i)).1.length + (4 + P.1.length + Q.1.length) := by
          intro k
          simp [baseStep, inscribe, Product.attach, writeAt, placed, relabel, atBlock, extendBy, pairAt, arityPair, T, extendBase]
          omega
        have lF : F.length = P.1.length + ((raiseN B (j - i)).1.length + (4 + P.1.length + Q.1.length)) := by rw [hF, List.length_append, lb]
        rw [lb]
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
        omega
    · intro s l i L B g pr hB M5 hM
      match s, l, pr with
      | [], _, _ => rw [kidsF]; omega
      | (none, f) :: s, l, pr => exact pr.elim
      | (some u, f) :: s, l, pr =>
        rw [cnfWt] at l
        rw [eS] at hM
        obtain ⟨p1, p2⟩ := pr
        have a := p u (by omega) i g p1 hB (by omega)
        have b := q s (by omega) i L g p2 hB M5 (by omega)
        have : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ (by omega)
        rw [kidsF, cnfWt, Nat.add_mul, Nat.add_mul]; dsimp only; omega

/-! ## Change of the base step -/

theorem el_low (c : ℕ) (u : Expr) : el 0 u ≤ el c u := by
  induction u using el.induct (c := c) (motive_2 := fun L s => eS 0 L s ≤ eS c L s) with
  | case1 => rw [el, el]
  | case2 j a b s ha hb hs =>
    have := eS_mono 0 (show 0 + 6 * j + 4 + el 0 a + el 0 b ≤ c + 6 * j + 4 + el c a + el c b by omega) s
    rw [el, el]; omega
  | case3 => exact le_rfl
  | case4 L e t h => rw [eS, eS]; omega
  | case5 L u e t hu ht => rw [eS, eS]; omega

theorem el_scale (c : ℕ) (u : Expr) : el c u ≤ (c + 1) * el 0 u := by
  induction u using el.induct (c := 0) (motive_2 := fun L s => eS c ((c + 1) * L) s ≤ (c + 1) * eS 0 L s) with
  | case1 => rw [el, el]; omega
  | case2 j a b s ha hb hs =>
    have e : (c + 1) * (0 + 6 * j + 4 + el 0 a + el 0 b) = c * (6 * j) + 6 * j + 4 * c + 4 + (c + 1) * el 0 a + (c + 1) * el 0 b := by ring
    have := eS_mono c (show c + 6 * j + 4 + el c a + el c b ≤ (c + 1) * (0 + 6 * j + 4 + el 0 a + el 0 b) by omega) s
    rw [el, el, Nat.mul_add, Nat.mul_add]; omega
  | case3 => exact Nat.zero_le _
  | case4 L e t h =>
    have : RoadMixedCost.pl e.1 ≤ (c + 1) * RoadMixedCost.pl e.1 := Nat.le_mul_of_pos_left _ (by omega)
    rw [eS, eS, Nat.mul_add, Nat.mul_add]; omega
  | case5 L u e t hu ht =>
    have : RoadMixedCost.pl e.1 ≤ (c + 1) * RoadMixedCost.pl e.1 := Nat.le_mul_of_pos_left _ (by omega)
    rw [eS, eS, Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega

/-! ## The whole programs -/

/-- From a tape over the base step `B` to the canonical tape over `D`, with counter. -/
def rewriteFast (B D U : Pat) : Option Pat × ℕ :=
  match decodeFast B U with
  | (none, n) => (none, n)
  | (some p, n) =>
    let e := exprF p 0
    let t := tidyF e.1
    let r := printF 0 D t.1
    (some (stem ++ r.1), n + e.2 + t.2 + r.2 + 3)

/-- Comparison of the tape `U` over `B` with the tape `V` over `D`, with counter. -/
def compareFast (B D U V : Pat) : Option Ordering × ℕ :=
  match decodeFast B U with
  | (none, n) => (none, n)
  | (some p, n) =>
    match decodeFast D V with
    | (none, m) => (none, n + m)
    | (some q, m) =>
      let u := exprF p 0
      let v := exprF q 0
      (some (cmpExpr u.1 v.1), n + m + u.2 + v.2 + chE u.1 v.1)

variable {B D U V : Pat}

/-- **The fast program computes the library's canonical tape**, for every input `U`. -/
theorem rewriteFast_eq (g : Base (extendBase B)) (h : Seg D) (U : Pat) : (rewriteFast B D U).1 = rewriteTape B D U := by
  unfold rewriteFast rewriteTape
  rw [← decodeFast_eq g U]
  rcases decodeFast B U with ⟨_ | p, n⟩
  · rfl
  · dsimp only
    rw [tidyF_eq, exprF_eq, printF_eq _ 0 h]; rfl

/-- **The fast program computes the library's comparison**, for all inputs `U`, `V`. -/
theorem compareFast_eq (g : Base (extendBase B)) (h : Base (extendBase D)) (U V : Pat) : (compareFast B D U V).1 = compareTapes B D U V := by
  unfold compareFast compareTapes
  rw [← decodeFast_eq g U, ← decodeFast_eq h V]
  rcases decodeFast B U with ⟨_ | p, n⟩
  · rfl
  · rcases decodeFast D V with ⟨_ | q, m⟩
    · rfl
    · dsimp only
      rw [exprF_eq, exprF_eq]; rfl

theorem accepted_facts (g : Base (extendBase B)) {p : Mixed} (h : Mixed.Parse.decode B U = some p) :
    p.legal ∧ el B.length (p.toExpr 0) ≤ U.length ∧ (exprF p 0).2 ≤ 1400 * U.length ^ 6 := by
  have h' : Mixed.Parse.decode (extendBase B 5) U = some p := by rw [base_self]; exact h
  obtain ⟨l, e⟩ := decoded g.segm h'
  refine ⟨l, ?_, exprF_cost g h⟩
  have a := el_expr B.length l 0
  have b := rows_len g.segm p
  rw [base_self] at b
  rw [Nat.mul_zero, Nat.add_zero, ← b] at a
  rw [← e, Mixed.tape, List.length_append]; omega

theorem half_pow (l b : ℕ) : 1400 * l ^ 6 ≤ 22 * (2 * l + b + 20) ^ 6 := by
  have h := Nat.pow_le_pow_left (show 2 * l ≤ 2 * l + b + 20 by omega) 6
  have e : (2 * l) ^ 6 = 64 * l ^ 6 := by ring
  omega

/-- **The canonical tape in polynomial time.** -/
theorem rewriteFast_cost (g : Base (extendBase B)) (h : Seg D) (U : Pat) :
    (rewriteFast B D U).2 ≤ 43 * (2 * U.length + B.length + 20) ^ 6 + 30 * ((D.length + 1) * U.length) ^ 5 := by
  have c0 := decodeFast_cost g U
  have e0 := decodeFast_eq g U
  unfold rewriteFast
  rcases hd : decodeFast B U with ⟨_ | p, n⟩
  · rw [hd] at c0; dsimp only at c0 ⊢; omega
  · rw [hd] at c0 e0; dsimp only at c0 e0 ⊢
    obtain ⟨l, c1, c2⟩ := accepted_facts g e0.symm
    have c3 := half_pow U.length B.length
    set M := U.length with hM
    set W := 2 * M + B.length + 20 with hW
    have M5 : 5 ≤ M := (el_five _ _).trans c1
    -- tidying
    have t1 := tidyF_nodes B.length M (p.toExpr 0) c1
    have w1 : (p.toExpr 0).wt ≤ M := (wt_le B.length _).trans c1
    have t2 : (2 * M * M + M + M + 1) * (2 * (M + M) + 3) ≤ 15 * M ^ 3 := by
      have q : (2 * M * M + M + M + 1) * (2 * (M + M) + 3) ≤ (3 * M ^ 2) * (5 * M) := Nat.mul_le_mul (by nlinarith) (by omega)
      have q' : (3 * M ^ 2) * (5 * M) = 15 * M ^ 3 := by ring
      omega
    have t3 : (tidyF (p.toExpr 0)).2 ≤ 32 * M ^ 4 := by
      refine t1.trans ((Nat.mul_le_mul w1 (show _ ≤ 32 * M ^ 3 by have := Nat.one_le_pow 3 M (by omega); omega)).trans (le_of_eq (by ring)))
    have t4 : 32 * M ^ 4 + 3 ≤ W ^ 6 := by
      have a := Nat.pow_le_pow_left (show 2 * M ≤ W by omega) 6
      have b : (2 * M) ^ 6 = 64 * (M ^ 2 * M ^ 4) := by ring
      have d : 1 * M ^ 4 ≤ M ^ 2 * M ^ 4 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
      have f := Nat.one_le_pow 4 M (by omega)
      omega
    -- printing
    have f1 : el D.length (tidy (p.toExpr 0)) ≤ (D.length + 1) * M :=
      (el_scale _ _).trans (Nat.mul_le_mul_left _ ((el_low B.length _).trans ((el_tidy _ _).trans c1)))
    have pr : Printable 0 (tidy (p.toExpr 0)) := form_printable l
    have f2 := (print_cost D.length ((D.length + 1) * M) ((tidy (p.toExpr 0)).wt + 1)).1 _ (by omega) 0 h pr rfl f1
    have f3 := f2.trans (Nat.mul_le_mul_right _ ((wt_le D.length _).trans f1))
    have f4 : (D.length + 1) * M * (30 * ((D.length + 1) * M) ^ 4) = 30 * ((D.length + 1) * M) ^ 5 := by ring
    rw [tidyF_eq, exprF_eq]
    omega

/-- **Comparison of two tapes in polynomial time.** -/
theorem compareFast_cost (g : Base (extendBase B)) (h : Base (extendBase D)) (U V : Pat) :
    (compareFast B D U V).2 ≤ 85 * (2 * (U.length + V.length) + B.length + D.length + 20) ^ 6 := by
  have c0 := decodeFast_cost g U
  have e0 := decodeFast_eq g U
  have d0 := decodeFast_cost h V
  have i0 := decodeFast_eq h V
  set S := 2 * (U.length + V.length) + B.length + D.length + 20 with hS
  have w1 := Nat.pow_le_pow_left (show 2 * U.length + B.length + 20 ≤ S by omega) 6
  have w2 := Nat.pow_le_pow_left (show 2 * V.length + D.length + 20 ≤ S by omega) 6
  unfold compareFast
  rcases hd : decodeFast B U with ⟨_ | p, n⟩
  · rw [hd] at c0; dsimp only at c0 ⊢; omega
  · rw [hd] at c0 e0; dsimp only at c0 e0 ⊢
    rcases hd' : decodeFast D V with ⟨_ | q, m⟩
    · rw [hd'] at d0; dsimp only at d0 ⊢; omega
    · rw [hd'] at d0 i0; dsimp only at d0 i0 ⊢
      obtain ⟨_, c1, c2⟩ := accepted_facts g e0.symm
      obtain ⟨_, d1, d2⟩ := accepted_facts h i0.symm
      have c3 := half_pow U.length B.length
      have d3 := half_pow V.length D.length
      have a1 := (wt_le _ _).trans c1
      have a2 := (wt_le _ _).trans d1
      have b1 := (esz_le _ _).trans c1
      have b2 := (esz_le _ _).trans d1
      have k : chE (p.toExpr 0) (q.toExpr 0) ≤ S ^ 6 := by
        have k1 : 2 * (p.toExpr 0).wt * (q.toExpr 0).wt + (p.toExpr 0).wt + (q.toExpr 0).wt + 1 ≤ S * S := by
          have z := Nat.mul_le_mul (Nat.mul_le_mul_left 2 a1) a2
          have z' : S * S = S * S := rfl
          have y : 2 * U.length * V.length + U.length + V.length + 1 ≤ S * S := by nlinarith
          omega
        have k2 : 2 * (esz (p.toExpr 0) + esz (q.toExpr 0)) + 3 ≤ S := by omega
        calc chE (p.toExpr 0) (q.toExpr 0) ≤ S * S * S := Nat.mul_le_mul k1 k2
          _ = S ^ 3 := by ring
          _ ≤ S ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
      rw [exprF_eq, exprF_eq]
      omega

/-! ## The epsilon step -/

def canonQi (U : Pat) : Option Pat := (rewriteFast (epsStep 5) (epsStep 5) U).1
def cmpQi (U V : Pat) : Option Ordering := (compareFast (epsStep 5) (epsStep 5) U V).1

theorem canonQi_eq (U : Pat) : canonQi U = rewriteTape (epsStep 5) (epsStep 5) U := rewriteFast_eq (base_ext eps_base) (base_ext eps_base).segm U
theorem cmpQi_eq (U V : Pat) : cmpQi U V = compareQi U V := compareFast_eq (base_ext eps_base) (base_ext eps_base) U V

/-- Over the epsilon step: at most `54 * (2 * ℓ + 22) ^ 6` steps for the canonical tape. -/
theorem canonQi_cost (U : Pat) : (rewriteFast (epsStep 5) (epsStep 5) U).2 ≤ 54 * (2 * U.length + 22) ^ 6 := by
  have h := rewriteFast_cost (base_ext eps_base) (base_ext eps_base).segm U
  have l : (epsStep 5).length = 2 := by decide
  rw [l] at h
  refine h.trans ?_
  rw [show 2 * U.length + 2 + 20 = 2 * U.length + 22 by ring, show (2 + 1) * U.length = 3 * U.length by ring]
  set W := 2 * U.length + 22
  have a := Nat.pow_le_pow_left (show 2 * U.length ≤ W by omega) 5
  have b : (3 * U.length) ^ 5 = 243 * U.length ^ 5 := by ring
  have b' : (2 * U.length) ^ 5 = 32 * U.length ^ 5 := by ring
  have c : 22 * W ^ 5 ≤ W * W ^ 5 := Nat.mul_le_mul_right _ (by omega)
  have d : W * W ^ 5 = W ^ 6 := by ring
  have e : 30 * (3 * U.length) ^ 5 ≤ 11 * (22 * W ^ 5) := by rw [b]; omega
  omega

theorem cmpQi_cost (U V : Pat) : (compareFast (epsStep 5) (epsStep 5) U V).2 ≤ 85 * (2 * (U.length + V.length) + 24) ^ 6 := by
  have h := compareFast_cost (base_ext eps_base) (base_ext eps_base) U V
  have l : (epsStep 5).length = 2 := by decide
  rw [l] at h
  exact h

end LogicUnity.CrossRepo.RoadMixedFast
