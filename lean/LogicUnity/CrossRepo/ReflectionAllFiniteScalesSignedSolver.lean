import LogicUnity.CrossRepo.ReflectionAllFiniteScales

/-! # Exact Executable Signed Least-Chart Solver for All Finite Scales Below `C = ω^(ω²)`

Generalizes `ReflectionSignedForestSolver` and `ReflectionSignedForestComplete` from the
two-scale cutoff `ω^(ω·3)` (nesting depth ≤ 2) to the entire all-finite-scales native region
below `AllFiniteScales.limit = ω^(ω²)` of arbitrary unbounded nesting depth.

Main theorems (all unconditional, zero `sorry`, zero `native_decide`, standard axioms only):
1. `pair_laminar`, `pair_scale_lt_of_nested`, `pair_high_ne_low`: all-finite-scale laminarity,
   strict scale descent on nested pairs, and endpoint-disjointness for `PairAtSomeScale`.
2. `ScaleCoord`: exact executable finite-scale coordinates (finite sums of `width h * c_h`
   plus finite offset `fin`), with `toOrdinal_lt_limit`, `nextLowCoord_toOrdinal`, and
   `nextHighCoord_toOrdinal` matching `LeastSelectors.head/roof (width h)` exactly.
3. `NTree` & `allocForest`: unbounded-depth ordered pair-forests and greedy multi-scale
   allocator, with `alloc_strictMono`, `alloc_lt_limit`, and `alloc_pair_iff`.
4. `solve_sound` & `solve_least`: every accepted solution is strictly increasing, `< ω^(ω²)`,
   satisfies all positive and negative native literals, and is pointwise `≤` every native chart
   below `ω^(ω²)` satisfying the same literals.
5. `solve_none_iff`: rejection completeness (`solve ls = none ↔ ¬ ∃ C : ChartLtLimit n, Satisfies C.points ls`).
-/

namespace LogicUnity.CrossRepo.ReflectionAllFiniteScalesSignedSolver

open Ordinal Order
open LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion
open FiniteScaleGeometry AllFiniteScales
open LeastSelectors (head roof head_after roof_after_head below_limit_boundary)

abbrev O := Ordinal.{0}

/-! ## 1. All-finite-scale pair geometry (`PairAtSomeScale`) -/

private theorem two_pos : (0 : O) < 2 := by
  exact_mod_cast (show (0 : ℕ) < 2 by decide)

private theorem odd_pos (i : O) : (0 : O) < 2 * i + 1 :=
  zero_le.trans_lt (lt_add_of_pos_right _ one_pos)

private theorem even_succ_pos (i : O) : (0 : O) < 2 * i + 2 :=
  zero_le.trans_lt (lt_add_of_pos_right _ two_pos)

theorem low_pos (h : ℕ) (i : O) : 0 < low h i :=
  mul_pos (width_pos h) (odd_pos i)

theorem high_pos (h : ℕ) (i : O) : 0 < high h i :=
  (low_pos h i).trans (low_lt_high h i)

theorem low_isLimit (h : ℕ) (i : O) : IsSuccLimit (low h i) :=
  isSuccLimit_mul_left (width_limit h) (odd_pos i)

theorem high_isLimit (h : ℕ) (i : O) : IsSuccLimit (high h i) :=
  isSuccLimit_mul_left (width_limit h) (even_succ_pos i)

theorem pair_lt {a c : O} (p : PairAtSomeScale a c) : a < c := by
  rcases p with ⟨h, i, rfl, rfl⟩
  exact low_lt_high h i

theorem pair_laminar {a c b d : O} (p : PairAtSomeScale a c) (q : PairAtSomeScale b d) :
    (a = b ∧ c = d) ∨ c < b ∨ d < a ∨ (a < b ∧ d < c) ∨ (b < a ∧ c < d) := by
  rcases p with ⟨h, i, rfl, rfl⟩
  rcases q with ⟨k, j, rfl, rfl⟩
  rcases lt_trichotomy h k with hk | rfl | kh
  · rcases cross_scale hk i j with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
  · rcases lt_trichotomy i j with ij | rfl | ji
    · exact Or.inr (Or.inl (separated ij))
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl (separated ji)))
  · rcases cross_scale kh j i with h1 | h2 | h3
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))

theorem pair_head_unique {a c d : O} (p : PairAtSomeScale a c) (q : PairAtSomeScale a d) :
    c = d := by
  rcases pair_laminar p q with ⟨_, eq⟩ | h1 | h2 | ⟨h3, _⟩ | ⟨h4, _⟩
  · exact eq
  · exact ((pair_lt p).trans h1).false.elim
  · exact ((pair_lt q).trans h2).false.elim
  · exact (lt_irrefl _ h3).elim
  · exact (lt_irrefl _ h4).elim

theorem pair_roof_unique {a b c : O} (p : PairAtSomeScale a c) (q : PairAtSomeScale b c) :
    a = b := by
  rcases pair_laminar p q with ⟨eq, _⟩ | h1 | h2 | ⟨_, h3⟩ | ⟨_, h4⟩
  · exact eq
  · exact (h1.trans (pair_lt q)).false.elim
  · exact (h2.trans (pair_lt p)).false.elim
  · exact (lt_irrefl _ h3).elim
  · exact (lt_irrefl _ h4).elim

theorem pair_high_ne_low {a b c : O} (p : PairAtSomeScale a b) (q : PairAtSomeScale b c) :
    False := by
  rcases pair_laminar p q with ⟨eq, _⟩ | h1 | h2 | ⟨_, h3⟩ | ⟨h4, _⟩
  · exact (lt_irrefl _ (eq ▸ pair_lt p))
  · exact lt_irrefl _ h1
  · exact ((pair_lt q).trans h2).trans (pair_lt p) |>.false
  · exact (lt_irrefl _ ((pair_lt q).trans h3))
  · exact (lt_irrefl _ (h4.trans (pair_lt p)))

theorem pair_scale_lt_of_nested {h k : ℕ} {i j : O}
    (h1 : low h i < low k j) (h2 : high k j < high h i) : k < h := by
  rcases lt_trichotomy k h with kh | rfl | hk
  · exact kh
  · rcases lt_trichotomy i j with ij | rfl | ji
    · exact ((separated ij).trans (low_lt_high k j) |>.trans h2).false.elim
    · exact (lt_irrefl _ h1).elim
    · exact (h1.trans ((low_lt_high k j).trans (separated ji))).false.elim
  · rcases cross_scale hk i j with c1 | c2 | ⟨c3, _⟩
    · exact (c1.trans ((low_lt_high k j).trans h2)).false.elim
    · exact (h1.trans ((low_lt_high k j).trans c2)).false.elim
    · exact (h1.trans c3).false.elim

theorem pair_not_zero {a c : O} (p : PairAtSomeScale a c) : a ≠ 0 ∧ c ≠ 0 := by
  rcases p with ⟨h, i, rfl, rfl⟩
  exact ⟨(low_pos h i).ne', (high_pos h i).ne'⟩

theorem pair_not_succ {a c x : O} (p : PairAtSomeScale a c) : a ≠ x + 1 ∧ c ≠ x + 1 := by
  rcases p with ⟨h, i, rfl, rfl⟩
  constructor
  · intro eq
    have hlt := (low_isLimit h i).isSuccPrelimit.succ_lt (eq ▸ lt_add_one x)
    rw [succ_eq_add_one, eq] at hlt
    exact lt_irrefl _ hlt
  · intro eq
    have hlt := (high_isLimit h i).isSuccPrelimit.succ_lt (eq ▸ lt_add_one x)
    rw [succ_eq_add_one, eq] at hlt
    exact lt_irrefl _ hlt

/-! ## 2. Executable finite-scale coordinates (`ScaleCoord`) -/

/-- Exact finite-scale coordinate: `scales[h]?` is the `ℕ` coefficient of `width h = ω^(ω*(h+1))`,
and `fin` is the finite `+1` offset. -/
structure ScaleCoord where
  scales : List ℕ
  fin : ℕ
  deriving DecidableEq, Repr

namespace ScaleCoord

def zero : ScaleCoord := ⟨[], 0⟩

def succ (x : ScaleCoord) : ScaleCoord := ⟨x.scales, x.fin + 1⟩

def nextOdd (c : ℕ) : ℕ := if c % 2 = 0 then c + 1 else c + 2

def coeffAt : ℕ → List ℕ → ℕ
  | _, [] => 0
  | 0, c :: _ => c
  | k + 1, _ :: xs => coeffAt k xs

def dropBelow : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, _ :: xs => dropBelow k xs

def atScale (h c : ℕ) (hi : List ℕ) : List ℕ :=
  List.replicate h 0 ++ c :: hi

def nextLow (h : ℕ) (x : ScaleCoord) : ScaleCoord :=
  ⟨atScale h (nextOdd (coeffAt h x.scales)) (dropBelow (h + 1) x.scales), 0⟩

def nextHigh (h : ℕ) (x : ScaleCoord) : ScaleCoord :=
  ⟨atScale h (nextOdd (coeffAt h x.scales) + 1) (dropBelow (h + 1) x.scales), 0⟩

noncomputable def evalScales : ℕ → List ℕ → O
  | _, [] => 0
  | h, c :: rest => evalScales (h + 1) rest + width h * (c : O)

noncomputable def toOrdinal (x : ScaleCoord) : O :=
  evalScales 0 x.scales + (x.fin : O)

@[simp] theorem toOrdinal_zero : zero.toOrdinal = 0 := by
  simp [zero, toOrdinal, evalScales]

theorem toOrdinal_succ (x : ScaleCoord) : x.succ.toOrdinal = x.toOrdinal + 1 := by
  simp [succ, toOrdinal, Nat.cast_add, add_assoc]

theorem width_eq_opow (h : ℕ) : width h = ω ^ (ω * ((h + 1 : ℕ) : O)) := by
  unfold width
  change (ω ^ (ω : O)) ^ ((h + 1 : ℕ) : O) = _
  rw [← opow_mul]

theorem width_principal_add (h : ℕ) {a b : O} (ha : a < width h) (hb : b < width h) :
    a + b < width h := by
  rw [width_eq_opow] at ha hb ⊢
  exact isPrincipal_add_omega0_opow _ ha hb

theorem nat_lt_width (h n : ℕ) : (n : O) < width h := by
  have h1 : (n : O) < ω := natCast_lt_omega0 n
  have h2 : (ω : O) ≤ width h := by
    rw [width_eq_opow]
    calc (ω : O) = ω ^ (1 : O) := (opow_one ω).symm
      _ ≤ ω ^ (ω * ((h + 1 : ℕ) : O)) :=
        opow_le_opow_right omega0_pos
          (one_le_iff_pos.mpr (mul_pos omega0_pos (by exact_mod_cast Nat.succ_pos h)))
  exact h1.trans_le h2

theorem width_mul_nat_lt {j h : ℕ} (jh : j < h) (c : ℕ) : width j * (c : O) < width h := by
  obtain ⟨d, hd⟩ := width_factor jh
  rw [hd]
  exact (isNormal_mul_right (width_pos j)).strictMono (nat_lt_width d c)

theorem two_mul_width (d : ℕ) : (2 : O) * width d = width d := by
  have h1 : width d = WaveGeometry.ρ * WaveGeometry.ρ ^ (d : O) := by
    unfold width
    have hd : ((d + 1 : ℕ) : O) = 1 + (d : O) := by exact_mod_cast (show d + 1 = 1 + d by omega)
    change WaveGeometry.ρ ^ ((d + 1 : ℕ) : O) = _
    rw [hd, opow_add, opow_one]
  rw [h1, ← mul_assoc, WaveGeometry.two_mul_rho]

noncomputable def hiQuot : ℕ → List ℕ → O
  | _, [] => 0
  | d, c :: rest => hiQuot (d + 1) rest + width d * (c : O)

theorem evalScales_hi_eq (h d : ℕ) (xs : List ℕ) :
    evalScales (h + 1 + d) xs = width h * (2 * hiQuot d xs) := by
  induction xs generalizing d with
  | nil => simp [evalScales, hiQuot]
  | cons c rest ih =>
    simp only [evalScales, hiQuot]
    have hstep : h + 1 + d + 1 = h + 1 + (d + 1) := by omega
    rw [hstep, ih (d + 1)]
    have hprod : width (h + 1 + d) = width h * width d := by
      have : h + 1 + d = h + d + 1 := by omega
      rw [this, width_product]
    rw [hprod, mul_assoc, ← mul_add, mul_add (2 : O), ← mul_assoc (2 : O), two_mul_width d]

theorem evalScales_atScale_aux (k h c : ℕ) (hi : List ℕ) :
    evalScales k (List.replicate h 0 ++ c :: hi) =
      evalScales (k + h + 1) hi + width (k + h) * (c : O) := by
  induction h generalizing k with
  | zero => simp [evalScales]
  | succ h ih =>
    simp only [List.replicate_succ, List.cons_append, evalScales, Nat.cast_zero, mul_zero, add_zero]
    rw [ih (k + 1)]
    have e1 : k + 1 + h + 1 = k + (h + 1) + 1 := by omega
    have e2 : k + 1 + h = k + (h + 1) := by omega
    rw [e1, e2]

theorem evalScales_atScale (h c : ℕ) (hi : List ℕ) :
    evalScales 0 (atScale h c hi) = evalScales (h + 1) hi + width h * (c : O) := by
  simpa [atScale] using evalScales_atScale_aux 0 h c hi

theorem evalScales_split (k h : ℕ) (xs : List ℕ) :
    ∃ r < width (k + h),
      evalScales k xs =
        evalScales (k + h + 1) (dropBelow (h + 1) xs) +
          width (k + h) * (coeffAt h xs : O) + r := by
  induction h generalizing k xs with
  | zero =>
    cases xs with
    | nil =>
      refine ⟨0, width_pos k, ?_⟩
      simp [evalScales, dropBelow, coeffAt]
    | cons c rest =>
      refine ⟨0, width_pos k, ?_⟩
      simp [evalScales, dropBelow, coeffAt]
  | succ h ih =>
    cases xs with
    | nil =>
      refine ⟨0, width_pos (k + (h + 1)), ?_⟩
      simp [evalScales, dropBelow, coeffAt]
    | cons c rest =>
      obtain ⟨r, hr, heq⟩ := ih (k + 1) rest
      have e1 : k + 1 + h = k + (h + 1) := by omega
      rw [e1] at hr heq
      have hterm : width k * (c : O) < width (k + (h + 1)) :=
        width_mul_nat_lt (by omega) c
      refine ⟨r + width k * (c : O), width_principal_add _ hr hterm, ?_⟩
      simp only [evalScales, dropBelow, coeffAt]
      rw [heq, add_assoc]

theorem toOrdinal_split (h : ℕ) (x : ScaleCoord) :
    ∃ r < width h,
      x.toOrdinal =
        width h * (2 * hiQuot 0 (dropBelow (h + 1) x.scales) + (coeffAt h x.scales : O)) + r := by
  obtain ⟨r, hr, heq⟩ := evalScales_split 0 h x.scales
  simp only [zero_add] at hr heq
  refine ⟨r + (x.fin : O), width_principal_add h hr (nat_lt_width h x.fin), ?_⟩
  rw [toOrdinal, heq, add_assoc]
  have hhi := evalScales_hi_eq h 0 (dropBelow (h + 1) x.scales)
  simp only [add_zero] at hhi
  rw [hhi, ← mul_add]

theorem toOrdinal_lt_width_len (k : ℕ) (xs : List ℕ) :
    evalScales k xs < width (k + xs.length) := by
  induction xs generalizing k with
  | nil => simp [evalScales, width_pos]
  | cons c rest ih =>
    simp only [evalScales, List.length_cons]
    have h1 : evalScales (k + 1) rest < width (k + (rest.length + 1)) := by
      have := ih (k + 1)
      have e : k + 1 + rest.length = k + (rest.length + 1) := by omega
      rwa [e] at this
    have h2 : width k * (c : O) < width (k + (rest.length + 1)) :=
      width_mul_nat_lt (by omega) c
    exact width_principal_add _ h1 h2

theorem toOrdinal_lt_limit (x : ScaleCoord) : x.toOrdinal < AllFiniteScales.limit := by
  have h1 : evalScales 0 x.scales < width x.scales.length := by
    simpa using toOrdinal_lt_width_len 0 x.scales
  have h2 : (x.fin : O) < width x.scales.length := nat_lt_width _ _
  exact (width_principal_add _ h1 h2).trans (width_lt_limit _)

private theorem div_mod_two_nextOdd (L : O) (c : ℕ) :
    2 * ((2 * L + (c : O)) / 2 + if (2 * L + (c : O)) % 2 = 0 then 0 else 1) + 1 =
      2 * L + (nextOdd c : O) := by
  have h2 : (2 : O) ≠ 0 := two_pos.ne'
  by_cases hev : c % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, c = 2 * m := ⟨c / 2, by omega⟩
    have hq : 2 * L + ((2 * m : ℕ) : O) = 2 * (L + (m : O)) := by
      push_cast; rw [mul_add]
    have hdiv : 2 * (L + (m : O)) / 2 = L + (m : O) := by
      have := mul_add_div (L + (m : O)) h2 (0 : O)
      rw [add_zero, Ordinal.zero_div, add_zero] at this
      exact this
    rw [hq, hdiv, mul_mod, if_pos rfl, add_zero]
    have hnext : nextOdd (2 * m) = 2 * m + 1 := by simp [nextOdd, hev]
    rw [hnext]; push_cast; rw [mul_add, add_assoc]
  · obtain ⟨m, rfl⟩ : ∃ m, c = 2 * m + 1 := ⟨c / 2, by omega⟩
    have hq : 2 * L + ((2 * m + 1 : ℕ) : O) = 2 * (L + (m : O)) + 1 := by
      push_cast; rw [mul_add, add_assoc]
    have h1lt2 : (1 : O) < 2 := by exact_mod_cast (show (1 : ℕ) < 2 by decide)
    rw [hq, mul_add_div _ h2, div_eq_zero_of_lt h1lt2, add_zero,
      mul_add_mod_self, mod_eq_of_lt h1lt2, if_neg one_ne_zero]
    have hnext : nextOdd (2 * m + 1) = 2 * m + 3 := by
      simp [nextOdd]
    rw [hnext]
    push_cast
    rw [mul_add, mul_add, mul_one, add_assoc, add_assoc]
    norm_num

theorem nextLow_toOrdinal (h : ℕ) (x : ScaleCoord) :
    (nextLow h x).toOrdinal = head (width h) x.toOrdinal := by
  obtain ⟨r, hr, hx⟩ := toOrdinal_split h x
  let L := hiQuot 0 (dropBelow (h + 1) x.scales)
  let c := coeffAt h x.scales
  have hdiv : x.toOrdinal / width h = 2 * L + (c : O) := by
    rw [hx, mul_add_div _ (width_pos h).ne', div_eq_zero_of_lt hr, add_zero]
  change (nextLow h x).toOrdinal = width h * (2 * LeastSelectors.slot (width h) x.toOrdinal + 1)
  unfold LeastSelectors.slot
  rw [hdiv, div_mod_two_nextOdd L c]
  unfold nextLow toOrdinal
  rw [Nat.cast_zero, add_zero, evalScales_atScale]
  have hhi := evalScales_hi_eq h 0 (dropBelow (h + 1) x.scales)
  simp only [add_zero] at hhi
  rw [hhi, ← mul_add]

theorem nextHigh_toOrdinal (h : ℕ) (x : ScaleCoord) :
    (nextHigh h x).toOrdinal = roof (width h) x.toOrdinal := by
  have hlow := nextLow_toOrdinal h x
  unfold nextLow toOrdinal head at hlow
  rw [Nat.cast_zero, add_zero, evalScales_atScale] at hlow
  have hhi := evalScales_hi_eq h 0 (dropBelow (h + 1) x.scales)
  simp only [add_zero] at hhi
  rw [hhi, ← mul_add] at hlow
  have heq : 2 * hiQuot 0 (dropBelow (h + 1) x.scales) + (nextOdd (coeffAt h x.scales) : O) =
      2 * LeastSelectors.slot (width h) x.toOrdinal + 1 :=
    (isNormal_mul_right (width_pos h)).strictMono.injective hlow
  unfold nextHigh toOrdinal roof
  rw [Nat.cast_zero, add_zero, evalScales_atScale, hhi, ← mul_add,
    Nat.cast_add, Nat.cast_one, ← add_assoc, heq, add_assoc, show (1 : O) + 1 = 2 by norm_num]
  rfl

theorem nextLow_nextHigh_pair (h : ℕ) (x : ScaleCoord) :
    PairAtSomeScale (nextLow h x).toOrdinal (nextHigh h x).toOrdinal := by
  refine ⟨h, LeastSelectors.slot (width h) x.toOrdinal, ?_, ?_⟩
  · exact nextLow_toOrdinal h x
  · exact nextHigh_toOrdinal h x

theorem nextLow_toOrdinal_eq_low (h : ℕ) (x : ScaleCoord) :
    (nextLow h x).toOrdinal = low h (LeastSelectors.slot (width h) x.toOrdinal) :=
  nextLow_toOrdinal h x

theorem nextHigh_toOrdinal_eq_high (h : ℕ) (x : ScaleCoord) :
    (nextHigh h x).toOrdinal = high h (LeastSelectors.slot (width h) x.toOrdinal) :=
  nextHigh_toOrdinal h x

end ScaleCoord

/-! ## 3. Unbounded-depth ordered pair-forests (`NTree`) and greedy multi-scale allocator -/

inductive NTree where
  | free : NTree
  | pair : List NTree → NTree
  deriving Repr

mutual
  def treeSize : NTree → ℕ
    | .free => 1
    | .pair inner => 2 + forestSize inner

  def forestSize : List NTree → ℕ
    | [] => 0
    | t :: ts => treeSize t + forestSize ts
end

mutual
  def treeDepth : NTree → ℕ
    | .free => 0
    | .pair inner => 1 + forestDepth inner

  def forestDepth : List NTree → ℕ
    | [] => 0
    | t :: ts => max (treeDepth t) (forestDepth ts)
end

mutual
  def treePairs (off : ℕ) : NTree → List (ℕ × ℕ)
    | .free => []
    | .pair inner => (off, off + 1 + forestSize inner) :: forestPairs (off + 1) inner

  def forestPairs (off : ℕ) : List NTree → List (ℕ × ℕ)
    | [] => []
    | t :: ts => treePairs off t ++ forestPairs (off + treeSize t) ts
end

structure Pack where
  pts : List ScaleCoord
  pairs : List (ScaleCoord × ScaleCoord)
  deriving DecidableEq, Repr

mutual
  def allocTree (cursor : Option ScaleCoord) : NTree → Pack × Option ScaleCoord
    | .free =>
      let p := match cursor with | none => ScaleCoord.zero | some c => c.succ
      (⟨[p], []⟩, some p)
    | .pair inner =>
      let base := cursor.getD ScaleCoord.zero
      let h := forestDepth inner
      let a := ScaleCoord.nextLow h base
      let c := ScaleCoord.nextHigh h base
      let innerRes := allocForest (some a) inner
      (⟨a :: (innerRes.1.pts ++ [c]), (a, c) :: innerRes.1.pairs⟩, some c)

  def allocForest (cursor : Option ScaleCoord) : List NTree → Pack × Option ScaleCoord
    | [] => (⟨[], []⟩, cursor)
    | t :: ts =>
      let r1 := allocTree cursor t
      let r2 := allocForest r1.2 ts
      (⟨r1.1.pts ++ r2.1.pts, r1.1.pairs ++ r2.1.pairs⟩, r2.2)
end

def startPack (plan : List NTree) : Pack := (allocForest none plan).1

/-! ### 3.1 Size and cursor/strict-order invariants -/

mutual
  theorem allocTree_length (cur : Option ScaleCoord) : ∀ t : NTree,
      (allocTree cur t).1.pts.length = treeSize t
    | .free => by simp [allocTree, treeSize]
    | .pair inner => by
      simp only [allocTree, treeSize, List.length_cons, List.length_append, List.length_nil]
      rw [allocForest_length (some _) inner]
      omega

  theorem allocForest_length (cur : Option ScaleCoord) : ∀ ts : List NTree,
      (allocForest cur ts).1.pts.length = forestSize ts
    | [] => by simp [allocForest, forestSize]
    | t :: ts => by
      simp only [allocForest, forestSize, List.length_append]
      rw [allocTree_length cur t, allocForest_length _ ts]
end

/-- `B` is a scale-`h` ceiling: a limit ordinal that is a limit multiple of `width k`
for every `k < h`. Every `high h i` satisfies this. -/
def IsScaleCeiling (h : ℕ) (B : O) : Prop :=
  IsSuccLimit B ∧ ∀ k < h, ∃ L, IsSuccLimit L ∧ B = width k * L

theorem high_isScaleCeiling (h : ℕ) (i : O) : IsScaleCeiling h (high h i) := by
  refine ⟨high_isLimit h i, fun k kh => ?_⟩
  obtain ⟨d, hd⟩ := width_factor kh
  refine ⟨width d * (2 * i + 2), isSuccLimit_mul_left (width_limit d) (even_succ_pos i), ?_⟩
  rw [high, hd, mul_assoc]

theorem isScaleCeiling_mono {h₁ h₂ : ℕ} {B : O} (hle : h₁ ≤ h₂) (hB : IsScaleCeiling h₂ B) :
    IsScaleCeiling h₁ B :=
  ⟨hB.1, fun k kh => hB.2 k (lt_of_lt_of_le kh hle)⟩

def CursorLt (cur : Option ScaleCoord) (B : O) : Prop :=
  match cur with
  | none => 0 < B
  | some c => c.toOrdinal < B

def GtCursor (cur : Option ScaleCoord) (x : O) : Prop :=
  match cur with
  | none => True
  | some c => c.toOrdinal < x

def LeCursor (cur : Option ScaleCoord) (x : O) : Prop :=
  match cur with
  | none => True
  | some c => x ≤ c.toOrdinal

theorem base_lt_of_cursorLt {cur : Option ScaleCoord} {B : O} (h : CursorLt cur B) :
    (cur.getD ScaleCoord.zero).toOrdinal < B := by
  cases cur with
  | none => simpa [CursorLt] using h
  | some c => exact h

theorem gtCursor_of_gt_base {cur : Option ScaleCoord} {x : O}
    (h : (cur.getD ScaleCoord.zero).toOrdinal < x) : GtCursor cur x := by
  cases cur with
  | none => trivial
  | some c => exact h

mutual
  theorem allocTree_below_ceiling {h : ℕ} {B : O} (hB : IsScaleCeiling h B)
      (cur : Option ScaleCoord) (hcur : CursorLt cur B) :
      ∀ t : NTree, treeDepth t ≤ h →
        (∀ x ∈ (allocTree cur t).1.pts, x.toOrdinal < B) ∧
        CursorLt (allocTree cur t).2 B
    | .free, _ => by
      cases cur with
      | none =>
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [allocTree, List.mem_singleton] at hx
          subst hx; simpa [CursorLt] using hcur
        · simpa [allocTree, CursorLt] using hcur
      | some c =>
        have hc : c.toOrdinal + 1 < B := by
          rw [← succ_eq_add_one]
          exact hB.1.isSuccPrelimit.succ_lt hcur
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [allocTree, List.mem_singleton] at hx
          subst hx; rwa [ScaleCoord.toOrdinal_succ]
        · simpa [allocTree, CursorLt, ScaleCoord.toOrdinal_succ] using hc
    | .pair inner, hdepth => by
      have hlt : forestDepth inner < h := by simp only [treeDepth] at hdepth; omega
      obtain ⟨L, hL, hBL⟩ := hB.2 (forestDepth inner) hlt
      let base := cur.getD ScaleCoord.zero
      have hbase : base.toOrdinal < B := base_lt_of_cursorLt hcur
      have hroof : (ScaleCoord.nextHigh (forestDepth inner) base).toOrdinal < B := by
        rw [ScaleCoord.nextHigh_toOrdinal, hBL]
        exact below_limit_boundary (width_pos _) hL (hBL ▸ hbase)
      have ha_lt : (ScaleCoord.nextLow (forestDepth inner) base).toOrdinal <
          (ScaleCoord.nextHigh (forestDepth inner) base).toOrdinal := by
        rw [ScaleCoord.nextLow_toOrdinal, ScaleCoord.nextHigh_toOrdinal]
        exact roof_after_head _ _ (width_pos _)
      have ha : (ScaleCoord.nextLow (forestDepth inner) base).toOrdinal < B :=
        ha_lt.trans hroof
      have hinner := allocForest_below_ceiling
        (isScaleCeiling_mono (Nat.le_of_lt hlt) hB)
        (some (ScaleCoord.nextLow (forestDepth inner) base)) ha inner le_rfl
      refine ⟨?_, hroof⟩
      intro x hx
      simp only [allocTree, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact ha
      · exact hinner.1 x hx
      · exact hroof

  theorem allocForest_below_ceiling {h : ℕ} {B : O} (hB : IsScaleCeiling h B)
      (cur : Option ScaleCoord) (hcur : CursorLt cur B) :
      ∀ ts : List NTree, forestDepth ts ≤ h →
        (∀ x ∈ (allocForest cur ts).1.pts, x.toOrdinal < B) ∧
        CursorLt (allocForest cur ts).2 B
    | [], _ => ⟨fun _ hx => by simp [allocForest] at hx, hcur⟩
    | t :: ts, hdepth => by
      simp only [forestDepth, Nat.max_le] at hdepth
      have h1 := allocTree_below_ceiling hB cur hcur t hdepth.1
      have h2 := allocForest_below_ceiling hB (allocTree cur t).2 h1.2 ts hdepth.2
      refine ⟨?_, h2.2⟩
      intro x hx
      simp only [allocForest, List.mem_append] at hx
      rcases hx with hx | hx
      · exact h1.1 x hx
      · exact h2.1 x hx
end

mutual
  theorem allocTree_order (cur : Option ScaleCoord) : ∀ t : NTree,
      (allocTree cur t).1.pts.Pairwise (fun x y => x.toOrdinal < y.toOrdinal) ∧
      (∀ x ∈ (allocTree cur t).1.pts, GtCursor cur x.toOrdinal) ∧
      (∀ x ∈ (allocTree cur t).1.pts, LeCursor (allocTree cur t).2 x.toOrdinal) ∧
      (∀ c, cur = some c → ∃ c', (allocTree cur t).2 = some c' ∧ c.toOrdinal < c'.toOrdinal)
    | .free => by
      cases cur with
      | none =>
        refine ⟨by simp [allocTree], fun _ _ => trivial, ?_, fun _ h => by cases h⟩
        intro x hx
        simp only [allocTree, List.mem_singleton] at hx
        subst hx; exact le_rfl
      | some c =>
        refine ⟨by simp [allocTree], ?_, ?_, ?_⟩
        · intro x hx
          simp only [allocTree, List.mem_singleton] at hx
          subst hx; rw [GtCursor, ScaleCoord.toOrdinal_succ]; exact lt_add_one _
        · intro x hx
          simp only [allocTree, List.mem_singleton] at hx
          subst hx; exact le_rfl
        · intro c₀ h
          cases h
          exact ⟨c.succ, rfl, by rw [ScaleCoord.toOrdinal_succ]; exact lt_add_one _⟩
    | .pair inner => by
      let base := cur.getD ScaleCoord.zero
      let h := forestDepth inner
      let a := ScaleCoord.nextLow h base
      let c := ScaleCoord.nextHigh h base
      have ha_gt : base.toOrdinal < a.toOrdinal := by
        rw [ScaleCoord.nextLow_toOrdinal]; exact head_after _ _ (width_pos h)
      have hac : a.toOrdinal < c.toOrdinal := by
        rw [ScaleCoord.nextLow_toOrdinal, ScaleCoord.nextHigh_toOrdinal]
        exact roof_after_head _ _ (width_pos h)
      have hinner := allocForest_order (some a) inner
      have hceil : IsScaleCeiling h c.toOrdinal := by
        rw [ScaleCoord.nextHigh_toOrdinal_eq_high]; exact high_isScaleCeiling h _
      have hbelow := allocForest_below_ceiling hceil (some a) hac inner le_rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [allocTree]
        rw [List.pairwise_cons]
        refine ⟨?_, ?_⟩
        · intro y hy
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hinner.2.1 y hy
          · exact hac
        · rw [List.pairwise_append]
          refine ⟨hinner.1, by simp, fun x hx y hy => ?_⟩
          simp only [List.mem_singleton] at hy
          subst hy
          exact hbelow.1 x hx
      · intro x hx
        simp only [allocTree, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx | rfl
        · exact gtCursor_of_gt_base ha_gt
        · exact gtCursor_of_gt_base (ha_gt.trans (hinner.2.1 x hx))
        · exact gtCursor_of_gt_base (ha_gt.trans hac)
      · intro x hx
        simp only [allocTree, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx | rfl
        · exact hac.le
        · exact (hbelow.1 x hx).le
        · exact le_rfl
      · intro c₀ hc₀
        refine ⟨c, rfl, ?_⟩
        subst hc₀
        exact ha_gt.trans hac

  theorem allocForest_order (cur : Option ScaleCoord) : ∀ ts : List NTree,
      (allocForest cur ts).1.pts.Pairwise (fun x y => x.toOrdinal < y.toOrdinal) ∧
      (∀ x ∈ (allocForest cur ts).1.pts, GtCursor cur x.toOrdinal) ∧
      (∀ x ∈ (allocForest cur ts).1.pts, LeCursor (allocForest cur ts).2 x.toOrdinal) ∧
      (∀ c, cur = some c → ∃ c', (allocForest cur ts).2 = some c' ∧ c.toOrdinal ≤ c'.toOrdinal)
    | [] => by
      refine ⟨by simp [allocForest], fun _ hx => by simp [allocForest] at hx,
        fun _ hx => by simp [allocForest] at hx, fun c hc => ⟨c, hc, le_rfl⟩⟩
    | t :: ts => by
      have h1 := allocTree_order cur t
      have h2 := allocForest_order (allocTree cur t).2 ts
      have hcur1 : ∃ c1, (allocTree cur t).2 = some c1 := by
        cases t with
        | free => exact ⟨_, rfl⟩
        | pair _ => exact ⟨_, rfl⟩
      obtain ⟨c1, hc1⟩ := hcur1
      obtain ⟨c2, hc2, hc12⟩ := h2.2.2.2 c1 hc1
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [allocForest]
        rw [List.pairwise_append]
        refine ⟨h1.1, h2.1, fun x hx y hy => ?_⟩
        have hxc1 : x.toOrdinal ≤ c1.toOrdinal := by
          have := h1.2.2.1 x hx; rwa [hc1] at this
        have hc1y : c1.toOrdinal < y.toOrdinal := by
          have := h2.2.1 y hy; rwa [hc1] at this
        exact hxc1.trans_lt hc1y
      · intro x hx
        simp only [allocForest, List.mem_append] at hx
        rcases hx with hx | hx
        · exact h1.2.1 x hx
        · cases cur with
          | none => trivial
          | some c0 =>
            obtain ⟨c1', hc1', hc01⟩ := h1.2.2.2 c0 rfl
            have hc1y : c1'.toOrdinal < x.toOrdinal := by
              have := h2.2.1 x hx; rwa [hc1'] at this
            exact hc01.trans hc1y
      · intro x hx
        simp only [allocForest, List.mem_append] at hx
        rcases hx with hx | hx
        · have hxc1 : x.toOrdinal ≤ c1.toOrdinal := by
            have := h1.2.2.1 x hx; rwa [hc1] at this
          show LeCursor (allocForest (allocTree cur t).2 ts).2 x.toOrdinal
          rw [hc2]
          exact hxc1.trans hc12
        · exact h2.2.2.1 x hx
      · intro c0 hc0
        obtain ⟨c1', hc1', hc01⟩ := h1.2.2.2 c0 hc0
        obtain ⟨c2', hc2', hc12'⟩ := h2.2.2.2 c1' hc1'
        exact ⟨c2', hc2', hc01.le.trans hc12'⟩
end

/-! ### 3.2 Exact pair classification on allocated packs -/

def IsFreeCoord (x : ScaleCoord) : Prop :=
  x.toOrdinal = 0 ∨ ∃ y : O, x.toOrdinal = y + 1

theorem isFreeCoord_not_pair {x y : ScaleCoord} (hx : IsFreeCoord x) :
    ¬ PairAtSomeScale x.toOrdinal y.toOrdinal := by
  intro hp
  rcases hx with h0 | ⟨z, hz⟩
  · exact (pair_not_zero hp).1 h0
  · exact (pair_not_succ hp).1 hz

mutual
  theorem allocTree_pairs_spec (cur : Option ScaleCoord) : ∀ t : NTree,
      (∀ p ∈ (allocTree cur t).1.pairs,
        PairAtSomeScale p.1.toOrdinal p.2.toOrdinal ∧
        p.1 ∈ (allocTree cur t).1.pts ∧ p.2 ∈ (allocTree cur t).1.pts) ∧
      (∀ x ∈ (allocTree cur t).1.pts,
        IsFreeCoord x ∨
        (∃ c, (x, c) ∈ (allocTree cur t).1.pairs) ∨
        (∃ a, (a, x) ∈ (allocTree cur t).1.pairs))
    | .free => by
      cases cur with
      | none =>
        refine ⟨fun _ h => by simp [allocTree] at h, fun x hx => ?_⟩
        simp only [allocTree, List.mem_singleton] at hx
        subst hx; exact Or.inl (Or.inl ScaleCoord.toOrdinal_zero)
      | some c =>
        refine ⟨fun _ h => by simp [allocTree] at h, fun x hx => ?_⟩
        simp only [allocTree, List.mem_singleton] at hx
        subst hx; exact Or.inl (Or.inr ⟨c.toOrdinal, ScaleCoord.toOrdinal_succ c⟩)
    | .pair inner => by
      have hinner := allocForest_pairs_spec (some (ScaleCoord.nextLow (forestDepth inner) (cur.getD ScaleCoord.zero))) inner
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [allocTree, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨ScaleCoord.nextLow_nextHigh_pair _ _,
            by simp [allocTree], by simp [allocTree]⟩
        · obtain ⟨hP, h1, h2⟩ := hinner.1 p hp
          exact ⟨hP, by simp [allocTree, h1], by simp [allocTree, h2]⟩
      · intro x hx
        simp only [allocTree, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx | rfl
        · exact Or.inr (Or.inl ⟨ScaleCoord.nextHigh (forestDepth inner) (cur.getD ScaleCoord.zero), by simp [allocTree]⟩)
        · rcases hinner.2 x hx with hf | ⟨c, hc⟩ | ⟨a, ha⟩
          · exact Or.inl hf
          · exact Or.inr (Or.inl ⟨c, by simp [allocTree, hc]⟩)
          · exact Or.inr (Or.inr ⟨a, by simp [allocTree, ha]⟩)
        · exact Or.inr (Or.inr ⟨ScaleCoord.nextLow (forestDepth inner) (cur.getD ScaleCoord.zero), by simp [allocTree]⟩)

  theorem allocForest_pairs_spec (cur : Option ScaleCoord) : ∀ ts : List NTree,
      (∀ p ∈ (allocForest cur ts).1.pairs,
        PairAtSomeScale p.1.toOrdinal p.2.toOrdinal ∧
        p.1 ∈ (allocForest cur ts).1.pts ∧ p.2 ∈ (allocForest cur ts).1.pts) ∧
      (∀ x ∈ (allocForest cur ts).1.pts,
        IsFreeCoord x ∨
        (∃ c, (x, c) ∈ (allocForest cur ts).1.pairs) ∨
        (∃ a, (a, x) ∈ (allocForest cur ts).1.pairs))
    | [] => ⟨fun _ h => by simp [allocForest] at h, fun _ h => by simp [allocForest] at h⟩
    | t :: ts => by
      have h1 := allocTree_pairs_spec cur t
      have h2 := allocForest_pairs_spec (allocTree cur t).2 ts
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [allocForest, List.mem_append] at hp
        rcases hp with hp | hp
        · obtain ⟨hP, ha, hc⟩ := h1.1 p hp
          exact ⟨hP, by simp [allocForest, ha], by simp [allocForest, hc]⟩
        · obtain ⟨hP, ha, hc⟩ := h2.1 p hp
          exact ⟨hP, by simp [allocForest, ha], by simp [allocForest, hc]⟩
      · intro x hx
        simp only [allocForest, List.mem_append] at hx
        rcases hx with hx | hx
        · rcases h1.2 x hx with hf | ⟨c, hc⟩ | ⟨a, ha⟩
          · exact Or.inl hf
          · exact Or.inr (Or.inl ⟨c, by simp [allocForest, hc]⟩)
          · exact Or.inr (Or.inr ⟨a, by simp [allocForest, ha]⟩)
        · rcases h2.2 x hx with hf | ⟨c, hc⟩ | ⟨a, ha⟩
          · exact Or.inl hf
          · exact Or.inr (Or.inl ⟨c, by simp [allocForest, hc]⟩)
          · exact Or.inr (Or.inr ⟨a, by simp [allocForest, ha]⟩)
end

private theorem pairwise_toOrdinal_inj {xs : List ScaleCoord}
    (hpw : xs.Pairwise (fun x y => x.toOrdinal < y.toOrdinal))
    {x y : ScaleCoord} (hx : x ∈ xs) (hy : y ∈ xs) (heq : x.toOrdinal = y.toOrdinal) :
    x = y := by
  induction hpw with
  | nil => cases hx
  | cons hlt _ ih =>
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact ((hlt _ hy).ne heq).elim
    · exact ((hlt _ hx).ne' heq).elim
    · exact ih hx hy

theorem allocForest_pair_iff (cur : Option ScaleCoord) (ts : List NTree)
    {x y : ScaleCoord} (hx : x ∈ (allocForest cur ts).1.pts)
    (hy : y ∈ (allocForest cur ts).1.pts) :
    PairAtSomeScale x.toOrdinal y.toOrdinal ↔ (x, y) ∈ (allocForest cur ts).1.pairs := by
  have hspec := allocForest_pairs_spec cur ts
  have hord := (allocForest_order cur ts).1
  constructor
  · intro hp
    rcases hspec.2 x hx with hf | ⟨c, hc⟩ | ⟨a, ha⟩
    · exact (isFreeCoord_not_pair hf hp).elim
    · obtain ⟨hpc, _, hcpts⟩ := hspec.1 (x, c) hc
      have hcy : c.toOrdinal = y.toOrdinal := pair_head_unique hpc hp
      have : c = y := pairwise_toOrdinal_inj hord hcpts hy hcy
      subst this; exact hc
    · obtain ⟨hpa, _, _⟩ := hspec.1 (a, x) ha
      exact (pair_high_ne_low hpa hp).elim
  · intro hm
    exact (hspec.1 (x, y) hm).1

/-! ### 3.3 Exact index-pair correspondence and pointwise leastness -/

mutual
  theorem allocTree_index_pair_iff (cur : Option ScaleCoord) (off : ℕ) :
      ∀ (t : NTree) (i j : ℕ)
        (hi : i < (allocTree cur t).1.pts.length) (hj : j < (allocTree cur t).1.pts.length),
        ((allocTree cur t).1.pts[i], (allocTree cur t).1.pts[j]) ∈ (allocTree cur t).1.pairs ↔
          (off + i, off + j) ∈ treePairs off t
    | .free, i, j, hi, hj => by simp [allocTree, treePairs]
    | .pair inner, i, j, hi, hj => by
      let base := cur.getD ScaleCoord.zero
      let h := forestDepth inner
      let a := ScaleCoord.nextLow h base
      let c := ScaleCoord.nextHigh h base
      let innerRes := allocForest (some a) inner
      have hlen : innerRes.1.pts.length = forestSize inner := allocForest_length (some a) inner
      have hord := (allocTree_order cur (.pair inner)).1
      have hspec := allocForest_pairs_spec (some a) inner
      have ha_lt_inner : ∀ x ∈ innerRes.1.pts, a.toOrdinal < x.toOrdinal :=
        (allocForest_order (some a) inner).2.1
      have hinner_lt_c : ∀ x ∈ innerRes.1.pts, x.toOrdinal < c.toOrdinal := by
        have hac : a.toOrdinal < c.toOrdinal := by
          rw [ScaleCoord.nextLow_toOrdinal, ScaleCoord.nextHigh_toOrdinal]
          exact roof_after_head _ _ (width_pos h)
        have hceil : IsScaleCeiling h c.toOrdinal := by
          rw [ScaleCoord.nextHigh_toOrdinal_eq_high]; exact high_isScaleCeiling h _
        exact (allocForest_below_ceiling hceil (some a) hac inner le_rfl).1
      have hac : a.toOrdinal < c.toOrdinal := by
        rw [ScaleCoord.nextLow_toOrdinal, ScaleCoord.nextHigh_toOrdinal]
        exact roof_after_head _ _ (width_pos h)
      have ha_ne_inner : ∀ x ∈ innerRes.1.pts, x ≠ a := fun x hx eq =>
        (ha_lt_inner x hx).ne' (congrArg ScaleCoord.toOrdinal eq)
      have hc_ne_inner : ∀ x ∈ innerRes.1.pts, x ≠ c := fun x hx eq =>
        (hinner_lt_c x hx).ne (congrArg ScaleCoord.toOrdinal eq)
      have ha_ne_c : a ≠ c := fun eq => hac.ne (congrArg ScaleCoord.toOrdinal eq)
      have hi_sz : i < 2 + forestSize inner := by
        have := allocTree_length cur (.pair inner); simp [treeSize] at this; omega
      have hj_sz : j < 2 + forestSize inner := by
        have := allocTree_length cur (.pair inner); simp [treeSize] at this; omega
      have hget : ∀ (k : ℕ) (hk : k < (allocTree cur (.pair inner)).1.pts.length),
          (allocTree cur (.pair inner)).1.pts[k] =
            if hk0 : k = 0 then a
            else if hkm : k - 1 < innerRes.1.pts.length then innerRes.1.pts[k - 1]
            else c := by
        intro k hk
        cases k with
        | zero => rfl
        | succ k' =>
          simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          have hk' : k' < (innerRes.1.pts ++ [c]).length := by
            simp only [allocTree, List.length_cons] at hk; exact Nat.lt_of_succ_lt_succ hk
          change (innerRes.1.pts ++ [c])[k']'hk' = _
          by_cases hkm : k' < innerRes.1.pts.length
          · rw [dif_pos hkm, List.getElem_append_left hkm]
          · rw [dif_neg hkm, List.getElem_append_right (Nat.le_of_not_lt hkm)]
            have hklen : k' < innerRes.1.pts.length + 1 := by
              simp only [List.length_append, List.length_cons, List.length_nil] at hk'
              exact hk'
            have heq : k' - innerRes.1.pts.length = 0 := by omega
            simp [heq, c]
      rw [hget i hi, hget j hj]
      simp only [allocTree, treePairs, List.mem_cons]
      have hinner_bounds : ∀ p ∈ forestPairs (off + 1) inner,
          off + 1 ≤ p.1 ∧ p.1 < off + 1 + forestSize inner ∧
          off + 1 ≤ p.2 ∧ p.2 < off + 1 + forestSize inner := by
        intro p hp
        exact forestPairs_bounds (off + 1) inner p hp
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceDIte]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [↓reduceDIte, Prod.mk.injEq, add_zero]
          constructor
          · rintro (heq | hmem)
            · exact (ha_ne_c heq.2).elim
            · exact (ha_ne_inner _ (hspec.1 _ hmem).2.1 rfl).elim
          · rintro (heq | hmem)
            · omega
            · have := hinner_bounds _ hmem; omega
        · simp only [hj0, ↓reduceDIte]
          by_cases hjm : j - 1 < innerRes.1.pts.length
          · simp only [hjm, ↓reduceDIte]
            constructor
            · rintro (heq | hmem)
              · exact (hc_ne_inner _ (List.getElem_mem hjm) (Prod.mk.inj heq).2).elim
              · exact (ha_ne_inner _ (hspec.1 _ hmem).2.1 rfl).elim
            · rintro (heq | hmem)
              · have := (Prod.mk.inj heq).2; omega
              · have := hinner_bounds _ hmem; omega
          · simp only [hjm, ↓reduceDIte]
            have hj_eq : j = 1 + forestSize inner := by omega
            subst hj_eq
            constructor
            · intro _; exact Or.inl (Prod.ext (by omega) (by omega))
            · intro _; exact Or.inl rfl
      · simp only [hi0, ↓reduceDIte]
        by_cases him : i - 1 < innerRes.1.pts.length
        · simp only [him, ↓reduceDIte]
          by_cases hj0 : j = 0
          · subst hj0
            simp only [↓reduceDIte]
            constructor
            · rintro (heq | hmem)
              · exact (ha_ne_inner _ (List.getElem_mem him) (Prod.mk.inj heq).1).elim
              · exact (ha_ne_inner _ (hspec.1 _ hmem).2.2 rfl).elim
            · rintro (heq | hmem)
              · have := (Prod.mk.inj heq).1; omega
              · have := hinner_bounds _ hmem; omega
          · simp only [hj0, ↓reduceDIte]
            by_cases hjm : j - 1 < innerRes.1.pts.length
            · simp only [hjm, ↓reduceDIte]
              have hiff := allocForest_index_pair_iff (some a) (off + 1) inner (i - 1) (j - 1) him hjm
              have ei : off + 1 + (i - 1) = off + i := by omega
              have ej : off + 1 + (j - 1) = off + j := by omega
              rw [ei, ej] at hiff
              constructor
              · rintro (heq | hmem)
                · exact (ha_ne_inner _ (List.getElem_mem him) (Prod.mk.inj heq).1).elim
                · exact Or.inr (hiff.mp hmem)
              · rintro (heq | hmem)
                · have := (Prod.mk.inj heq).1; omega
                · exact Or.inr (hiff.mpr hmem)
            · simp only [hjm, ↓reduceDIte]
              constructor
              · rintro (heq | hmem)
                · exact (ha_ne_inner _ (List.getElem_mem him) (Prod.mk.inj heq).1).elim
                · exact (hc_ne_inner _ (hspec.1 _ hmem).2.2 rfl).elim
              · rintro (heq | hmem)
                · have := (Prod.mk.inj heq).1; omega
                · have := hinner_bounds _ hmem; omega
        · simp only [him, ↓reduceDIte]
          have hi_eq : i = 1 + forestSize inner := by omega
          subst hi_eq
          constructor
          · rintro (heq | hmem)
            · exact (ha_ne_c (Prod.mk.inj heq).1.symm).elim
            · exact (hc_ne_inner _ (hspec.1 _ hmem).2.1 rfl).elim
          · rintro (heq | hmem)
            · have := (Prod.mk.inj heq).1; omega
            · have := hinner_bounds _ hmem; omega

  theorem allocForest_index_pair_iff (cur : Option ScaleCoord) (off : ℕ) :
      ∀ (ts : List NTree) (i j : ℕ)
        (hi : i < (allocForest cur ts).1.pts.length) (hj : j < (allocForest cur ts).1.pts.length),
        ((allocForest cur ts).1.pts[i], (allocForest cur ts).1.pts[j]) ∈ (allocForest cur ts).1.pairs ↔
          (off + i, off + j) ∈ forestPairs off ts
    | [], i, _, hi, _ => by simp [allocForest] at hi
    | t :: ts, i, j, hi, hj => by
      let r1 := allocTree cur t
      let r2 := allocForest r1.2 ts
      have hlen1 : r1.1.pts.length = treeSize t := allocTree_length cur t
      have hlen2 : r2.1.pts.length = forestSize ts := allocForest_length r1.2 ts
      have hi_len : i < r1.1.pts.length + r2.1.pts.length := by
        simpa [allocForest, List.length_append, r1, r2] using hi
      have hj_len : j < r1.1.pts.length + r2.1.pts.length := by
        simpa [allocForest, List.length_append, r1, r2] using hj
      have hspec1 := allocTree_pairs_spec cur t
      have hspec2 := allocForest_pairs_spec r1.2 ts
      have hdisj : ∀ x ∈ r1.1.pts, ∀ y ∈ r2.1.pts, x ≠ y := by
        intro x hx y hy eq
        have hpw := (allocForest_order cur (t :: ts)).1
        simp only [allocForest] at hpw
        exact ((List.pairwise_append.mp hpw).2.2 x hx y hy).ne (congrArg ScaleCoord.toOrdinal eq)
      have hb1 := treePairs_bounds off t
      have hb2 := forestPairs_bounds (off + treeSize t) ts
      simp only [allocForest, forestPairs, List.mem_append]
      by_cases hi1 : i < r1.1.pts.length
      · rw [List.getElem_append_left hi1]
        by_cases hj1 : j < r1.1.pts.length
        · rw [List.getElem_append_left hj1]
          have hiff := allocTree_index_pair_iff cur off t i j hi1 hj1
          constructor
          · rintro (hm | hm)
            · exact Or.inl (hiff.mp hm)
            · exact (hdisj _ (List.getElem_mem hi1) _ (hspec2.1 _ hm).2.1 rfl).elim
          · rintro (hm | hm)
            · exact Or.inl (hiff.mpr hm)
            · have := hb2 _ hm; omega
        · rw [List.getElem_append_right (Nat.le_of_not_lt hj1)]
          have hj2 : j - r1.1.pts.length < r2.1.pts.length := by omega
          constructor
          · rintro (hm | hm)
            · exact (hdisj _ (hspec1.1 _ hm).2.2 _ (List.getElem_mem hj2) rfl).elim
            · exact (hdisj _ (List.getElem_mem hi1) _ (hspec2.1 _ hm).2.1 rfl).elim
          · rintro (hm | hm)
            · have := hb1 _ hm; omega
            · have := hb2 _ hm; omega
      · rw [List.getElem_append_right (Nat.le_of_not_lt hi1)]
        have hi2 : i - r1.1.pts.length < r2.1.pts.length := by omega
        by_cases hj1 : j < r1.1.pts.length
        · rw [List.getElem_append_left hj1]
          constructor
          · rintro (hm | hm)
            · exact (hdisj _ (hspec1.1 _ hm).2.1 _ (List.getElem_mem hi2) rfl).elim
            · exact (hdisj _ (List.getElem_mem hj1) _ (hspec2.1 _ hm).2.2 rfl).elim
          · rintro (hm | hm)
            · have := hb1 _ hm; omega
            · have := hb2 _ hm; omega
        · rw [List.getElem_append_right (Nat.le_of_not_lt hj1)]
          have hj2 : j - r1.1.pts.length < r2.1.pts.length := by omega
          have hiff := allocForest_index_pair_iff r1.2 (off + treeSize t) ts
            (i - r1.1.pts.length) (j - r1.1.pts.length) hi2 hj2
          have ei : off + treeSize t + (i - r1.1.pts.length) = off + i := by omega
          have ej : off + treeSize t + (j - r1.1.pts.length) = off + j := by omega
          rw [ei, ej] at hiff
          constructor
          · rintro (hm | hm)
            · exact (hdisj _ (hspec1.1 _ hm).2.1 _ (List.getElem_mem hi2) rfl).elim
            · exact Or.inr (hiff.mp hm)
          · rintro (hm | hm)
            · have := hb1 _ hm; omega
            · exact Or.inr (hiff.mpr hm)

  theorem treePairs_bounds (off : ℕ) : ∀ (t : NTree) (p : ℕ × ℕ),
      p ∈ treePairs off t → off ≤ p.1 ∧ p.1 < off + treeSize t ∧ off ≤ p.2 ∧ p.2 < off + treeSize t
    | .free, _, hp => by simp [treePairs] at hp
    | .pair inner, p, hp => by
      simp only [treePairs, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp only [treeSize]; omega
      · have hb := forestPairs_bounds (off + 1) inner p hp
        simp only [treeSize]; omega

  theorem forestPairs_bounds (off : ℕ) : ∀ (ts : List NTree) (p : ℕ × ℕ),
      p ∈ forestPairs off ts →
        off ≤ p.1 ∧ p.1 < off + forestSize ts ∧ off ≤ p.2 ∧ p.2 < off + forestSize ts
    | [], _, hp => by simp [forestPairs] at hp
    | t :: ts, p, hp => by
      simp only [forestPairs, List.mem_append] at hp
      rcases hp with hp | hp
      · have hb := treePairs_bounds off t p hp
        simp only [forestSize]; omega
      · have hb := forestPairs_bounds (off + treeSize t) ts p hp
        simp only [forestSize]; omega
end

/-! ### 3.4 Pointwise leastness of `allocForest` against any native realization below `ω^(ω²)` -/

mutual
  theorem scale_ge_treeDepth {f : ℕ → O} {off k : ℕ} {j : O} :
      ∀ (t : NTree),
        (∀ a b, off ≤ a → a < b → b < off + treeSize t → f a < f b) →
        (∀ p ∈ treePairs off t, PairAtSomeScale (f p.1) (f p.2)) →
        (∀ a, off ≤ a → a < off + treeSize t → low k j < f a) →
        (∀ a, off ≤ a → a < off + treeSize t → f a < high k j) →
        treeDepth t ≤ k
    | .free, _, _, _, _ => Nat.zero_le k
    | .pair inner, hinc, hpairs, hlo, hhi => by
      have hout : PairAtSomeScale (f off) (f (off + 1 + forestSize inner)) :=
        hpairs (off, off + 1 + forestSize inner) (by simp [treePairs])
      rcases hout with ⟨k', j', ha, hc⟩
      have hk' : k' < k := by
        apply pair_scale_lt_of_nested
        · rw [← ha]; exact hlo off le_rfl (by simp [treeSize])
        · rw [← hc]; exact hhi (off + 1 + forestSize inner) (by omega) (by simp [treeSize]; omega)
      have hinner : forestDepth inner ≤ k' :=
        scale_ge_forestDepth (f := f) (off := off + 1) (k := k') (j := j') inner
          (fun a b h1 h2 h3 => hinc a b (by omega) h2 (by simp [treeSize]; omega))
          (fun p hp => hpairs p (by simp [treePairs, hp]))
          (fun a h1 h2 => ha ▸ hinc off a le_rfl (by omega) (by simp [treeSize]; omega))
          (fun a h1 h2 => hc ▸ hinc a (off + 1 + forestSize inner) (by omega) (by omega) (by simp [treeSize]; omega))
      simp only [treeDepth]; omega

  theorem scale_ge_forestDepth {f : ℕ → O} {off k : ℕ} {j : O} :
      ∀ (ts : List NTree),
        (∀ a b, off ≤ a → a < b → b < off + forestSize ts → f a < f b) →
        (∀ p ∈ forestPairs off ts, PairAtSomeScale (f p.1) (f p.2)) →
        (∀ a, off ≤ a → a < off + forestSize ts → low k j < f a) →
        (∀ a, off ≤ a → a < off + forestSize ts → f a < high k j) →
        forestDepth ts ≤ k
    | [], _, _, _, _ => Nat.zero_le k
    | t :: rest, hinc, hpairs, hlo, hhi => by
      simp only [forestDepth, Nat.max_le]
      refine ⟨?_, ?_⟩
      · exact scale_ge_treeDepth (f := f) (off := off) (k := k) (j := j) t
          (fun a b h1 h2 h3 => hinc a b h1 h2 (by simp [forestSize]; omega))
          (fun p hp => hpairs p (by simp [forestPairs, hp]))
          (fun a h1 h2 => hlo a h1 (by simp [forestSize]; omega))
          (fun a h1 h2 => hhi a h1 (by simp [forestSize]; omega))
      · exact scale_ge_forestDepth (f := f) (off := off + treeSize t) (k := k) (j := j) rest
          (fun a b h1 h2 h3 => hinc a b (by omega) h2 (by simp [forestSize]; omega))
          (fun p hp => hpairs p (by simp [forestPairs, hp]))
          (fun a h1 h2 => hlo a (by omega) (by simp [forestSize]; omega))
          (fun a h1 h2 => hhi a (by omega) (by simp [forestSize]; omega))
end

mutual
  theorem allocTree_le_real (cur : Option ScaleCoord) {f : ℕ → O} (off : ℕ) :
      ∀ (t : NTree),
        (∀ a b, off ≤ a → a < b → b < off + treeSize t → f a < f b) →
        (∀ p ∈ treePairs off t, PairAtSomeScale (f p.1) (f p.2)) →
        GtCursor cur (f off) →
        (∀ idx (hidx : idx < (allocTree cur t).1.pts.length),
          (allocTree cur t).1.pts[idx].toOrdinal ≤ f (off + idx)) ∧
        (∀ c', (allocTree cur t).2 = some c' → c'.toOrdinal ≤ f (off + treeSize t - 1))
    | .free, _, _, hcur => by
      cases cur with
      | none =>
        refine ⟨fun idx hidx => ?_, fun c' hc' => ?_⟩
        · have hi : idx = 0 := by simp [allocTree] at hidx; omega
          subst hi; simp [allocTree]
        · simp [allocTree] at hc'; subst hc'; simp
      | some p =>
        have hp : p.toOrdinal + 1 ≤ f off := add_one_le_iff.mpr hcur
        refine ⟨fun idx hidx => ?_, fun c' hc' => ?_⟩
        · have hi : idx = 0 := by simp [allocTree] at hidx; omega
          subst hi; simpa [allocTree, ScaleCoord.toOrdinal_succ] using hp
        · simp [allocTree] at hc'; subst hc'
          simpa [treeSize, ScaleCoord.toOrdinal_succ] using hp
    | .pair inner, hinc, hpairs, hcur => by
      let base := cur.getD ScaleCoord.zero
      let h := forestDepth inner
      let a := ScaleCoord.nextLow h base
      let c := ScaleCoord.nextHigh h base
      have hout : PairAtSomeScale (f off) (f (off + 1 + forestSize inner)) :=
        hpairs (off, off + 1 + forestSize inner) (by simp [treePairs])
      rcases hout with ⟨k, j, ha_eq, hc_eq⟩
      have hk : h ≤ k :=
        scale_ge_forestDepth (f := f) (off := off + 1) (k := k) (j := j) inner
          (fun u v h1 h2 h3 => hinc u v (by omega) h2 (by simp [treeSize]; omega))
          (fun p hp => hpairs p (by simp [treePairs, hp]))
          (fun u h1 h2 => ha_eq ▸ hinc off u le_rfl (by omega) (by simp [treeSize]; omega))
          (fun u h1 h2 => hc_eq ▸ hinc u (off + 1 + forestSize inner) (by omega) (by omega) (by simp [treeSize]; omega))
      have hfit : base.toOrdinal < low k j := by
        cases cur with
        | none => simpa [base] using low_pos k j
        | some p => exact ha_eq ▸ hcur
      have hleast := least_against_larger hk hfit
      have ha_le : a.toOrdinal ≤ f off := by
        rw [ScaleCoord.nextLow_toOrdinal, ha_eq]; exact hleast.1
      have hc_le : c.toOrdinal ≤ f (off + 1 + forestSize inner) := by
        rw [ScaleCoord.nextHigh_toOrdinal, hc_eq]; exact hleast.2
      have hinner_res := allocForest_le_real (some a) (off + 1) inner
        (fun u v h1 h2 h3 => hinc u v (by omega) h2 (by simp [treeSize]; omega))
        (fun p hp => hpairs p (by simp [treePairs, hp]))
        (by
          intro hpos
          exact ha_le.trans_lt (hinc off (off + 1) le_rfl (by omega) (by simp [treeSize]; omega)))
      refine ⟨fun idx hidx => ?_, fun c' hc' => ?_⟩
      · have hlen := allocForest_length (some a) inner
        cases idx with
        | zero => simpa [allocTree] using ha_le
        | succ idx' =>
          have hidx' : idx' < ((allocForest (some a) inner).1.pts ++ [c]).length := by
            simp only [allocTree, List.length_cons] at hidx
            exact Nat.lt_of_succ_lt_succ hidx
          change (((allocForest (some a) inner).1.pts ++ [c])[idx']'hidx').toOrdinal ≤ f (off + (idx' + 1))
          by_cases hm : idx' < (allocForest (some a) inner).1.pts.length
          · rw [List.getElem_append_left hm]
            have := hinner_res.1 idx' hm
            have e : off + 1 + idx' = off + (idx' + 1) := by omega
            rwa [e] at this
          · rw [List.getElem_append_right (Nat.le_of_not_lt hm)]
            have hidx_len : idx' < (allocForest (some a) inner).1.pts.length + 1 := by
              simp only [List.length_append, List.length_cons, List.length_nil] at hidx'
              exact hidx'
            have heq : idx' - (allocForest (some a) inner).1.pts.length = 0 := by omega
            have heq2 : off + (idx' + 1) = off + 1 + forestSize inner := by omega
            simp only [heq, List.getElem_cons_zero, heq2]
            exact hc_le
      · simp only [allocTree, Option.some.injEq] at hc'
        subst hc'
        have e : off + treeSize (.pair inner) - 1 = off + 1 + forestSize inner := by
          simp [treeSize]; omega
        rw [e]; exact hc_le

  theorem allocForest_le_real (cur : Option ScaleCoord) {f : ℕ → O} (off : ℕ) :
      ∀ (ts : List NTree),
        (∀ a b, off ≤ a → a < b → b < off + forestSize ts → f a < f b) →
        (∀ p ∈ forestPairs off ts, PairAtSomeScale (f p.1) (f p.2)) →
        (∀ (_ : 0 < forestSize ts), GtCursor cur (f off)) →
        (∀ idx (hidx : idx < (allocForest cur ts).1.pts.length),
          (allocForest cur ts).1.pts[idx].toOrdinal ≤ f (off + idx)) ∧
        (0 < forestSize ts → ∀ c', (allocForest cur ts).2 = some c' → c'.toOrdinal ≤ f (off + forestSize ts - 1))
    | [], _, _, _ => ⟨fun _ h => by simp [allocForest] at h, fun h => by simp [forestSize] at h⟩
    | t :: ts, hinc, hpairs, hcur => by
      have ht_pos : 0 < treeSize t := by cases t <;> simp [treeSize]
      have hts_pos : 0 < forestSize (t :: ts) := by simp [forestSize]; omega
      have h1 := allocTree_le_real cur off t
        (fun a b h1 h2 h3 => hinc a b h1 h2 (by simp [forestSize]; omega))
        (fun p hp => hpairs p (by simp [forestPairs, hp]))
        (hcur hts_pos)
      have hcur2 : ∀ (_ : 0 < forestSize ts), GtCursor (allocTree cur t).2 (f (off + treeSize t)) := by
        intro hpos
        have hex : ∃ c1, (allocTree cur t).2 = some c1 := by
          cases t with
          | free => exact ⟨_, rfl⟩
          | pair _ => exact ⟨_, rfl⟩
        obtain ⟨c1, hc1⟩ := hex
        rw [hc1]
        exact (h1.2 c1 hc1).trans_lt
          (hinc (off + treeSize t - 1) (off + treeSize t) (by omega) (by omega) (by simp [forestSize]; omega))
      have h2 := allocForest_le_real (allocTree cur t).2 (off + treeSize t) ts
        (fun a b h1 h2 h3 => hinc a b (by omega) h2 (by simp [forestSize]; omega))
        (fun p hp => hpairs p (by simp [forestPairs, hp]))
        hcur2
      have hlen1 := allocTree_length cur t
      refine ⟨fun idx hidx => ?_, fun _ c' hc' => ?_⟩
      · simp only [allocForest]
        by_cases hm : idx < (allocTree cur t).1.pts.length
        · rw [List.getElem_append_left hm]
          exact h1.1 idx hm
        · rw [List.getElem_append_right (Nat.le_of_not_lt hm)]
          have hm2 : idx - (allocTree cur t).1.pts.length < (allocForest (allocTree cur t).2 ts).1.pts.length := by
            simp only [allocForest, List.length_append] at hidx; omega
          have := h2.1 (idx - (allocTree cur t).1.pts.length) hm2
          have e : off + treeSize t + (idx - (allocTree cur t).1.pts.length) = off + idx := by omega
          rwa [e] at this
      · by_cases hrest : 0 < forestSize ts
        · have := h2.2 hrest c' hc'
          have e : off + treeSize t + forestSize ts - 1 = off + forestSize (t :: ts) - 1 := by
            simp [forestSize]; omega
          rwa [e] at this
        · have hnil : ts = [] := by
            cases ts with
            | nil => rfl
            | cons u us =>
              have hu : 0 < treeSize u := by cases u <;> simp [treeSize]
              simp [forestSize] at hrest; omega
          subst hnil
          simp only [allocForest, forestSize, add_zero] at hc' ⊢
          exact h1.2 c' hc'
end

/-! ## 4. Signed literals, unbounded-depth parser, checker, and exact solver -/

/-- A signed native row literal on `n` ordered pins. -/
structure Literal (n : ℕ) where
  pins : List (Fin n)
  step : ℕ
  sign : Bool
  deriving DecidableEq, Repr

/-- A finite native chart strictly below `AllFiniteScales.limit = ω^(ω²)`. -/
structure ChartLtLimit (n : ℕ) where
  points : Fin n → O
  inc : StrictMono points
  cap : ∀ i, points i < AllFiniteScales.limit

/-- Satisfaction of a finite list of signed native literals. -/
def Satisfies {n : ℕ} (f : Fin n → O) (ls : List (Literal n)) : Prop :=
  ∀ lit ∈ ls, Fact (lit.pins.map f) lit.step ↔ lit.sign = true

def endp {n : ℕ} (lit : Literal n) : Option (Fin n × Fin n) := do
  let a ← lit.pins.head?
  let c ← lit.pins.getLast?
  pure (a, c)

theorem endp_iff {n : ℕ} (lit : Literal n) (a c : Fin n) :
    endp lit = some (a, c) ↔ lit.pins.head? = some a ∧ lit.pins.getLast? = some c := by
  unfold endp
  cases lit.pins.head? <;> cases lit.pins.getLast? <;> simp

def positives {n : ℕ} (ls : List (Literal n)) : List (Fin n × Fin n) :=
  ls.filterMap (fun lit => if lit.sign then endp lit else none)

def resize {n m : ℕ} (eq : n = m) (lit : Literal n) : Literal m :=
  ⟨lit.pins.map (Fin.cast eq), lit.step, lit.sign⟩

@[simp] theorem resize_refl {n : ℕ} (lit : Literal n) : resize rfl lit = lit := by
  cases lit
  simp [resize, Fin.cast_refl]

/-! ### 4.1 Unbounded-depth laminar interval parser -/

abbrev RawPairs := List (ℕ × ℕ)

def firstEnd (ps : RawPairs) (i hi : ℕ) : Option ℕ :=
  (ps.find? (fun p => decide (p.1 = i ∧ i + 1 < p.2 ∧ p.2 < hi))).map Prod.snd

def following (ps : RawPairs) (j : ℕ) : RawPairs :=
  ps.filter (fun p => decide (j < p.1))

def interior (ps : RawPairs) (i j : ℕ) : RawPairs :=
  ps.filter (fun p => decide (i < p.1 ∧ p.2 < j))

def parseForest (hi : ℕ) : ℕ → RawPairs → ℕ → List NTree
  | 0, _, _ => []
  | fuel + 1, ps, i =>
    if i < hi then
      match firstEnd ps i hi with
      | none => .free :: parseForest hi fuel ps (i + 1)
      | some j =>
        .pair (parseForest j fuel (interior ps i j) (i + 1)) ::
          parseForest hi fuel (following ps j) (j + 1)
    else []

def rawPairs {n : ℕ} (ls : List (Literal n)) : RawPairs :=
  (positives ls).map (fun p => (p.1.val, p.2.val))

def parse {n : ℕ} (ls : List (Literal n)) : List NTree :=
  parseForest n n (rawPairs ls) 0

/-- Well-formedness of a laminar, endpoint-disjoint interval system inside `[lo, hi)`. -/
def Wf (ps : RawPairs) (lo hi : ℕ) : Prop :=
  (∀ p ∈ ps, lo ≤ p.1 ∧ p.1 + 1 < p.2 ∧ p.2 < hi) ∧
  (∀ p ∈ ps, ∀ q ∈ ps,
    p = q ∨ p.2 < q.1 ∨ q.2 < p.1 ∨ (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2))

theorem firstEnd_some_iff {ps : RawPairs} {lo hi i j : ℕ} (hwf : Wf ps lo hi) :
    firstEnd ps i hi = some j ↔ (i, j) ∈ ps := by
  unfold firstEnd
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm := List.mem_of_find?_eq_some hp
    have hpred : p.1 = i ∧ i + 1 < p.2 ∧ p.2 < hi := by
      have := List.find?_some hp
      simpa using this
    rcases p with ⟨a, b⟩
    simp only at hpred ⊢
    rw [← hpred.1]; exact hm
  · intro hm
    have hb := hwf.1 (i, j) hm
    have hex : ∃ p ∈ ps, decide (p.1 = i ∧ i + 1 < p.2 ∧ p.2 < hi) = true :=
      ⟨(i, j), hm, by simp [hb.2.1, hb.2.2]⟩
    cases hf : ps.find? (fun p => decide (p.1 = i ∧ i + 1 < p.2 ∧ p.2 < hi)) with
    | none =>
      rcases hex with ⟨p, hp, hpred⟩
      have := List.find?_eq_none.mp hf p hp
      simp [hpred] at this
    | some p =>
      have hp := List.mem_of_find?_eq_some hf
      have hpred : p.1 = i ∧ i + 1 < p.2 ∧ p.2 < hi := by
        have := List.find?_some hf; simpa using this
      simp only [Option.map_some, Option.some.injEq]
      rcases hwf.2 p hp (i, j) hm with rfl | h1 | h2 | ⟨h3, _⟩ | ⟨h4, _⟩
      · rfl
      · omega
      · omega
      · omega
      · omega

theorem wf_step_none {ps : RawPairs} {lo hi : ℕ} (hwf : Wf ps lo hi)
    (hnone : firstEnd ps lo hi = none) : Wf ps (lo + 1) hi := by
  refine ⟨fun p hp => ?_, hwf.2⟩
  have hb := hwf.1 p hp
  have hne : p.1 ≠ lo := by
    intro eq
    rcases p with ⟨a, b⟩
    simp only at eq; subst eq
    have := (firstEnd_some_iff hwf).mpr hp
    rw [hnone] at this; cases this
  exact ⟨by omega, hb.2.1, hb.2.2⟩

theorem wf_interior {ps : RawPairs} {lo hi j : ℕ} (hwf : Wf ps lo hi) :
    Wf (interior ps lo j) (lo + 1) j := by
  refine ⟨fun p hp => ?_, fun p hp q hq => hwf.2 p (List.mem_of_mem_filter hp) q (List.mem_of_mem_filter hq)⟩
  simp only [interior, List.mem_filter, decide_eq_true_eq] at hp
  have hb := hwf.1 p hp.1
  exact ⟨by omega, hb.2.1, hp.2.2⟩

theorem wf_following {ps : RawPairs} {lo hi j : ℕ} (hwf : Wf ps lo hi) :
    Wf (following ps j) (j + 1) hi := by
  refine ⟨fun p hp => ?_, fun p hp q hq => hwf.2 p (List.mem_of_mem_filter hp) q (List.mem_of_mem_filter hq)⟩
  simp only [following, List.mem_filter, decide_eq_true_eq] at hp
  have hb := hwf.1 p hp.1
  exact ⟨by omega, hb.2.1, hb.2.2⟩

theorem parseForest_spec (hi : ℕ) : ∀ (fuel : ℕ) (ps : RawPairs) (lo : ℕ),
    Wf ps lo hi → lo ≤ hi → hi - lo ≤ fuel →
      forestSize (parseForest hi fuel ps lo) = hi - lo ∧
      (∀ p, p ∈ forestPairs lo (parseForest hi fuel ps lo) ↔ p ∈ ps)
  | 0, ps, lo, hwf, hle, hfuel => by
    have heq : lo = hi := by omega
    subst heq
    refine ⟨by simp [parseForest, forestSize], fun p => ?_⟩
    simp only [parseForest, forestPairs, List.not_mem_nil, false_iff]
    intro hp
    have := hwf.1 p hp; omega
  | fuel + 1, ps, lo, hwf, hle, hfuel => by
    by_cases hlt : lo < hi
    · cases hfe : firstEnd ps lo hi with
      | none =>
        have hwf' := wf_step_none hwf hfe
        have ih := parseForest_spec hi fuel ps (lo + 1) hwf' (by omega) (by omega)
        simp only [parseForest, hlt, ↓reduceIte, hfe, forestSize, treeSize, forestPairs, treePairs, List.nil_append]
        refine ⟨by omega, fun p => ih.2 p⟩
      | some j =>
        have hm : (lo, j) ∈ ps := (firstEnd_some_iff hwf).mp hfe
        have hjb := hwf.1 (lo, j) hm
        have hwfIn := wf_interior (j := j) hwf
        have hwfFol := wf_following (j := j) hwf
        have ihIn := parseForest_spec j fuel (interior ps lo j) (lo + 1) hwfIn (by omega) (by omega)
        have ihFol := parseForest_spec hi fuel (following ps j) (j + 1) hwfFol (by omega) (by omega)
        simp only [parseForest, hlt, ↓reduceIte, hfe, forestSize, treeSize, forestPairs, treePairs,
          List.cons_append, List.mem_cons, List.mem_append]
        refine ⟨by rw [ihIn.1, ihFol.1]; omega, fun p => ?_⟩
        rw [ihIn.1, show lo + 1 + (j - (lo + 1)) = j by omega,
          show lo + (2 + (j - (lo + 1))) = j + 1 by omega, ihIn.2, ihFol.2]
        constructor
        · rintro (rfl | hp | hp)
          · exact hm
          · exact (List.mem_filter.mp hp).1
          · exact (List.mem_filter.mp hp).1
        · intro hp
          rcases hwf.2 (lo, j) hm p hp with rfl | h1 | h2 | ⟨h3, h4⟩ | ⟨h5, _⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (List.mem_filter.mpr ⟨hp, by simpa using h1⟩))
          · have := hwf.1 p hp; omega
          · exact Or.inr (Or.inl (List.mem_filter.mpr ⟨hp, by simp [h3, h4]⟩))
          · have := hwf.1 p hp; omega
    · have heq : lo = hi := by omega
      subst heq
      refine ⟨by simp [parseForest, forestSize], fun p => ?_⟩
      simp only [parseForest, hlt, ↓reduceIte, forestPairs, List.not_mem_nil, false_iff]
      intro hp
      have := hwf.1 p hp; omega

/-! ### 4.2 Independent checker and total exact solver -/

def hit (B : Pack) (a c : Fin B.pts.length) : Bool :=
  decide ((B.pts.get a, B.pts.get c) ∈ B.pairs)

def truth (B : Pack) (lit : Literal B.pts.length) : Bool :=
  decide (lit.pins.Pairwise (· < ·) ∧ lit.pins.length = lit.step + 1 ∧ 2 ≤ lit.step) &&
    match endp lit with
    | none => false
    | some (a, c) => hit B a c

def matchPairs (B : Pack) (ls : List (Literal B.pts.length)) : Bool :=
  let pos := positives ls
  (pos.all (fun p => hit B p.1 p.2)) &&
    (B.pairs.all (fun q => pos.any (fun p => decide (B.pts.get p.1 = q.1 ∧ B.pts.get p.2 = q.2))))

def check (plan : List NTree) (ls : List (Literal (startPack plan).pts.length)) : Bool :=
  matchPairs (startPack plan) ls &&
    ls.all (fun lit => truth (startPack plan) lit == lit.sign)

structure Solution (n : ℕ) where
  plan : List NTree
  width : n = (startPack plan).pts.length

def solve {n : ℕ} (ls : List (Literal n)) : Option (Solution n) :=
  let p := parse ls
  if h : n = (startPack p).pts.length then
    if check p (ls.map (resize h)) then some ⟨p, h⟩ else none
  else none

noncomputable def Solution.points {n : ℕ} (s : Solution n) : Fin n → O :=
  fun i => ((startPack s.plan).pts.get (Fin.cast s.width i)).toOrdinal

def Solution.coords {n : ℕ} (s : Solution n) : Fin n → ScaleCoord :=
  fun i => (startPack s.plan).pts.get (Fin.cast s.width i)

/-! ### 4.3 Soundness, pointwise leastness, and rejection completeness -/

theorem startPack_strictMono (plan : List NTree) :
    StrictMono (fun i : Fin (startPack plan).pts.length => ((startPack plan).pts.get i).toOrdinal) := by
  intro i j hij
  have hpw := (allocForest_order none plan).1
  exact List.pairwise_iff_get.mp hpw i j hij

theorem startPack_lt_limit (plan : List NTree) (i : Fin (startPack plan).pts.length) :
    ((startPack plan).pts.get i).toOrdinal < AllFiniteScales.limit :=
  ScaleCoord.toOrdinal_lt_limit _

theorem truth_iff_fact (plan : List NTree) (lit : Literal (startPack plan).pts.length) :
    truth (startPack plan) lit = true ↔
      Fact (lit.pins.map (fun i => ((startPack plan).pts.get i).toOrdinal)) lit.step := by
  let f : Fin (startPack plan).pts.length → O := fun i => ((startPack plan).pts.get i).toOrdinal
  have hmono : StrictMono f := startPack_strictMono plan
  cases hlast : lit.pins.getLast? with
  | none =>
    have hnil : lit.pins = [] := List.getLast?_eq_none_iff.mp hlast
    have hend : endp lit = none := by simp [endp, hnil]
    simp only [truth, hend, Bool.and_false, Bool.false_eq_true, false_iff, hnil, List.map_nil]
    intro hf
    cases hf
  | some c =>
    have hlastMap : (lit.pins.map f).getLast? = some (f c) := by
      rw [List.getLast?_map, hlast]; rfl
    rw [exact_below_limit (startPack_lt_limit plan c) hlastMap]
    cases hhead : lit.pins.head? with
    | none =>
      have hnil : lit.pins = [] := List.head?_eq_none_iff.mp hhead
      rw [hnil] at hlast; simp at hlast
    | some a =>
      have hend : endp lit = some (a, c) := (endp_iff lit a c).mpr ⟨hhead, hlast⟩
      simp only [truth, hend, hit, Bool.and_eq_true, decide_eq_true_eq, ShapeAtSomeScale]
      rw [List.pairwise_map, List.length_map, List.head?_map, hhead]
      constructor
      · rintro ⟨⟨hpw, hlen, hstep⟩, hmem⟩
        refine ⟨hpw.imp (fun {u v} h => hmono h), hlen, hstep, f a, rfl, ?_⟩
        exact (allocForest_pair_iff none plan (List.get_mem _ a) (List.get_mem _ c)).mpr hmem
      · rintro ⟨hpw, hlen, hstep, x, hx, hpair⟩
        simp only [Option.map_some, Option.some.injEq] at hx
        subst hx
        refine ⟨⟨hpw.imp (fun {u v} h => hmono.lt_iff_lt.mp h), hlen, hstep⟩, ?_⟩
        exact (allocForest_pair_iff none plan (List.get_mem _ a) (List.get_mem _ c)).mp hpair

theorem matchPairs_iff (plan : List NTree) (ls : List (Literal (startPack plan).pts.length)) :
    matchPairs (startPack plan) ls = true →
      ∀ p ∈ (startPack plan).pairs, ∃ q ∈ positives ls,
        (startPack plan).pts.get q.1 = p.1 ∧ (startPack plan).pts.get q.2 = p.2 := by
  intro hm p hp
  simp only [matchPairs, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hm
  exact hm.2 p hp

/-- **Soundness:** Every solution returned by `solve` is a valid chart strictly below `ω^(ω²)`
satisfying all positive and negative native literals in `ls`. -/
theorem solve_sound {n : ℕ} {ls : List (Literal n)} {s : Solution n} (hs : solve ls = some s) :
    StrictMono s.points ∧
    (∀ i, s.points i < AllFiniteScales.limit) ∧
    Satisfies s.points ls := by
  dsimp only [solve] at hs
  split at hs
  · next hwidth =>
    split at hs
    · next hchk =>
      simp only [Option.some.injEq] at hs
      subst hs
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        exact startPack_strictMono _ hij
      · intro i
        exact startPack_lt_limit _ _
      · intro lit hlit
        simp only [check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hchk
        have hlit' : resize hwidth lit ∈ ls.map (resize hwidth) := List.mem_map_of_mem hlit
        have htr := hchk.2 _ hlit'
        have hmap : lit.pins.map (Solution.points ⟨parse ls, hwidth⟩) =
            (resize hwidth lit).pins.map (fun i => ((startPack (parse ls)).pts.get i).toOrdinal) := by
          simp [resize, Solution.points, List.map_map, Function.comp_def]
        rw [hmap]
        change Fact ((resize hwidth lit).pins.map (fun i => ((startPack (parse ls)).pts.get i).toOrdinal))
          (resize hwidth lit).step ↔ (resize hwidth lit).sign = true
        rw [← truth_iff_fact, htr]
    · cases hs
  · cases hs

theorem positives_pair_of_sat {n : ℕ} {ls : List (Literal n)} (C : ChartLtLimit n)
    (hsat : Satisfies C.points ls) {a c : Fin n} (hm : (a, c) ∈ positives ls) :
    PairAtSomeScale (C.points a) (C.points c) ∧ a.val + 1 < c.val := by
  obtain ⟨lit, hlit, hep⟩ := List.mem_filterMap.mp hm
  by_cases hsign : lit.sign = true
  · simp only [hsign, ↓reduceIte] at hep
    obtain ⟨ha, hc⟩ := (endp_iff lit a c).mp hep
    have hlast : (lit.pins.map C.points).getLast? = some (C.points c) := by
      rw [List.getLast?_map, hc]; rfl
    have hf : Fact (lit.pins.map C.points) lit.step := (hsat lit hlit).mpr hsign
    obtain ⟨hpw, hlen, hstep, x, hx, hpair⟩ := (exact_below_limit (C.cap c) hlast).mp hf
    rw [List.head?_map, ha] at hx
    simp only [Option.map_some, Option.some.injEq] at hx
    subst hx
    have hsorted : lit.pins.Pairwise (· < ·) := (List.pairwise_map.mp hpw).imp C.inc.lt_iff_lt.mp
    have hsz : 3 ≤ lit.pins.length := by simp only [List.length_map] at hlen; omega
    have h0 : lit.pins[0]'(by omega) = a := (List.getElem?_eq_some_iff.mp (by rwa [← List.head?_eq_getElem?])).2
    have h1 : lit.pins[lit.pins.length - 1]'(by omega) = c :=
      (List.getElem?_eq_some_iff.mp (by rwa [← List.getLast?_eq_getElem?])).2
    have h01 : lit.pins[0]'(by omega) < lit.pins[1]'(by omega) :=
      List.pairwise_iff_getElem.mp hsorted 0 1 (by omega) (by omega) (by omega)
    have h12 : lit.pins[1]'(by omega) < lit.pins[lit.pins.length - 1]'(by omega) :=
      List.pairwise_iff_getElem.mp hsorted 1 (lit.pins.length - 1) (by omega) (by omega) (by omega)
    rw [h0] at h01; rw [h1] at h12
    exact ⟨hpair, by omega⟩
  · simp [hsign] at hep

/-- **Pointwise leastness:** Every solution returned by `solve` is pointwise `≤` every native
chart strictly below `ω^(ω²)` satisfying the same signed literals. -/
theorem solve_least {n : ℕ} {ls : List (Literal n)} {s : Solution n} (hs : solve ls = some s)
    (C : ChartLtLimit n) (hsat : Satisfies C.points ls) :
    ∀ i : Fin n, s.points i ≤ C.points i := by
  dsimp only [solve] at hs
  split at hs
  · next hwidth =>
    split at hs
    · next hchk =>
      simp only [Option.some.injEq] at hs
      subst hs
      let plan := parse ls
      have hlen_pts : (startPack plan).pts.length = forestSize plan := allocForest_length none plan
      have hlen : n = forestSize plan := hwidth.trans hlen_pts
      let f : ℕ → O := fun k => if hk : k < n then C.points ⟨k, hk⟩ else 0
      have hinc : ∀ a b, 0 ≤ a → a < b → b < 0 + forestSize plan → f a < f b := by
        intro a b _ hab hb
        have ha : a < n := by omega
        have hb' : b < n := by omega
        simp only [f, ha, hb', ↓reduceDIte]
        exact C.inc (show (⟨a, ha⟩ : Fin n) < ⟨b, hb'⟩ from hab)
      have hpairs : ∀ p ∈ forestPairs 0 plan, PairAtSomeScale (f p.1) (f p.2) := by
        intro p hp
        have hb := forestPairs_bounds 0 plan p hp
        have hi : p.1 < (startPack plan).pts.length := by omega
        have hj : p.2 < (startPack plan).pts.length := by omega
        have hmem : ((startPack plan).pts[p.1]'hi, (startPack plan).pts[p.2]'hj) ∈ (startPack plan).pairs :=
          (allocForest_index_pair_iff none 0 plan p.1 p.2 hi hj).mpr (by simpa using hp)
        have hmp := matchPairs_iff plan (ls.map (resize hwidth)) (Bool.and_eq_true _ _ |>.mp hchk).1
        obtain ⟨q, hq, hq1, hq2⟩ := hmp _ hmem
        have hq1_idx : q.1.val = p.1 := by
          have heq := pairwise_toOrdinal_inj (allocForest_order none plan).1
            (List.get_mem _ q.1) (List.getElem_mem hi) (congrArg ScaleCoord.toOrdinal hq1)
          have hpw := (allocForest_order none plan).1
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact (List.pairwise_iff_getElem.mp hpw q.1.val p.1 q.1.isLt hi hlt).ne
              (congrArg ScaleCoord.toOrdinal hq1)
          · exact (List.pairwise_iff_getElem.mp hpw p.1 q.1.val hi q.1.isLt hgt).ne'
              (congrArg ScaleCoord.toOrdinal hq1)
        have hq2_idx : q.2.val = p.2 := by
          have hpw := (allocForest_order none plan).1
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact (List.pairwise_iff_getElem.mp hpw q.2.val p.2 q.2.isLt hj hlt).ne
              (congrArg ScaleCoord.toOrdinal hq2)
          · exact (List.pairwise_iff_getElem.mp hpw p.2 q.2.val hj q.2.isLt hgt).ne'
              (congrArg ScaleCoord.toOrdinal hq2)
        -- Map `q` back to `positives ls`
        obtain ⟨lit', hlit', hep'⟩ := List.mem_filterMap.mp hq
        obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp hlit'
        have hq_orig : (Fin.cast hwidth.symm q.1, Fin.cast hwidth.symm q.2) ∈ positives ls := by
          apply List.mem_filterMap.mpr
          refine ⟨lit, hlit, ?_⟩
          by_cases hsign : lit.sign = true
          · simp only [resize, hsign, ↓reduceIte] at hep' ⊢
            obtain ⟨ha', hc'⟩ := (endp_iff _ q.1 q.2).mp hep'
            rw [List.head?_map] at ha'; rw [List.getLast?_map] at hc'
            obtain ⟨a0, ha0, hcast_a⟩ := Option.map_eq_some_iff.mp ha'
            obtain ⟨c0, hc0, hcast_c⟩ := Option.map_eq_some_iff.mp hc'
            have ea : a0 = Fin.cast hwidth.symm q.1 := by
              ext; simpa using congrArg Fin.val hcast_a
            have ec : c0 = Fin.cast hwidth.symm q.2 := by
              ext; simpa using congrArg Fin.val hcast_c
            exact (endp_iff lit _ _).mpr ⟨ea ▸ ha0, ec ▸ hc0⟩
          · simp [resize, hsign] at hep'
        have hpair := (positives_pair_of_sat C hsat hq_orig).1
        have hp1 : p.1 < n := by omega
        have hp2 : p.2 < n := by omega
        simp only [f, hp1, hp2, ↓reduceDIte]
        have e1 : (⟨p.1, hp1⟩ : Fin n) = Fin.cast hwidth.symm q.1 := by ext; exact hq1_idx.symm
        have e2 : (⟨p.2, hp2⟩ : Fin n) = Fin.cast hwidth.symm q.2 := by ext; exact hq2_idx.symm
        rwa [e1, e2]
      have hle := (allocForest_le_real none 0 plan hinc hpairs (fun _ => trivial)).1
      intro i
      have hi : i.val < (startPack plan).pts.length := by omega
      have hstep := hle i.val hi
      simp only [zero_add, f, i.isLt, ↓reduceDIte] at hstep
      exact hstep
    · cases hs
  · cases hs

theorem rawPairs_wf {n : ℕ} {ls : List (Literal n)} (C : ChartLtLimit n)
    (hsat : Satisfies C.points ls) : Wf (rawPairs ls) 0 n := by
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨⟨a, c⟩, hm, rfl⟩ := List.mem_map.mp hp
    have h := positives_pair_of_sat C hsat hm
    exact ⟨Nat.zero_le _, h.2, c.isLt⟩
  · intro p hp q hq
    obtain ⟨⟨a, c⟩, hm1, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨b, d⟩, hm2, rfl⟩ := List.mem_map.mp hq
    have h1 := (positives_pair_of_sat C hsat hm1).1
    have h2 := (positives_pair_of_sat C hsat hm2).1
    rcases pair_laminar h1 h2 with ⟨eab, ecd⟩ | hlt | hlt | ⟨hlt1, hlt2⟩ | ⟨hlt1, hlt2⟩
    · exact Or.inl (Prod.ext (congrArg Fin.val (C.inc.injective eab))
        (congrArg Fin.val (C.inc.injective ecd)))
    · exact Or.inr (Or.inl (C.inc.lt_iff_lt.mp hlt))
    · exact Or.inr (Or.inr (Or.inl (C.inc.lt_iff_lt.mp hlt)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨C.inc.lt_iff_lt.mp hlt1, C.inc.lt_iff_lt.mp hlt2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨C.inc.lt_iff_lt.mp hlt1, C.inc.lt_iff_lt.mp hlt2⟩)))

/-- **Rejection completeness:** `solve ls = none` if and only if no finite native chart
strictly below `AllFiniteScales.limit = ω^(ω²)` satisfies `ls`. -/
theorem solve_none_iff {n : ℕ} (ls : List (Literal n)) :
    solve ls = none ↔ ¬ ∃ C : ChartLtLimit n, Satisfies C.points ls := by
  constructor
  · rintro hnone ⟨C, hsat⟩
    have hwf := rawPairs_wf C hsat
    have hspec := parseForest_spec n n (rawPairs ls) 0 hwf (Nat.zero_le n) (by omega)
    let plan := parse ls
    have hwidth : n = (startPack plan).pts.length := by
      change n = (allocForest none (parseForest n n (rawPairs ls) 0)).1.pts.length
      rw [allocForest_length, hspec.1]; omega
    have hpos_iff : ∀ (a c : Fin (startPack plan).pts.length),
        hit (startPack plan) a c = true ↔ (a, c) ∈ positives (ls.map (resize hwidth)) := by
      intro a c
      simp only [hit, decide_eq_true_eq]
      have hstep1 := allocForest_index_pair_iff none 0 plan a.val c.val a.isLt c.isLt
      simp only [zero_add] at hstep1
      change ((allocForest none plan).1.pts[a.val]'a.isLt, (allocForest none plan).1.pts[c.val]'c.isLt) ∈
        (allocForest none plan).1.pairs ↔ _
      rw [hstep1]
      change (a.val, c.val) ∈ forestPairs 0 (parseForest n n (rawPairs ls) 0) ↔ _
      rw [hspec.2]
      constructor
      · intro hm
        obtain ⟨⟨a0, c0⟩, hm0, heq⟩ := List.mem_map.mp hm
        obtain ⟨lit, hlit, hep⟩ := List.mem_filterMap.mp hm0
        apply List.mem_filterMap.mpr
        refine ⟨resize hwidth lit, List.mem_map_of_mem hlit, ?_⟩
        by_cases hsign : lit.sign = true
        · simp only [hsign, ↓reduceIte] at hep
          simp only [resize, hsign, ↓reduceIte]
          obtain ⟨ha0, hc0⟩ := (endp_iff lit a0 c0).mp hep
          have ea : Fin.cast hwidth a0 = a := by ext; exact (Prod.mk.inj heq).1
          have ec : Fin.cast hwidth c0 = c := by ext; exact (Prod.mk.inj heq).2
          exact (endp_iff _ a c).mpr ⟨by rw [List.head?_map, ha0]; simp [ea],
            by rw [List.getLast?_map, hc0]; simp [ec]⟩
        · simp [hsign] at hep
      · intro hm
        obtain ⟨lit', hlit', hep'⟩ := List.mem_filterMap.mp hm
        obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp hlit'
        by_cases hsign : lit.sign = true
        · simp only [resize, hsign, ↓reduceIte] at hep'
          obtain ⟨ha', hc'⟩ := (endp_iff _ a c).mp hep'
          rw [List.head?_map] at ha'; rw [List.getLast?_map] at hc'
          obtain ⟨a0, ha0, hca⟩ := Option.map_eq_some_iff.mp ha'
          obtain ⟨c0, hc0, hcc⟩ := Option.map_eq_some_iff.mp hc'
          have hm0 : (a0, c0) ∈ positives ls :=
            List.mem_filterMap.mpr ⟨lit, hlit, by simp [hsign, (endp_iff lit a0 c0).mpr ⟨ha0, hc0⟩]⟩
          exact List.mem_map.mpr ⟨(a0, c0), hm0, Prod.ext (congrArg Fin.val hca) (congrArg Fin.val hcc)⟩
        · simp [resize, hsign] at hep'
    have hchk : check plan (ls.map (resize hwidth)) = true := by
      unfold check
      rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · unfold matchPairs
        rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
        refine ⟨fun p hp => (hpos_iff p.1 p.2).mpr hp, fun q hq => ?_⟩
        obtain ⟨_, ha, hc⟩ := (allocForest_pairs_spec none plan).1 q hq
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
        have hi' : (startPack plan).pts.get i = q.1 := hi
        have hj' : (startPack plan).pts.get j = q.2 := hj
        have hhit : hit (startPack plan) i j = true := by
          simp only [hit, decide_eq_true_eq, hi', hj']; exact hq
        exact List.any_eq_true.mpr ⟨(i, j), (hpos_iff i j).mp hhit, decide_eq_true ⟨hi', hj'⟩⟩
      · rw [List.all_eq_true]
        intro lit' hlit'
        obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp hlit'
        apply beq_iff_eq.mpr
        have htruth_eq : truth (startPack plan) (resize hwidth lit) = true ↔
            Fact (lit.pins.map C.points) lit.step := by
          cases hlast : lit.pins.getLast? with
          | none =>
            have hnil : lit.pins = [] := List.getLast?_eq_none_iff.mp hlast
            have hend : endp (resize hwidth lit) = none := by simp [endp, resize, hnil]
            simp only [truth, hend, Bool.and_false, Bool.false_eq_true, false_iff, hnil, List.map_nil]
            intro hf; cases hf
          | some c0 =>
            have hlastC : (lit.pins.map C.points).getLast? = some (C.points c0) := by
              rw [List.getLast?_map, hlast]; rfl
            rw [exact_below_limit (C.cap c0) hlastC]
            cases hhead : lit.pins.head? with
            | none =>
              have hnil : lit.pins = [] := List.head?_eq_none_iff.mp hhead
              rw [hnil] at hlast; simp at hlast
            | some a0 =>
              have hend : endp (resize hwidth lit) = some (Fin.cast hwidth a0, Fin.cast hwidth c0) :=
                (endp_iff _ _ _).mpr ⟨by rw [resize, List.head?_map, hhead]; rfl,
                  by rw [resize, List.getLast?_map, hlast]; rfl⟩
              unfold truth
              rw [hend]
              simp only [Bool.and_eq_true, decide_eq_true_eq, ShapeAtSomeScale,
                resize, List.pairwise_map, List.length_map, List.head?_map, hhead]
              rw [hpos_iff]
              constructor
              · rintro ⟨⟨hpw, hlen, hstep⟩, hmem⟩
                have hm0 : (a0, c0) ∈ positives ls := by
                  obtain ⟨lit2', hlit2', hep2'⟩ := List.mem_filterMap.mp hmem
                  obtain ⟨lit2, hlit2, rfl⟩ := List.mem_map.mp hlit2'
                  by_cases hs2 : lit2.sign = true
                  · simp only [resize, hs2, ↓reduceIte] at hep2'
                    obtain ⟨ha2, hc2⟩ := (endp_iff _ _ _).mp hep2'
                    rw [List.head?_map] at ha2; rw [List.getLast?_map] at hc2
                    obtain ⟨u, hu, hcu⟩ := Option.map_eq_some_iff.mp ha2
                    obtain ⟨v, hv, hcv⟩ := Option.map_eq_some_iff.mp hc2
                    have eu : u = a0 := Fin.cast_injective hwidth hcu
                    have ev : v = c0 := Fin.cast_injective hwidth hcv
                    exact List.mem_filterMap.mpr ⟨lit2, hlit2,
                      by simp [hs2, (endp_iff lit2 a0 c0).mpr ⟨eu ▸ hu, ev ▸ hv⟩]⟩
                  · simp [resize, hs2] at hep2'
                exact ⟨hpw.imp (fun {u v} h => C.inc h), hlen, hstep,
                  C.points a0, rfl, (positives_pair_of_sat C hsat hm0).1⟩
              · rintro ⟨hpw, hlen, hstep, x, hx, hpair⟩
                simp only [Option.map_some, Option.some.injEq] at hx
                subst hx
                have hsign : lit.sign = true :=
                  (hsat lit hlit).mp ((exact_below_limit (C.cap c0) hlastC).mpr
                    ⟨List.pairwise_map.mpr hpw, by simpa using hlen, hstep,
                      C.points a0, by rw [List.head?_map, hhead]; rfl, hpair⟩)
                refine ⟨⟨hpw.imp (fun {u v} h => C.inc.lt_iff_lt.mp h),
                  hlen, hstep⟩, ?_⟩
                exact List.mem_filterMap.mpr ⟨resize hwidth lit, List.mem_map_of_mem hlit,
                  by rw [if_pos (by simp [resize, hsign]), hend]⟩
        cases hsign : lit.sign with
        | true =>
          simp only [resize, hsign]
          exact htruth_eq.mpr ((hsat lit hlit).mpr hsign)
        | false =>
          cases ht : truth (startPack plan) (resize hwidth lit) with
          | false => simp [resize, hsign]
          | true =>
            have hbad := (hsat lit hlit).mp (htruth_eq.mp ht)
            simp [hsign] at hbad
    unfold solve at hnone
    rw [dif_pos hwidth, if_pos hchk] at hnone
    cases hnone
  · intro hno
    cases hs : solve ls with
    | none => rfl
    | some s =>
      obtain ⟨hinc, hcap, hsat⟩ := solve_sound hs
      exact (hno ⟨⟨s.points, hinc, hcap⟩, hsat⟩).elim

/-! ## 5. Executable depth-3, depth-4, and negative-rejection checks (`by decide`) -/

/-- Depth-3 nested positive diagram (7 pins: `(0,6)` enclosing `(1,5)` enclosing `(2,4)` with center `3`):
impossible in the two-scale cutoff `ω^(ω·3)`, solved exactly at scale 2 (`ω^(ω·3)`). -/
def depth3Literals : List (Literal 7) :=
  [ ⟨[⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩], 2, true⟩,
    ⟨[⟨1, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩], 2, true⟩,
    ⟨[⟨0, by omega⟩, ⟨1, by omega⟩, ⟨6, by omega⟩], 2, true⟩,
    ⟨[⟨0, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩], 2, false⟩ ]

/-- Depth-4 nested positive diagram (9 pins: `(0,8) ⊃ (1,7) ⊃ (2,6) ⊃ (3,5)` with center `4`):
requires scale 3 (`ω^(ω·4)`). -/
def depth4Literals : List (Literal 9) :=
  [ ⟨[⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩], 2, true⟩,
    ⟨[⟨2, by omega⟩, ⟨3, by omega⟩, ⟨6, by omega⟩], 2, true⟩,
    ⟨[⟨1, by omega⟩, ⟨2, by omega⟩, ⟨7, by omega⟩], 2, true⟩,
    ⟨[⟨0, by omega⟩, ⟨1, by omega⟩, ⟨8, by omega⟩], 2, true⟩ ]

/-- Crossing intervals `(0,3)` and `(1,4)` — rejected as unrealizable below `ω^(ω²)`. -/
def crossingLiterals : List (Literal 5) :=
  [ ⟨[⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩], 2, true⟩,
    ⟨[⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩], 2, true⟩ ]

/-- Contradictory negative literal: forces `(0,2)` via `[0,1,2]` while forbidding `[0,1,2]`. -/
def contradictoryLiterals : List (Literal 3) :=
  [ ⟨[⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩], 2, true⟩,
    ⟨[⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩], 2, false⟩ ]

theorem depth3_solved : (solve depth3Literals).isSome = true := by decide
theorem depth4_solved : (solve depth4Literals).isSome = true := by decide
theorem crossing_rejected : solve crossingLiterals = none := by decide
theorem contradictory_rejected : solve contradictoryLiterals = none := by decide

theorem depth3_top_coord :
    (solve depth3Literals).map (fun s => s.coords ⟨6, by omega⟩) =
      some ⟨[0, 0, 2], 0⟩ := by decide

theorem depth4_top_coord :
    (solve depth4Literals).map (fun s => s.coords ⟨8, by omega⟩) =
      some ⟨[0, 0, 0, 2], 0⟩ := by decide

/-- Unconditional unrealizability of crossing intervals below `ω^(ω²)` by `decide` + `solve_none_iff`. -/
theorem crossing_unrealizable : ¬ ∃ C : ChartLtLimit 5, Satisfies C.points crossingLiterals :=
  (solve_none_iff crossingLiterals).mp crossing_rejected

/-- Unconditional realizability and exact leastness of the depth-4 diagram (`ω^(ω·4)·2`). -/
theorem depth4_realizable : ∃ C : ChartLtLimit 9, Satisfies C.points depth4Literals := by
  cases hs : solve depth4Literals with
  | none =>
    have h := depth4_solved
    rw [hs] at h; cases h
  | some s =>
    obtain ⟨hinc, hcap, hsat⟩ := solve_sound hs
    exact ⟨⟨s.points, hinc, hcap⟩, hsat⟩

end LogicUnity.CrossRepo.ReflectionAllFiniteScalesSignedSolver

#print axioms LogicUnity.CrossRepo.ReflectionAllFiniteScalesSignedSolver.solve_sound
#print axioms LogicUnity.CrossRepo.ReflectionAllFiniteScalesSignedSolver.solve_least
#print axioms LogicUnity.CrossRepo.ReflectionAllFiniteScalesSignedSolver.solve_none_iff
#print axioms LogicUnity.CrossRepo.ReflectionAllFiniteScalesSignedSolver.depth3_top_coord
#print axioms LogicUnity.CrossRepo.ReflectionAllFiniteScalesSignedSolver.depth4_top_coord
#print axioms LogicUnity.CrossRepo.ReflectionAllFiniteScalesSignedSolver.crossing_unrealizable
#print axioms LogicUnity.CrossRepo.ReflectionAllFiniteScalesSignedSolver.depth4_realizable
