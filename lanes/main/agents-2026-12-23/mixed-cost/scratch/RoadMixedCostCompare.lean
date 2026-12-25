import RoadMixedCostSize

/-!
# MIXED, COST 3: the comparison makes at most quadratically many calls

`nE k u v` counts the calls that `cmpExprFuel k u v` makes, clause by clause, itself included and with the calls of the two functions on sums. No table is used.

* `nE_le`: at most `2 · |u| · |v|` calls, `|u|` the number of nodes (`Expr.wt`), for every fuel.
* `calls_cmp`: for legal sources over tapes with `ℓ` and `m` rows the comparison makes at most `2 · ℓ · m` calls.
* `calls_tidy`: tidying an expression of a tape with `ℓ` rows makes at most `2 · ℓ + 4 · ℓ³` calls, those of its comparisons included.
-/

namespace LogicUnity.CrossRepo.RoadMixedCost

open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open BOPath.Above.Product
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords

mutual
/-- Calls of the comparison of two expressions. -/
def nE : ℕ → Expr → Expr → ℕ
  | 0, _, _ => 1
  | _ + 1, .seed, _ => 1
  | _ + 1, .move _ _ _ _, .seed => 1
  | k + 1, .move n₁ p₁ q₁ c₁, .move n₂ p₂ q₂ c₂ =>
    let u := Expr.move n₁ p₁ q₁ c₁
    let v := Expr.move n₂ p₂ q₂ c₂
    1 + if n₁ < n₂ then
      nE k p₁ v + match cmpExprFuel k p₁ v with
      | .lt => nE k q₁ v + match cmpExprFuel k q₁ v with
        | .lt => nX k c₁ v
        | _ => 0
      | _ => 0
    else if n₂ < n₁ then
      nE k p₂ u + match cmpExprFuel k p₂ u with
      | .lt => nE k q₂ u + match cmpExprFuel k q₂ u with
        | .lt => nX k c₂ u
        | _ => 0
      | _ => 0
    else
      nE k p₁ p₂ + match cmpExprFuel k p₁ p₂ with
      | .lt => nE k q₁ v + match cmpExprFuel k q₁ v with
        | .lt => nX k c₁ v
        | _ => 0
      | .gt => nE k q₂ u + match cmpExprFuel k q₂ u with
        | .lt => nX k c₂ u
        | _ => 0
      | .eq => nE k q₁ q₂ + match cmpExprFuel k q₁ q₂ with
        | .lt => nX k c₁ v
        | .gt => nX k c₂ u
        | .eq => nC k c₁ c₂
/-- Calls of the comparison of a sum with an expression. -/
def nX : ℕ → Cnf → Expr → ℕ
  | k + 1, (some a, _) :: _, v => 1 + nE k a v
  | _, _, _ => 1
/-- Calls of the comparison of two sums. -/
def nC : ℕ → Cnf → Cnf → ℕ
  | k + 1, (o₁, e₁) :: t₁, (o₂, e₂) :: t₂ =>
    1 + (match o₁, o₂ with
      | some a, some b => nE k a b
      | _, _ => 0) + match cmpHead (cmpExprFuel k) o₁ e₁ o₂ e₂ with
      | .eq => nC k t₁ t₂
      | _ => 0
  | _, _, _ => 1
end

theorem wt_pos (u : Expr) : 1 ≤ u.wt := by cases u <;> simp only [Expr.wt] <;> omega

/-- The count for one side: three disjoint parts of `u` against `v`. -/
theorem arith {p q c v x y z : ℕ} (hv : 1 ≤ v) (hx : x ≤ 2 * p * v) (hy : y ≤ 2 * q * v) (hz : z ≤ 1 + 2 * c * v) :
    1 + (x + (y + z)) ≤ 2 * (1 + p + q + c) * v := by nlinarith

theorem count_le (k : ℕ) : (∀ u v, nE k u v ≤ 2 * u.wt * v.wt) ∧ (∀ c v, nX k c v ≤ 1 + 2 * cnfWt c * v.wt) ∧
    ∀ c d, nC k c d ≤ 1 + 2 * cnfWt c * cnfWt d := by
  induction k with
  | zero =>
    refine ⟨fun u v => ?_, fun c v => ?_, fun c d => ?_⟩
    · have := wt_pos u; have := wt_pos v; rw [nE]; nlinarith
    · rw [nX]; exact Nat.le_add_right _ _; simp
    · rw [nC]; exact Nat.le_add_right _ _; simp
  | succ k ih =>
    obtain ⟨e, x, s⟩ := ih
    refine ⟨fun u v => ?_, fun c v => ?_, fun c d => ?_⟩
    · have hu := wt_pos u; have hv := wt_pos v
      rcases u with _ | ⟨n₁, p₁, q₁, c₁⟩
      · rw [nE]; nlinarith
      rcases v with _ | ⟨n₂, p₂, q₂, c₂⟩
      · rw [nE]; nlinarith
      have hp1 := e p₁ (.move n₂ p₂ q₂ c₂); have hq1 := e q₁ (.move n₂ p₂ q₂ c₂); have hc1 := x c₁ (.move n₂ p₂ q₂ c₂)
      have hp2 := e p₂ (.move n₁ p₁ q₁ c₁); have hq2 := e q₂ (.move n₁ p₁ q₁ c₁); have hc2 := x c₂ (.move n₁ p₁ q₁ c₁)
      have hpp := e p₁ p₂; have hqq := e q₁ q₂; have hcc := s c₁ c₂
      have wu : (Expr.move n₁ p₁ q₁ c₁).wt = 1 + p₁.wt + q₁.wt + cnfWt c₁ := by rw [Expr.wt]
      have wv : (Expr.move n₂ p₂ q₂ c₂).wt = 1 + p₂.wt + q₂.wt + cnfWt c₂ := by rw [Expr.wt]
      have pp1 : 2 * p₁.wt * p₂.wt ≤ 2 * p₁.wt * (Expr.move n₂ p₂ q₂ c₂).wt := Nat.mul_le_mul_left _ (by omega)
      have pp2 : 2 * p₁.wt * p₂.wt ≤ 2 * p₂.wt * (Expr.move n₁ p₁ q₁ c₁).wt := by
        rw [Nat.mul_right_comm 2 p₁.wt, Nat.mul_assoc, Nat.mul_assoc]; rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      have qq1 : 2 * q₁.wt * q₂.wt ≤ 2 * q₁.wt * (Expr.move n₂ p₂ q₂ c₂).wt := Nat.mul_le_mul_left _ (by omega)
      have qq2 : 2 * q₁.wt * q₂.wt ≤ 2 * q₂.wt * (Expr.move n₁ p₁ q₁ c₁).wt := by
        rw [Nat.mul_right_comm 2 q₁.wt]; exact Nat.mul_le_mul_left _ (by omega)
      have cc1 : 2 * cnfWt c₁ * cnfWt c₂ ≤ 2 * cnfWt c₁ * (Expr.move n₂ p₂ q₂ c₂).wt := Nat.mul_le_mul_left _ (by omega)
      have left : ∀ {a b c}, a ≤ 2 * p₁.wt * (Expr.move n₂ p₂ q₂ c₂).wt → b ≤ 2 * q₁.wt * (Expr.move n₂ p₂ q₂ c₂).wt →
          c ≤ 1 + 2 * cnfWt c₁ * (Expr.move n₂ p₂ q₂ c₂).wt → 1 + (a + (b + c)) ≤ 2 * (Expr.move n₁ p₁ q₁ c₁).wt * (Expr.move n₂ p₂ q₂ c₂).wt := by
        intro a b c h1 h2 h3; have := arith hv h1 h2 h3; rwa [← wu] at this
      have right : ∀ {a b c}, a ≤ 2 * p₂.wt * (Expr.move n₁ p₁ q₁ c₁).wt → b ≤ 2 * q₂.wt * (Expr.move n₁ p₁ q₁ c₁).wt →
          c ≤ 1 + 2 * cnfWt c₂ * (Expr.move n₁ p₁ q₁ c₁).wt → 1 + (a + (b + c)) ≤ 2 * (Expr.move n₁ p₁ q₁ c₁).wt * (Expr.move n₂ p₂ q₂ c₂).wt := by
        intro a b c h1 h2 h3; have := arith hu h1 h2 h3; rw [← wv] at this; rwa [Nat.mul_right_comm]
      have z : ∀ m : ℕ, 0 ≤ m := Nat.zero_le
      simp only [nE]
      split
      · split
        · split
          · exact left hp1 hq1 hc1
          · exact left hp1 hq1 (z _)
        · exact left (b := 0) (c := 0) hp1 (z _) (z _)
      · split
        · split
          · split
            · exact right hp2 hq2 hc2
            · exact right hp2 hq2 (z _)
          · exact right (b := 0) (c := 0) hp2 (z _) (z _)
        · split
          · split
            · exact left (hpp.trans pp1) hq1 hc1
            · exact left (hpp.trans pp1) hq1 (z _)
          · split
            · exact right (hpp.trans pp2) hq2 hc2
            · exact right (hpp.trans pp2) hq2 (z _)
          · split
            · exact left (hpp.trans pp1) (hqq.trans qq1) hc1
            · exact right (hpp.trans pp2) (hqq.trans qq2) hc2
            · exact left (hpp.trans pp1) (hqq.trans qq1) (hcc.trans (Nat.add_le_add_left cc1 _))
    · rcases c with _ | ⟨⟨_ | a, f⟩, t⟩
      · simp only [nX]; exact Nat.le_add_right _ _
      · simp only [nX]; exact Nat.le_add_right _ _
      · have := e a v; simp only [nX, cnfWt]; nlinarith [Nat.zero_le (cnfWt t * v.wt)]
    · rcases c with _ | ⟨⟨o₁, e₁⟩, t₁⟩
      · simp only [nC]; exact Nat.le_add_right _ _
      rcases d with _ | ⟨⟨o₂, e₂⟩, t₂⟩
      · simp only [nC]; exact Nat.le_add_right _ _
      have h := s t₁ t₂
      have h' : (match cmpHead (cmpExprFuel k) o₁ e₁ o₂ e₂ with
        | .eq => nC k t₁ t₂
        | _ => 0) ≤ 1 + 2 * cnfWt t₁ * cnfWt t₂ := by split; exacts [h, Nat.zero_le _]
      simp only [nC]
      rcases o₁ with _ | a <;> rcases o₂ with _ | b <;> simp only [cnfWt]
      · nlinarith
      · nlinarith [Nat.zero_le (cnfWt t₁ * b.wt)]
      · nlinarith [Nat.zero_le (cnfWt t₂ * a.wt)]
      · have := e a b
        nlinarith [Nat.zero_le (cnfWt t₁ * b.wt), Nat.zero_le (a.wt * cnfWt t₂)]

/-- **At most `2·|u|·|v|` calls.** -/
theorem nE_le (k : ℕ) (u v : Expr) : nE k u v ≤ 2 * u.wt * v.wt := (count_le k).1 u v

/-- The number of nodes is at most the number of rows. -/
theorem wt_le (c : ℕ) (u : Expr) : u.wt ≤ el c u := by
  induction u using el.induct (c := c) (motive_2 := fun L s => 1 ≤ L → cnfWt s ≤ eS c L s) with
  | case1 => rw [Expr.wt, el]; omega
  | case2 j a b s ha hb hs => have := hs (by omega); rw [Expr.wt, el]; omega
  | case3 => rw [cnfWt]; exact Nat.zero_le _
  | case4 L e t h => rename_i l; have := h l; rw [cnfWt, eS]; omega
  | case5 L u e t hu ht => rename_i l; have := ht l; rw [cnfWt, eS]; omega

variable {T : ℕ → Pat} {p q : Mixed}

theorem wt_rows (g : Segment T) (l : p.legal) : (p.toExpr 0).wt ≤ (p.rows T).length := by
  have := el_expr (T 5).length l 0
  rw [Nat.mul_zero, Nat.add_zero] at this
  rw [rows_len g]; exact (wt_le _ _).trans this

/-- **The comparison of two sources makes at most `2·ℓ·m` calls**, `ℓ` and `m` the numbers of rows. -/
theorem calls_cmp (g : Segment T) (l : p.legal) (m : q.legal) :
    nE ((p.toExpr 0).wt + (q.toExpr 0).wt + 1) (p.toExpr 0) (q.toExpr 0) ≤ 2 * (p.rows T).length * (q.rows T).length :=
  (nE_le _ _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (wt_rows g l)) (wt_rows g m))

/-! ### Tidying -/

theorem wt_leading (s : Cnf) : (leading s).wt ≤ 1 + cnfWt s := by
  rcases s with _ | ⟨⟨_ | u, e⟩, t⟩
  · change Expr.wt .seed ≤ _; rw [Expr.wt]; omega
  · change Expr.wt .seed ≤ _; rw [Expr.wt]; omega
  · rw [leading, cnfWt]; omega

/-- Calls of `cmpExpr`. -/
def nCmp (u v : Expr) : ℕ := nE (u.wt + v.wt + 1) u v

mutual
/-- Calls of `tidy`, those of its comparisons included. -/
def nT : Expr → ℕ
  | .seed => 1
  | .move i a b s =>
    let w := Expr.move i (tidy a) (tidy b) (tidySum s)
    1 + nT a + nT b + nTs s + (nCmp w (tidy b) + if cmpExpr w (tidy b) = .eq then 0 else nCmp w (leading (tidySum s)))
def nTs : Cnf → ℕ
  | [] => 1
  | (none, _) :: s => 1 + nTs s
  | (some a, _) :: s => 1 + nT a + nTs s
end

theorem tidy_wt (u : Expr) : (tidy u).wt ≤ u.wt := by
  induction u using tidy.induct (motive_2 := fun s => cnfWt (tidySum s) ≤ cnfWt s) with
  | case1 => exact le_rfl
  | case2 i a b s ha hb hs =>
    have := wt_leading (tidySum s)
    rw [tidy]; unfold collapse; dsimp only
    split
    · rw [Expr.wt]; omega
    · split <;> rw [Expr.wt]
      · omega
      · rw [Expr.wt]; omega
  | case3 => exact le_rfl
  | case4 e t h => rw [tidySum, cnfWt, cnfWt]; omega
  | case5 u e t hu ht => rw [tidySum, cnfWt, cnfWt]; omega

theorem tidySum_wt (s : Cnf) : cnfWt (tidySum s) ≤ cnfWt s := by
  induction s with
  | nil => exact le_rfl
  | cons z t h =>
    obtain ⟨_ | u, e⟩ := z
    · rw [tidySum, cnfWt, cnfWt]; omega
    · have := tidy_wt u; rw [tidySum, cnfWt, cnfWt]; omega

/-- **Tidying makes at most cubically many calls.** -/
theorem nT_le (N : ℕ) (u : Expr) : u.wt ≤ N → nT u ≤ u.wt * (2 + 4 * N * N) := by
  induction u using tidy.induct (motive_2 := fun s => cnfWt s ≤ N → nTs s ≤ 1 + cnfWt s * (2 + 4 * N * N)) with
  | case1 => intro _; rw [nT, Expr.wt]; omega
  | case2 i a b s ha hb hs =>
    intro h
    have hw : (Expr.move i (tidy a) (tidy b) (tidySum s)).wt ≤ N := by
      have := tidy_wt a; have := tidy_wt b; have := tidySum_wt s
      rw [Expr.wt] at h ⊢; omega
    have hb' : (tidy b).wt ≤ N := by have := tidy_wt b; rw [Expr.wt] at h; omega
    have hl : (leading (tidySum s)).wt ≤ N := by have := wt_leading (tidySum s); have := tidySum_wt s; rw [Expr.wt] at h; omega
    have c1 : nCmp (.move i (tidy a) (tidy b) (tidySum s)) (tidy b) ≤ 2 * N * N :=
      (nE_le _ _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hw) hb')
    have c2 : (if cmpExpr (.move i (tidy a) (tidy b) (tidySum s)) (tidy b) = .eq then 0 else
        nCmp (.move i (tidy a) (tidy b) (tidySum s)) (leading (tidySum s))) ≤ 2 * N * N := by
      split
      · exact Nat.zero_le _
      · exact (nE_le _ _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hw) hl)
    rw [Expr.wt] at h
    have ha := ha (by omega); have hb := hb (by omega); have hs := hs (by omega)
    simp only [nT]
    rw [Expr.wt]
    generalize Expr.wt a = x at *; generalize Expr.wt b = y at *; generalize cnfWt s = z at *
    have : (1 + x + y + z) * (2 + 4 * N * N) = 2 + 4 * N * N + x * (2 + 4 * N * N) + y * (2 + 4 * N * N) + z * (2 + 4 * N * N) := by ring
    have e : 4 * N * N = 2 * N * N + 2 * N * N := by ring
    omega
  | case3 => rename_i h; rw [nTs]; omega
  | case4 e t h =>
    rename_i l; rw [cnfWt] at l ⊢
    have := h (by omega); rw [nTs, Nat.add_mul]; omega
  | case5 u e t hu ht =>
    rename_i l; rw [cnfWt] at l ⊢
    have := hu (by omega); have := ht (by omega); rw [nTs, Nat.add_mul, Nat.add_mul]; omega

/-- **Tidying the expression of a tape with `ℓ` rows makes at most `2ℓ + 4ℓ³` calls.** -/
theorem calls_tidy (g : Segment T) (l : p.legal) :
    nT (p.toExpr 0) ≤ (p.rows T).length * (2 + 4 * (p.rows T).length * (p.rows T).length) :=
  (nT_le _ _ (wt_rows g l)).trans (Nat.mul_le_mul_right _ (wt_rows g l))

#print axioms calls_cmp
#print axioms calls_tidy

end LogicUnity.CrossRepo.RoadMixedCost
