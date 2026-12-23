/-! ### Trees, insertions and words: the tapes of the recursive class -/
/-- The piece `m` of a word along the right side. -/
def pk : Calc.Gen.Wd → ℕ → Option Calc.Gen.Wd
  | .cat a _,0 => some a
  | .cat _ b,m+1 => pk b m
  | _,_ => none
/-- What stands after the piece `m`. -/
def tk : Calc.Gen.Wd → ℕ → Option Calc.Gen.Wd
  | .cat _ b,0 => some b
  | .cat _ b,m+1 => tk b m
  | _,_ => none
@[rceq] theorem parts_eq (w : Calc.Gen.Wd) (m j : ℕ) : w.parts m j = (pk w m).elim [] fun a => a.den j := by
  fun_induction pk w m with
  | case1 => rw [Calc.Gen.Wd.parts]; rfl
  | case2 _ _ _ ih => rw [Calc.Gen.Wd.parts,ih]
  | case3 w m h k => rw [Calc.Gen.Wd.parts] <;> first | assumption | rfl
@[rceq] theorem tl_eq (w : Calc.Gen.Wd) (m j : ℕ) : w.tl m j = (tk w m).elim [] fun a => a.den j := by
  fun_induction tk w m with
  | case1 => rw [Calc.Gen.Wd.tl]; rfl
  | case2 _ _ _ ih => rw [Calc.Gen.Wd.tl,ih]
  | case3 w m h k => rw [Calc.Gen.Wd.tl] <;> first | assumption | rfl
theorem pk_sz (w : Calc.Gen.Wd) (m : ℕ) : ∀ {a}, pk w m = some a → tsz a < tsz w := by
  fun_induction pk w m with
  | case1 => intro a h; cases h; simp <;> omega
  | case2 _ _ _ ih => intro a h; have := ih h; simp; omega
  | case3 => intro a h; cases h
theorem tk_sz (w : Calc.Gen.Wd) (m : ℕ) : ∀ {a}, tk w m = some a → tsz a < tsz w := by
  fun_induction tk w m with
  | case1 => intro a h; cases h; simp <;> omega
  | case2 _ _ _ ih => intro a h; have := ih h; simp; omega
  | case3 => intro a h; cases h
@[rcomp] theorem c_pk : Computable fun p : Calc.Gen.Wd × ℕ => pk p.1 p.2 := by comp_rec fun p => p.2
@[rcomp] theorem c_tk : Computable fun p : Calc.Gen.Wd × ℕ => tk p.1 p.2 := by comp_rec fun p => p.2
@[rceq] theorem step_eq (s : Calc.Gen.Sp) (j : ℕ) : s.step j = Calc.Gen.Sp.casesOn (motive_2:=fun _ => Pat) s (BOPath.Above.Product.epsStep j) fun i p q => Calc.Gen.stp i p.rows q.rows j := by
  cases s <;> rw [Calc.Gen.Sp.step]
macro_rules | `(tactic| rc_more $hc) => `(tactic| (have hm := pk_sz _ _ ($hc).2; simp_all <;> omega))
macro_rules | `(tactic| rc_more $hc) => `(tactic| (have hm := tk_sz _ _ ($hc).2; simp_all <;> omega))
theorem den_three : (Computable fun p : Calc.Gen.Tr => p.rows) ∧ (Computable fun p : Calc.Gen.Wd × ℕ => p.1.den p.2) ∧
    Computable fun p : Calc.Gen.Wd × List Calc.Gen.Dir × ℕ => p.1.mkpos p.2.1 p.2.2 := by
  have h := fix_three (F:=fun _ : Unit => ()) (I1:=fun _ => True) (I2:=fun _ => True) (I3:=fun _ => True) (R1:=fun _ _ => True) (R2:=fun _ _ => True) (R3:=fun _ _ => True)
    (f:=fun p : Calc.Gen.Tr => p.rows) (g:=fun p : Calc.Gen.Wd × ℕ => p.1.den p.2) (k:=fun p : Calc.Gen.Wd × List Calc.Gen.Dir × ℕ => p.1.mkpos p.2.1 p.2.2)
    (fun p => tsz p) (fun p => tsz p.1) (fun p => tsz p.1) (by rel_mut) (by rel_mut) (by rel_mut)
  exact ⟨RC.plain h.1,RC.plain h.2.1,RC.plain h.2.2⟩
@[rcomp] theorem c_Tr_rows : Computable fun p : Calc.Gen.Tr => p.rows := den_three.1
@[rcomp] theorem c_Wd_den : Computable fun p : Calc.Gen.Wd × ℕ => p.1.den p.2 := den_three.2.1
@[rcomp] theorem c_Wd_mkpos : Computable fun p : Calc.Gen.Wd × List Calc.Gen.Dir × ℕ => p.1.mkpos p.2.1 p.2.2 := den_three.2.2
