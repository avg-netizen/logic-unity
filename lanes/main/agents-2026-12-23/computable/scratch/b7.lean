/-! ### The sums of the words: the reader of the recursive class -/
/-- The last insertion of a word. -/
def lstS : Calc.Gen.Wd → Option Calc.Gen.Sp
  | .one s => some s
  | .put s _ => some s
  | .sm s _ _ => some s
  | .cat _ b => lstS b
  | .cap s _ => some s
  | .inn s _ => some s
  | .ptr s _ _ => some s
  | .ovr s _ _ _ => some s
  | .nst s _ _ _ => some s
  | .hi s _ _ => some s
  | .mk s _ _ _ => some s
@[rceq] theorem fin_eq (w : Calc.Gen.Wd) (k : Calc.Gen.SKey) : w.fin k = ((lstS w).bind fun s => s.key.map (Calc.Gen.sameS k)).getD false := by
  fun_induction lstS w with
  | case4 a b ih => rw [Calc.Gen.Wd.fin,ih]
  | _ => rw [Calc.Gen.Wd.fin]; rfl
theorem lstS_sz (w : Calc.Gen.Wd) : ∀ {s}, lstS w = some s → tsz s < tsz w := by
  fun_induction lstS w with
  | case4 a b ih => intro s h; have := ih h; simp; omega
  | _ => intro s h; cases h; simp <;> omega
@[rcomp] theorem c_lstS : Computable fun w : Calc.Gen.Wd => lstS w := by comp_rec fun w => tsz w
macro_rules | `(tactic| rc_more $hc) => `(tactic| (have hm := lstS_sz _ ($hc).2; simp_all <;> omega))
theorem desc_three : (Computable fun p : Calc.Gen.Tr => p.desc) ∧ (Computable fun p : Calc.Gen.Sp => p.key) ∧
    Computable fun p : Calc.Gen.Wd × Calc.Gen.Desc × Calc.Gen.SKey => p.1.inc p.2.1 p.2.2 := by
  have h := fix_three (F:=fun _ : Unit => ()) (I1:=fun _ => True) (I2:=fun _ => True) (I3:=fun _ => True) (R1:=fun _ _ => True) (R2:=fun _ _ => True) (R3:=fun _ _ => True)
    (f:=fun p : Calc.Gen.Tr => p.desc) (g:=fun p : Calc.Gen.Sp => p.key) (k:=fun p : Calc.Gen.Wd × Calc.Gen.Desc × Calc.Gen.SKey => p.1.inc p.2.1 p.2.2)
    (fun p => tsz p) (fun p => tsz p) (fun p => tsz p.1) (by rel_mut) (by rel_mut) (by rel_mut)
  exact ⟨RC.plain h.1,RC.plain h.2.1,RC.plain h.2.2⟩
@[rcomp] theorem c_Tr_desc : Computable fun p : Calc.Gen.Tr => p.desc := desc_three.1
@[rcomp] theorem c_Sp_key : Computable fun p : Calc.Gen.Sp => p.key := desc_three.2.1
@[rcomp] theorem c_Wd_inc : Computable fun p : Calc.Gen.Wd × Calc.Gen.Desc × Calc.Gen.SKey => p.1.inc p.2.1 p.2.2 := desc_three.2.2
