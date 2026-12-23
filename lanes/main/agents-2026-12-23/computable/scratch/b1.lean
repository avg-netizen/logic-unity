/-- The comparison of normal terms: three functions with a budget that call each other. -/
theorem cmp_three : (Computable fun p : ℕ × PointerCover.Stack.Expr × PointerCover.Stack.Expr => PointerCover.Stack.cmpExprFuel p.1 p.2.1 p.2.2) ∧
    (Computable fun p : ℕ × PointerCover.Stack.Cnf × PointerCover.Stack.Expr => PointerCover.Stack.cmpCnfExprFuel p.1 p.2.1 p.2.2) ∧
    Computable fun p : ℕ × PointerCover.Stack.Cnf × PointerCover.Stack.Cnf => PointerCover.Stack.cmpCnfFuel p.1 p.2.1 p.2.2 := by
  have h := fix_three (F:=fun _ : Unit => ()) (I1:=fun _ => True) (I2:=fun _ => True) (I3:=fun _ => True) (R1:=fun _ _ => True) (R2:=fun _ _ => True) (R3:=fun _ _ => True)
    (f:=fun p : ℕ × PointerCover.Stack.Expr × PointerCover.Stack.Expr => PointerCover.Stack.cmpExprFuel p.1 p.2.1 p.2.2)
    (g:=fun p : ℕ × PointerCover.Stack.Cnf × PointerCover.Stack.Expr => PointerCover.Stack.cmpCnfExprFuel p.1 p.2.1 p.2.2)
    (k:=fun p : ℕ × PointerCover.Stack.Cnf × PointerCover.Stack.Cnf => PointerCover.Stack.cmpCnfFuel p.1 p.2.1 p.2.2)
    (fun p => p.1) (fun p => p.1) (fun p => p.1) (by rel_mut) (by rel_mut) (by rel_mut)
  exact ⟨RC.plain h.1,RC.plain h.2.1,RC.plain h.2.2⟩
@[rcomp] theorem c_cmpExprFuel : Computable fun p : ℕ × PointerCover.Stack.Expr × PointerCover.Stack.Expr => PointerCover.Stack.cmpExprFuel p.1 p.2.1 p.2.2 := cmp_three.1
@[rcomp] theorem c_cmpCnfExprFuel : Computable fun p : ℕ × PointerCover.Stack.Cnf × PointerCover.Stack.Expr => PointerCover.Stack.cmpCnfExprFuel p.1 p.2.1 p.2.2 := cmp_three.2.1
@[rcomp] theorem c_cmpCnfFuel : Computable fun p : ℕ × PointerCover.Stack.Cnf × PointerCover.Stack.Cnf => PointerCover.Stack.cmpCnfFuel p.1 p.2.1 p.2.2 := cmp_three.2.2
