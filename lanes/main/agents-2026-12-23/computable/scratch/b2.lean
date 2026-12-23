/-- The writer writeExprQ: two functions that call each other. -/
theorem r_writeExprQ_two {T : γ → ℕ → Pat} (h : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => T p.1 p.2) :
    RC F (fun p : γ × PointerCover.Stack.Expr × ℕ => I p.1) (fun p => R p.1) (fun p => (Walk.writeExprQ (T p.1) p.2.1).run p.2.2) ∧
    RC F (fun p : γ × PointerCover.Stack.Cnf × ℕ => I p.1) (fun p => R p.1) fun p => (Walk.writeSumQ (T p.1) p.2.1).run p.2.2 :=
  fix_two (fun p => tsz p.2.1) (fun p => tsz p.2.1) (by rel_mut) (by rel_mut)
@[rcomb] theorem r_writeExprQ {T : γ → ℕ → Pat} {e : γ → PointerCover.Stack.Expr} {n : γ → ℕ} (h : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => T p.1 p.2) (he : RC F I R e) (hn : RC F I R n) :
    RC F I R fun c => (Walk.writeExprQ (T c) (e c)).run (n c) := (r_writeExprQ_two h).1.sub (RC.id.pair (he.pair hn)) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem r_writeSumQ {T : γ → ℕ → Pat} {e : γ → PointerCover.Stack.Cnf} {n : γ → ℕ} (h : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => T p.1 p.2) (he : RC F I R e) (hn : RC F I R n) :
    RC F I R fun c => (Walk.writeSumQ (T c) (e c)).run (n c) := (r_writeExprQ_two h).2.sub (RC.id.pair (he.pair hn)) (fun _ h => h) fun _ _ _ h => h
