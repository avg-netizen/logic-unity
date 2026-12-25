t=open('Cnt.lean').read()
t=t.replace("      cases h : cmpExprFuel k a v <;> simp [cX","      rcases t with _ | ⟨_, _⟩ <;> cases h : cmpExprFuel k a v <;> simp [cX")
i=t.index("#print axioms count")
t=t[:i]+'''/-- `cmpExpr` with a counter, and `tidy` with one: `collapse` is not counted as a call of its own. -/
def cP (u v : Expr) : M Ordering := cE (u.wt + v.wt + 1) u v
mutual
def cT : Expr → M Expr
  | .seed => tick (ret .seed)
  | .move i a b s => tick <| bnd (cT a) fun a' => bnd (cT b) fun b' => bnd (cS s) fun s' =>
      let w := Expr.move i a' b' s'
      bnd (cP w b') fun r => if r = .eq then ret b' else bnd (cP w (leading s')) fun r' => ret (if r' = .eq then leading s' else w)
def cS : Cnf → M Cnf
  | [] => tick (ret [])
  | (none, f) :: s => tick <| bnd (cS s) fun s' => ret ((none, f) :: s')
  | (some a, f) :: s => tick <| bnd (cT a) fun a' => bnd (cS s) fun s' => ret ((some a', f) :: s')
end
theorem cT_eq (u : Expr) : ∀ n, cT u n = (tidy u, n + nT u) := by
  have p : ∀ u v n, cP u v n = (cmpExpr u v, n + nCmp u v) := fun u v n => (count _).1 u v n
  induction u using tidy.induct (motive_2 := fun s => ∀ n, cS s n = (tidySum s, n + nTs s)) with
  | case1 => intro n; simp [cT, tidy, nT, tick, ret]
  | case2 i a b s ha hb hs =>
    intro n
    by_cases h : cmpExpr (.move i (tidy a) (tidy b) (tidySum s)) (tidy b) = .eq
    · simp [cT, tidy, nT, tick, ret, bnd, ha, hb, hs, p, h, collapse]; omega
    · simp [cT, tidy, nT, tick, ret, bnd, ha, hb, hs, p, h, collapse]; omega
  | case3 => intro n; simp [cS, tidySum, nTs, tick, ret]
  | case4 e t h => intro n; simp [cS, tidySum, nTs, tick, ret, bnd, h]; omega
  | case5 u e t hu ht => intro n; simp [cS, tidySum, nTs, tick, ret, bnd, hu, ht]; omega
#print axioms cT_eq
'''+t[i:]
open('Cnt.lean','w').write(t)
