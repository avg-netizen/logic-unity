/-- The tape after the exponents are filled in, with a list instead of nested functions. -/
def dnQ (w : ℕ → ℕ → Pat) (V : Calc.Gen.Pc) : ℕ → ℕ → List ℕ → ℕ → Pat
  | 0,_,rs,i => V rs i
  | r+1,m,rs,i => w m i ++ dnQ w V r (m+1) (i::rs) (i+(w m i).length)
theorem dnQ_app (w : ℕ → ℕ → Pat) (V : Calc.Gen.Pc) : ∀ r m, dnQ w (Calc.Gen.app (Calc.Gen.wordP (w (m+r))) V) r m = dnQ w V (r+1) m
  | 0,m => rfl
  | r+1,m => by
    funext rs i
    rw [dnQ,show m+(r+1) = m+1+r by omega,dnQ_app w V r (m+1)]; rfl
theorem dnQ_eq (w : ℕ → ℕ → Pat) : ∀ k V, Calc.Gen.dnP w k V = dnQ w V k 0
  | 0,V => rfl
  | k+1,V => by rw [Calc.Gen.dnP,dnQ_eq w k,← dnQ_app w V k 0,Nat.zero_add]
@[rceq] theorem dnP_eq (w : ℕ → ℕ → Pat) (k : ℕ) (V : Calc.Gen.Pc) (rs : List ℕ) (i : ℕ) : Calc.Gen.dnP w k V rs i = dnQ w V k 0 rs i := congrFun (congrFun (dnQ_eq w k V) rs) i
