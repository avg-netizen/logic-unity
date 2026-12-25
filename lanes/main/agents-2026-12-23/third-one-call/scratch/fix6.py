s=open('ThirdRows.lean').read()
s=s.replace("    simpa [List.getElem?_map,List.getElem?_eq_getElem hi,q] using this\n","    dsimp only at this\n    rw [List.getElem?_map,List.getElem?_eq_getElem hi,q] at this\n    exact Option.some.inj this\n")
s=s.replace("; exact congrArg (U[·]?) (Nat.add_sub_cancel_left 3 i)","")
s=s.replace("end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Third\n","""/-! ## All trees -/

theorem TR.op (o : Op) (h : TR U) (k : TR V) : TR (opRows o U V) := by
  cases o with
  | opn => exact h.app k
  | cls => exact h.close k
  | inn => exact (h.app k).close (.node _ _)

theorem TR.rowsTo (a : ℕ) : ∀ n p, TR (rowsTo a p n)
  | 0,_ => .nil
  | n+1,p => (TR.node a p).app (TR.rowsTo a n (p+1))

theorem TR.zr : ∀ (rs : List ℕ) (j : ℕ), TR (Calc.zr rs j)
  | [],_ => .nil
  | r::rs,j => (TR.node r j).app (TR.zr rs (j+1))

theorem TR.high {w : ℕ → ℕ → Pat} {b : ℕ → Pat} (h : ∀ i j, TR (w i j)) (k : ∀ j, TR (b j)) (N j : ℕ) : TR (highS w b N j) := by
  have dn : ∀ (n : ℕ) (A : Pc), (∀ rs i, TR (A rs i)) → ∀ rs i, TR (dnP w n A rs i) := by
    intro n
    induction n with
    | zero => exact fun _ a => a
    | succ n ih => exact fun A a => ih _ fun rs i => (h n _).app (a _ _)
  exact dn _ _ (fun rs i => ((h (N+1) i).app ((k _).app (.zr _ _))).app (.node _ _)) _ _

mutual
theorem TR.tree : ∀ (s : Tr) {D : Desc}, s.desc = some D → TR s.rows
  | .leaf U n, D, h => by rw [Tr.desc] at h; exact .leaf h
  | .src p, D, h => TR.src p
  | .stub U, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ((TR.tree U hE).app (.stub _)).close (.node _ _)
  | .row o U s w, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    exact .op o (TR.tree U hE) ((TR.word w hc).1 _)
  | .big o U X s w, D, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    exact .op o (TR.tree U hE) ((TR.word w hc).1 _)
theorem TR.stepS : ∀ (s : Sp) {k : SKey}, s.key = some k → ∀ j, TR (s.step j)
  | .eps, k, h => TR.eps
  | .ins i p q, k, h => by
    rw [Sp.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
    exact TR.inscribe (TR.atBlock (TR.tree p hp)) (TR.tree q hq) (TR.lifted i TR.eps)
theorem TR.word : ∀ (e : Wd) {D : Desc} {k : SKey} {c : Cnf}, e.inc D k = some c →
    (∀ j, TR (e.den j)) ∧ (∀ i j, TR (e.parts i j)) ∧ ∀ m j, TR (e.tl m j)
  | .one s, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨TR.stepS s hk,fun _ _ => .nil,fun _ _ => .nil⟩
  | .put s X, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Dx,hx,hw⟩ := Option.bind_eq_some_iff.mp hw
    exact ⟨TR.placed (TR.stepS s hk) (TR.tree X hx),fun _ _ => .nil,fun _ _ => .nil⟩
  | .sm s X n, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨TR.placed (TR.stepS s hk) (.small hf),fun _ _ => .nil,fun _ _ => .nil⟩
  | .cat a b, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    have p := TR.word a hx
    have q := TR.word b hy
    refine ⟨fun j => (p.1 j).app (q.1 _),?_,?_⟩
    · rintro (_|i) j
      · exact p.1 j
      · exact q.2.1 i j
    · rintro (_|i) j
      · exact q.1 j
      · exact q.2.2 i j
  | .cap s a, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨TR.cap (TR.word a hx).1,fun _ _ => .nil,fun _ _ => .nil⟩
  | .inn s a, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨fun j => (TR.cap (TR.word a hx).1 j).app (.node _ _),fun _ _ => .nil,fun _ _ => .nil⟩
  | .ptr s a b, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨fun j => (TR.cap (fun j => ((TR.word a hx).1 j).app ((TR.word b hy).1 _)) j).app (.node _ _),fun _ _ => .nil,fun _ _ => .nil⟩
  | .ovr s a X n, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨TR.placed (TR.word a hx).1 (.small hf),fun _ _ => .nil,fun _ _ => .nil⟩
  | .nst s a b d, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨fun j => ((((TR.word a hx).1 _).app ((TR.word b hy).1 _)).app ((((TR.word d hz).1 _).app (.node _ _)).app (.node _ _))).app (.node _ _),
      fun _ _ => .nil,fun _ _ => .nil⟩
  | .hi s w N, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    have p := TR.word w hx
    refine ⟨fun j => ?_,fun _ _ => .nil,fun _ _ => .nil⟩
    rw [Wd.den]
    split
    · exact TR.high p.2.1 (p.2.2 _) N j
    · exact p.1 j
  | .mk s w p v, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    have q := TR.word w hx
    refine ⟨fun j => ?_,fun _ _ => .nil,fun _ _ => .nil⟩
    rw [Wd.den]
    split
    · exact (q.1 j).app (.rowsTo _ _ _)
    · exact q.1 j
end

/-- **The rows of the recursive class**, at every rank: at most 6 entries, except for rows of 7 entries that stand after rows of 5 and 6. -/
theorem class_rows {Q : Pat} (h : TreeIn Q) : Tri 0 0 (lens Q) := by
  obtain ⟨U,rfl,s,rfl,h⟩ := h
  obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
  exact TR.app (U:=stem) (.low (by decide)) (.tree s h)

/-- **One call at most triples the number of rows**, if it ends in the recursive class; no condition on the end or on the rank. -/
theorem class_call {P Q : Pat} (t : TreeIn Q) (v : Valid P) (h : Calc.Unary P Q) : Q.length+7 ≤ 3*P.length := by
  have k := class_rows t
  have l6 : 6 ≤ Q.length := sorry
  obtain ⟨U,rfl,s,rfl,g⟩ := t
  obtain ⟨D,g⟩ := Option.isSome_iff_exists.mp g
  exact call_tri k (s.reads g).block.linked l6 v h

/-- **The lower bound for one call into the class, flat or not.** -/
theorem one_call {f : NONote} (h : Att (.low f)) {P Q : Pat} (t : TreeIn Q) (v : Valid P) (u : Calc.Unary P Q)
    (r : HasRankRaw P (ε_ f.repr)) : 6+wN eC f.1+7 ≤ 3*P.length := by
  have a := (tapeS_good h).2.2.2 Q t (calls_rank (eps_not_succ _) (.single u) r)
  have b := class_call t v u
  omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Third
""")
open('ThirdRows.lean','w').write(s)
