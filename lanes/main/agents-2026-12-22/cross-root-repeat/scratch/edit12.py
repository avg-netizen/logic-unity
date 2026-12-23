import re
s=open('RepLaw.lean').read()
a="""  refine (funext fun j => ?_ : (fun j => fr (n+1) L b.1.1 j ++ trR (opens n L j) (0::List.replicate v 0)
    (j+(fr (n+1) L b.1.1 j).length)) = _) ▸ p
"""
if a in s:
    s=s.replace(a,"  refine Eq.mp (congrArg (fun f => Moves f _) (funext fun j => ?_)) p\n"); open('RepLaw.lean','w').write(s)
for f in ['TreeSyn','TreeRead','TreeFast','TreeAll']:
    s=open(f+'.lean').read()
    s=s.replace(".mk _ _ _",".mk _ _ _ _").replace(".mk _ w _",".mk _ w _ _").replace(".mk s w _",".mk s w _ _").replace(".mk s _ _",".mk s _ _ _")
    s=re.sub(r"\.mk (s|s0|_) (w|x) p\b",r".mk \1 \2 p v",s)
    s=s.replace(".mk s2 w' p",".mk s2 w' p v").replace("  | mk s w p =>","  | mk s w p v =>")
    s=s.replace("dpN m","rpN m v").replace("dpN n","rpN n v")
    def rep(a,b,c=1):
        global s
        assert s.count(a)==c,(f,s.count(a),a[:90]); s=s.replace(a,b)
    if f=='TreeSyn':
        rep("import AnyFlat\n","import RepLaw\n")
        rep("  | mk (s : Sp) (w : Wd) (p : List Dir)\n","  | mk (s : Sp) (w : Wd) (p : List Dir) (v : ℕ)\n")
        rep("      fun j => w.den j ++ [nodeRow (w.mkpos p j) (j+(w.den j).length)] else w.den\n","      fun j => w.den j ++ rowsTo (w.mkpos p j) (j+(w.den j).length) (v+1) else w.den\n")
        rep("theorem Wd.mk_den {s : Sp} {w : Wd} {p : List Dir} {m : ℕ}","theorem Wd.mk_den {s : Sp} {w : Wd} {p : List Dir} {v m : ℕ}")
        rep(".den j = w.den j ++ [nodeRow (w.mkpos p j) (j+(w.den j).length)] := by",".den j = w.den j ++ rowsTo (w.mkpos p j) (j+(w.den j).length) (v+1) := by")
        rep("theorem Wd.mk_ext (s : Sp) (w : Wd) (p : List Dir) (j : ℕ)","theorem Wd.mk_ext (s : Sp) (w : Wd) (p : List Dir) (v j : ℕ)")
        rep("Moves.cut n L' b cl","Moves.cuts n v L' b cl",3)
        s=re.sub(r"    rw \[← \(funext fun j => by rw \[ctS,Wd\.mk_den hn,de,pe\] : \(Wd\.mk s w p v\)\.den = ctS n L' b\.1\.1\)\] at mV\n",
          "    have mV := Eq.mp (congrArg (fun f => Moves f _) (funext fun j => by\n      rw [Wd.mk_den hn,de,pe] : _ = (Wd.mk s w p v).den)) mV\n",s)
        rep("(by rw [rpN n v_repr]; exact mV)","mV") if "(by rw [rpN n v_repr]; exact mV)" in s else rep("(by rw [dpN_repr]; exact mV)","mV")
        s=s.replace("dpN_ne n","rpN_ne n v")
        rep("    rw [dpN_repr] at t0\n","")
    if f=='TreeRead':
        rep("""    let a := (S.getLastD ([],0)).1.getD 3 0
    if S = T ++ [nodeRow a (j+T.length)] then (List.range S.length).findSome? fun d =>
      (rdA (rec false) cs D (T.length+1) d none h x.key j T a).bind fun c => fin c (dpN d)
    else none
""","""    let a := (S.getLastD ([],0)).1.getD 3 0
    (List.range S.length).findSome? fun q =>
      let V := S.take q
      let v := S.length-q-1
      if S = V ++ rowsTo a (j+q) (v+1) then (List.range S.length).findSome? fun d =>
        (rdA (rec false) cs D (q+1) d none h x.key j V a).bind fun c => fin c (rpN d v)
      else none
""")
        rep("""  · split at h
    swap
    · cases h
    next er =>
    obtain ⟨d,_,h⟩ := List.exists_of_findSome?_eq_some h
""","""  · obtain ⟨y,hy,h⟩ := List.exists_of_findSome?_eq_some h
    dsimp only at h
    split at h
    swap
    · cases h
    next er =>
    obtain ⟨d,_,h⟩ := List.exists_of_findSome?_eq_some h
""")
        rep("refine ⟨.mk s w p v,by rw [Wd.At]; exact ⟨as,aw⟩,by rw [Wd.mk_den pw,dw,sw]; exact er.symm,?_,","refine ⟨.mk s w p (S.length-y-1),by rw [Wd.At]; exact ⟨as,aw⟩,by\n      rw [Wd.mk_den pw,dw,sw,take_len hy]; exact er.symm,?_,")
        s=s.replace("Wd.mk_ext s w p j","Wd.mk_ext s w p v j").replace("Wd.mk_ext s0 w p j","Wd.mk_ext s0 w p v j")
        rep("""    rw [List.length_append,List.length_singleton] at l lK
    have hd : w.dG p none = some m := hm
""","""    rw [List.length_append,rowsTo_length] at l lK
    have hd : w.dG p none = some m := hm
""")
        rep("""    have sl : ((w.den j ++ [nodeRow (w.mkpos p j) (j+(w.den j).length)]).getLastD ([],0)).1.getD 3 0 =
        w.mkpos p j := by
      have := w.mkpos_ge p j
      rw [List.getLastD_concat,nodeRow,if_neg (by omega)]; rfl
""","""    have sl : ((w.den j ++ rowsTo (w.mkpos p j) (j+(w.den j).length) (v+1)).getLastD ([],0)).1.getD 3 0 =
        w.mkpos p j := by
      have := w.mkpos_ge p j
      rw [rowsTo_last,← List.append_assoc,List.getLastD_concat,nodeRow,if_neg (by omega)]; rfl
""")
        rep("""    rw [sl,List.dropLast_concat,if_pos rfl]
    refine range_hit (m:=m) (by
      have := Wd.dG_lt w p none j hd
      rw [List.length_append]; omega) ?_
    rw [kt]
""","""    rw [sl]
    have py := w.pos j
    have ln : (w.den j ++ rowsTo (w.mkpos p j) (j+(w.den j).length) (v+1)).length-(w.den j).length-1 = v := by
      rw [List.length_append,rowsTo_length]; omega
    refine range_hit (m:=(w.den j).length) (by rw [List.length_append,rowsTo_length]; omega) ?_
    rw [ln,List.take_left,if_pos rfl]
    refine range_hit (m:=m) (by
      have := Wd.dG_lt w p none j hd
      rw [List.length_append]; omega) ?_
    rw [kt]
""")
    if f=='TreeFast':
        rep("      w.big.map fun s => (x.1,Wd.mk s w p v)::st' else none\n","      w.big.map fun s => (x.1,Wd.mk s w p 0)::st' else none\n")
        rep("""def markS (a : ℕ) (st : List (ℕ × Wd)) : Option (List (ℕ × Wd)) :=
  match st.dropWhile (fun p => decide (a ≤ p.1)) with
""","""def markS (a : ℕ) (st : List (ℕ × Wd)) : Option (List (ℕ × Wd)) :=
  match st.dropWhile (fun p => decide (a ≤ p.1)) with
  | (x,.mk s w p v)::st' => if w.mkpos p x = a ∧ st.length = st'.length+1 then
      some ((x,.mk s w p (v+1))::st') else none
""")
    if f=='TreeAll':
        s=s.replace("dpN_ne m","rpN_ne m v")
    open(f+'.lean','w').write(s)
s=open('RepLaw.lean').read()
if 'rowsTo_last' not in s:
    a="/-- The tower over `ω^(v+1)`. -/"
    s=s.replace(a,"""theorem rowsTo_last (a : ℕ) : ∀ (n p : ℕ), rowsTo a p (n+1) = rowsTo a p n ++ [nodeRow a (p+n)]
  | 0, _ => rfl
  | n+1, p => by
    rw [rowsTo,rowsTo_last a n (p+1),rowsTo,List.cons_append,show p+1+n = p+(n+1) by omega]

"""+a); open('RepLaw.lean','w').write(s)
s=open('AnyEx.lean').read()
s=re.sub(r"(\.mk ins1 \w+ \[[^\]]*\])",r"\1 0",s)
s=s.replace("(p : List Dir)\n    (h : (w.depT p).isSome = true) (hw : w.FineW) : TreeBase (B.rows ++ (w.den (slot B.rows) ++\n      [nodeRow (w.mkpos p (slot B.rows)) (slot B.rows+(w.den (slot B.rows)).length)]))","(p : List Dir) (v : ℕ)\n    (h : (w.depT p).isSome = true) (hw : w.FineW) : TreeBase (B.rows ++ (w.den (slot B.rows) ++\n      rowsTo (w.mkpos p (slot B.rows)) (slot B.rows+(w.den (slot B.rows)).length) (v+1)))")
s=s.replace("(.mk .eps w p)","(.mk .eps w p v)").replace("{c : Cnf} {m : ℕ}","{c : Cnf} {m v : ℕ}").replace("(Wd.mk s w p).inc","(Wd.mk s w p v).inc").replace("dpN m","rpN m v")
s=s.replace("word\nfollowed by a row to that cut,","word\nfollowed by any number of rows to that cut,")
open('AnyEx.lean','w').write(s)
