from edlib import *
e=E('TreeSyn.lean')
e.before("def wr0 : Option Mw → ℕ → Pat","""/-- `dep` with the start of the word old, new or not enclosed (`none`). -/
def Wd.dG (e : Wd) (p : List Dir) : Option Bool → Option ℕ
  | none => e.depT p
  | some o => e.dep p o

/-- The depth left under a closing row. -/
def cdn : Option Bool → ℕ → Option ℕ
  | some false, 0 => none
  | some false, d+1 => some d
  | _, d => some d

theorem Wd.dG_l (a b : Wd) (p : List Dir) (o : Option Bool) : (Wd.cat a b).dG (.l::p) o = a.dG p o := by
  cases o <;> simp only [Wd.dG,Wd.dep,Wd.depT]
theorem Wd.dG_r (a b : Wd) (p : List Dir) (o : Bool) :
    (Wd.cat a b).dG (.r::p) (some o) = b.dG p (some false) := by simp only [Wd.dG,Wd.dep]
theorem Wd.dG_c (s : Sp) (a : Wd) (p : List Dir) (o : Option Bool) {d : ℕ} :
    (Wd.cap s a).dG (.c::p) o = some d ↔ ∃ d', cdn o d = some d' ∧ a.dG p (some true) = some d' := by
  rcases o with _|_|_
  · simp [Wd.dG,Wd.depT,cdn]
  · simp only [Wd.dG,Wd.dep]
    constructor
    · intro h
      obtain ⟨d',h,e⟩ := Option.map_eq_some_iff.mp h
      rw [if_neg Bool.false_ne_true] at e
      subst e
      exact ⟨d',rfl,h⟩
    · rintro ⟨d',e,h⟩
      cases d with
      | zero => cases e
      | succ d => obtain rfl := Option.some.inj e; rw [h]; rfl
  · simp [Wd.dG,Wd.dep,cdn]

""")
e.done()
e=E('TreeRead.lean')
e.after("  | .hi s w _ => s.At n ∧ w.At n\n","  | .mk s w _ => s.At n ∧ w.At n\n")
e.before("/-- A closed row, with or without an interior pointer; `rec` reads the word inside. -/","""/-- Read a word with a cut at the slot `a` of the given depth. -/
def rdA (rec : Option Pat → SKey → ℕ → Pat → Option Cnf) (cs : List SCand) (D : Desc) :
    ℕ → ℕ → Option Bool → Option Pat → SKey → ℕ → Pat → ℕ → Option Cnf
  | 0, _, _, _, _, _, _, _ => none
  | f+1, d, o, h, k, j, S, a =>
    (if o ≠ none ∧ d = 0 ∧ j ≤ a ∧ a ≤ j+S.length then (splits h).findSome? fun u =>
      (rec u.1 k j (S.take (a-j))).bind fun x => (rec u.2 k a (S.drop (a-j))).map fun y => cnfAdd x y
      else none).orElse fun _ =>
    ((List.range S.length).findSome? fun m => (splits h).findSome? fun u =>
      (rdA rec cs D f d o u.1 k j (S.take m) a).bind fun x =>
        (rec u.2 k (j+m) (S.drop m)).map fun y => cnfAdd x y).orElse fun _ =>
    (if o = none then none else (List.range S.length).findSome? fun m => (splits h).findSome? fun u =>
      (rec u.1 k j (S.take m)).bind fun x =>
        (rdA rec cs D f d (some false) u.2 k (j+m) (S.drop m) a).map fun y => cnfAdd x y).orElse fun _ =>
    if S = S.dropLast ++ [nodeRow j (j+S.dropLast.length)] then (cdn o d).bind fun d' =>
      cs.findSome? fun x => (rdA rec cs D f d' (some true) h x.key j S.dropLast a).bind fun c =>
        if c.isEmpty = true then none else absorbS D k x.key (cnfMulPow c nOne)
    else none

""")
e.rep("""    (List.range S.length).findSome? fun q =>
      let g := (S.drop q).map fun r => r.1.getD 3 0
""","""    ((List.range S.length).findSome? fun q =>
      let g := (S.drop q).map fun r => r.1.getD 3 0
""")
e.rep("""          (S.take q)).bind fun c => fin c (towN (g.length-3))
      else none
""","""          (S.take q)).bind fun c => fin c (towN (g.length-3))
      else none).orElse fun _ =>
    let a := (S.getLastD ([],0)).1.getD 3 0
    if S = T ++ [nodeRow a (j+T.length)] then (List.range S.length).findSome? fun d =>
      (rdA (rec false) cs D (T.length+1) d none h x.key j T a).bind fun c => fin c (dpN d)
    else none
""")
e.before("theorem cut3 ","""theorem rdA_tree {rec : Option Pat → SKey → ℕ → Pat → Option Cnf} {cs : List SCand}
    (hc : ∀ x ∈ cs, StepOK n x) (hr : ∀ q k j S {c : Cnf}, rec q k j S = some c →
      ∃ e : Wd, e.At n ∧ e.den j = S ∧ e.inc D k = some c ∧ wants q (fun X => e.has X) = true) :
    ∀ (f d : ℕ) (o : Option Bool) (q : Option Pat) (k : SKey) (j : ℕ) (S : Pat) (a : ℕ) {c : Cnf},
      rdA rec cs D f d o q k j S a = some c → ∃ (e : Wd) (p : List Dir), e.At n ∧ e.den j = S ∧
        e.inc D k = some c ∧ wants q (fun X => e.has X) = true ∧ e.dG p o = some d ∧ e.mkpos p j = a
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | f+1, d, o, q, k, j, S, a, c, h => by
    rw [rdA] at h
    rcases orElse_split h with h|h
    · split at h
      swap
      · cases h
      next g =>
      obtain ⟨g0,g1,g2,g3⟩ := g
      obtain ⟨u,hu,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c2,h2,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x,ax,dx,ix,wx⟩ := hr _ _ _ _ h1
      obtain ⟨y,ay,dy,iy,wy⟩ := hr _ _ _ _ h2
      have lx : j+(x.den j).length = a := by
        rw [dx,List.length_take,min_eq_left (by omega)]; omega
      refine ⟨.cat x y,[],by rw [Wd.At]; exact ⟨ax,ay⟩,by
        rw [Wd.den,two,lx,dx,dy,List.take_append_drop],by rw [Wd.inc,ix,iy]; rfl,
        by simp only [Wd.has]; exact wants_split hu wx wy,?_,by rw [Wd.mkpos,lx]⟩
      cases o with
      | none => exact absurd rfl g0
      | some o => rw [Wd.dG,Wd.dep,g1]
    rcases orElse_split h with h|h
    · obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨u,hu,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c2,h2,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x,p,ax,dx,ix,wx,px,sx⟩ := rdA_tree hc hr f _ _ _ _ _ _ _ h1
      obtain ⟨y,ay,dy,iy,wy⟩ := hr _ _ _ _ h2
      exact ⟨.cat x y,.l::p,by rw [Wd.At]; exact ⟨ax,ay⟩,by
        rw [Wd.den,two,dx,take_len hm,dy,List.take_append_drop],by rw [Wd.inc,ix,iy]; rfl,
        by simp only [Wd.has]; exact wants_split hu wx wy,by rw [Wd.dG_l]; exact px,by
          rw [Wd.mkpos]; exact sx⟩
    rcases orElse_split h with h|h
    · split at h
      · cases h
      next g0 =>
      obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨u,hu,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c2,h2,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x,ax,dx,ix,wx⟩ := hr _ _ _ _ h1
      obtain ⟨y,p,ay,dy,iy,wy,py,sy⟩ := rdA_tree hc hr f _ _ _ _ _ _ _ h2
      cases o with
      | none => exact absurd rfl g0
      | some o =>
      exact ⟨.cat x y,.r::p,by rw [Wd.At]; exact ⟨ax,ay⟩,by
        rw [Wd.den,two,dx,take_len hm,dy,List.take_append_drop],by rw [Wd.inc,ix,iy]; rfl,
        by simp only [Wd.has]; exact wants_split hu wx wy,by rw [Wd.dG_r]; exact py,by
          rw [Wd.mkpos,dx,take_len hm]; exact sy⟩
    · split at h
      swap
      · cases h
      next er =>
      obtain ⟨d',hd,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s,as,es,ks,_⟩ := hc x hx
      obtain ⟨w,p,aw,dw,iw,ww,pw,sw⟩ := rdA_tree hc hr f _ _ _ _ _ _ _ h1
      exact ⟨.cap s w,.c::p,by rw [Wd.At]; exact ⟨as,aw⟩,by rw [Wd.den,capStep,dw]; exact er.symm,by
        rw [Wd.inc,ks,Option.bind_some,iw]; exact h,by simp only [Wd.has]; exact ww,
        (Wd.dG_c s w p o).mpr ⟨d',hd,pw⟩,by rw [Wd.mkpos]; exact sw⟩

""")
e.rep("""  rcases orElse_split h with h|h
  swap
  rcases orElse_split h with h|h
  swap
  rcases orElse_split h with h|h
  swap
""","""  rcases orElse_split h with h|h
  swap
  rcases orElse_split h with h|h
  swap
  rcases orElse_split h with h|h
  swap
  rcases orElse_split h with h|h
  swap
  · split at h
    swap
    · cases h
    next er =>
    obtain ⟨d,_,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨c',hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,p,aw,dw,iw,ww,pw,sw⟩ := rdA_tree hc (fun q k j S {c} h => hr q k j S h) _ _ _ _ _ _ _ _ hw
    have pw : w.depT p = some d := pw
    refine ⟨.mk s w p,by rw [Wd.At]; exact ⟨as,aw⟩,by rw [Wd.mk_den pw,dw,sw]; exact er.symm,?_,
      fun hb => by rw [Wd.fin,key_fin ks]; exact q hb,by simp only [Wd.has]; exact ww,rfl⟩
    rw [Wd.inc,pw,Option.bind_some,ks,Option.bind_some,iw]
    exact h
""")
e.after("  | .hi _ w _ => w.atoms\n","  | .mk _ w _ => w.atoms\n")
e.before("""  | .hi s w N, j => by
    obtain ⟨Z,e⟩ := Wd.hi_ext s w N j
""","""  | .mk s w p, j => by
    obtain ⟨Z,e⟩ := Wd.mk_ext s w p j
    rw [e,List.length_append]; exact Nat.add_pos_left (w.pos j) _
""")
e.before("""  | .hi s w N, k, c, gk, h, ne => by
""","""  | .mk s w p, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne' =>
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    exact Wd.occ w gk hc ne'
""")
e.before("""  | .hi s w N, x, h, j => by
""","""  | .mk s w p, x, h, j => by
    obtain ⟨A,R,e⟩ := Wd.occ_rows w h j
    obtain ⟨Z,z⟩ := Wd.mk_ext s w p j
    exact ⟨A,R ++ Z,by rw [z,← List.append_assoc,e]⟩
""")
e.before("""  | .hi _ w _, _, a, h => by rw [Wd.At]""","""  | .mk _ w _, _, a, h => by rw [Wd.At] at a; exact w.at_atoms a.2 h
""")
e.rep("""    refine isSome_orElse (isSome_orElse (isSome_orElse (isSome_orElse
      (range_hit (m:=R.length) (by simp only [List.length_append,List.length_singleton]; omega) ?_))))
""","""    refine isSome_orElse (isSome_orElse (isSome_orElse (isSome_orElse (isSome_orElse'
      (range_hit (m:=R.length) (by simp only [List.length_append,List.length_singleton]; omega) ?_)))))
""")
e.before("theorem readSp_complete ","""theorem Wd.mkpos_ge : ∀ (e : Wd) (p : List Dir) (j : ℕ), j ≤ e.mkpos p j
  | .cat a _, [], j => by rw [Wd.mkpos]; exact Nat.le_add_right _ _
  | .cat a _, .l::p, j => by rw [Wd.mkpos]; exact a.mkpos_ge p j
  | .cat a b, .r::p, j => by rw [Wd.mkpos]; exact (Nat.le_add_right _ _).trans (b.mkpos_ge p _)
  | .cap _ a, .c::p, j => by rw [Wd.mkpos]; exact a.mkpos_ge p j
  | .cat _ _, .c::_, j => by simp [Wd.mkpos]
  | .cap _ _, [], j => by simp [Wd.mkpos]
  | .cap _ _, .l::_, j => by simp [Wd.mkpos]
  | .cap _ _, .r::_, j => by simp [Wd.mkpos]
"""+"".join("  | .%s, _, j => by simp [Wd.mkpos]\n"%q for q in ["one _","put _ _","sm _ _ _","inn _ _","ptr _ _ _","ovr _ _ _ _","nst _ _ _ _","hi _ _ _","mk _ _ _"])+"""
/-- A cut leaves the depth below the number of rows. -/
theorem Wd.dG_lt : ∀ (e : Wd) (p : List Dir) (o : Option Bool) (j : ℕ) {d : ℕ}, e.dG p o = some d →
    d < (e.den j).length
  | .cat a b, [], o, j, d, h => by
    cases o with
    | none => simp [Wd.dG,Wd.depT] at h
    | some o =>
      rw [Wd.dG,Wd.dep] at h
      obtain rfl := Option.some.inj h
      exact Wd.pos _ j
  | .cat a b, .l::p, o, j, d, h => by
    rw [Wd.dG_l] at h
    rw [Wd.den,two,List.length_append]
    exact (a.dG_lt p o j h).trans_le (Nat.le_add_right _ _)
  | .cat a b, .r::p, o, j, d, h => by
    cases o with
    | none => simp [Wd.dG,Wd.depT] at h
    | some o =>
      rw [Wd.dG_r] at h
      rw [Wd.den,two,List.length_append]
      exact (b.dG_lt p _ _ h).trans_le (Nat.le_add_left _ _)
  | .cap s a, .c::p, o, j, d, h => by
    obtain ⟨d',e,h⟩ := (Wd.dG_c s a p o).mp h
    have q := a.dG_lt p _ j h
    rw [Wd.den,capStep,List.length_append,List.length_singleton]
    rcases o with _|_|_
    · obtain rfl := Option.some.inj e; omega
    · cases d with
      | zero => cases e
      | succ d => obtain rfl := Option.some.inj e; omega
    · obtain rfl := Option.some.inj e; omega
  | .cat _ _, .c::_, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, [], o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, .l::_, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, .r::_, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
"""+"".join("  | .%s, _, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h\n"%q for q in ["one _","put _ _","sm _ _ _","inn _ _","ptr _ _ _","ovr _ _ _ _","nst _ _ _ _","hi _ _ _","mk _ _ _"])+"""
theorem rdA_complete {cs : List SCand} (tg : TreesT n g) (hc : ∀ x ∈ cs, StepOK n x) (ok : D.Ok)
    (H : CompAt n g cs D K f) : ∀ (e : Wd) (p : List Dir) (o : Option Bool) (F d : ℕ) (q : Option Pat)
      (k : SKey) (L : ℕ → Pat) (j : ℕ) {c : Cnf}, KGoodS k → Jumps L (fnS k) → e.dG p o = some d →
      AtT D.rank j → e.At n → e.In cs → wants q (fun X => e.has X) = true → e.inc D k = some c →
      (e.den j).length < f → (e.den j).length ≤ K → (e.den j).length < F →
      (rdA (wordT n g cs D f false) cs D F d o q k j (e.den j) (e.mkpos p j)).isSome = true
  | e, p, o, 0, d, q, k, L, j, c, _, _, _, _, _, _, _, _, _, _, lF => absurd lF (Nat.not_lt_zero _)
  | .cat x y, [], o, F+1, d, q, k, L, j, c, gk, jl, hd, h, a, mem, wa, he, l, lK, lF => by
    rw [Wd.inc] at he
    obtain ⟨d1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨d2,h2,_⟩ := Option.map_eq_some_iff.mp he
    rw [Wd.At] at a
    simp only [Wd.has] at wa
    obtain ⟨t,ht,w1,w2⟩ := splits_of wa
    have e1 : (Wd.cat x y).den j = x.den j ++ y.den (j+(x.den j).length) := by rw [Wd.den]; rfl
    rw [e1] at l lK lF ⊢
    rw [List.length_append] at l lK lF
    have px := x.pos j
    have py := y.pos (j+(x.den j).length)
    rw [rdA]
    refine isSome_orElse' ?_
    have g : o ≠ none ∧ d = 0 := by
      cases o with
      | none => simp [Wd.dG,Wd.depT] at hd
      | some o => rw [Wd.dG,Wd.dep] at hd; exact ⟨by simp,(Option.some.inj hd).symm⟩
    rw [Wd.mkpos,if_pos ⟨g.1,g.2,Nat.le_add_right _ _,by rw [List.length_append]; omega⟩,
      List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [Nat.add_sub_cancel_left,List.take_left,List.drop_left,
      H x false t.1 k L j gk jl h a.1 (fun z hz => mem z (List.mem_append_left _ hz))
        (fun q => by cases q) w1 h1 (by omega) (by omega),Option.bind_some,Option.isSome_map,
      H y false t.2 k L _ gk jl (h.next jl fun r a b => (x.spec ok gk jl a b h1).pass) a.2
        (fun z hz => mem z (List.mem_append_right _ hz)) (fun q => by cases q) w2 h2 (by omega) (by omega)]
    rfl
  | .cat x y, .l::p, o, F+1, d, q, k, L, j, c, gk, jl, hd, h, a, mem, wa, he, l, lK, lF => by
    rw [Wd.inc] at he
    obtain ⟨d1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨d2,h2,_⟩ := Option.map_eq_some_iff.mp he
    rw [Wd.At] at a
    simp only [Wd.has] at wa
    obtain ⟨t,ht,w1,w2⟩ := splits_of wa
    have e1 : (Wd.cat x y).den j = x.den j ++ y.den (j+(x.den j).length) := by rw [Wd.den]; rfl
    rw [e1] at l lK lF ⊢
    rw [List.length_append] at l lK lF
    have px := x.pos j
    have py := y.pos (j+(x.den j).length)
    rw [Wd.dG_l] at hd
    have ih := rdA_complete tg hc ok H x p o F d t.1 k L j gk jl hd h a.1
      (fun z hz => mem z (List.mem_append_left _ hz)) w1 h1 (by omega) (by omega) (by omega)
    obtain ⟨c1,ih⟩ := Option.isSome_iff_exists.mp ih
    rw [rdA]
    refine isSome_orElse (isSome_orElse' (range_hit (m:=(x.den j).length)
      (by rw [List.length_append]; omega) ?_))
    rw [List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [Wd.mkpos,List.take_left,List.drop_left,ih,Option.bind_some,Option.isSome_map,
      H y false t.2 k L _ gk jl (h.next jl fun r a b => (x.spec ok gk jl a b h1).pass) a.2
        (fun z hz => mem z (List.mem_append_right _ hz)) (fun q => by cases q) w2 h2 (by omega) (by omega)]
    rfl
  | .cat x y, .r::p, o, F+1, d, q, k, L, j, c, gk, jl, hd, h, a, mem, wa, he, l, lK, lF => by
    rw [Wd.inc] at he
    obtain ⟨d1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨d2,h2,_⟩ := Option.map_eq_some_iff.mp he
    rw [Wd.At] at a
    simp only [Wd.has] at wa
    obtain ⟨t,ht,w1,w2⟩ := splits_of wa
    have e1 : (Wd.cat x y).den j = x.den j ++ y.den (j+(x.den j).length) := by rw [Wd.den]; rfl
    rw [e1] at l lK lF ⊢
    rw [List.length_append] at l lK lF
    have px := x.pos j
    have py := y.pos (j+(x.den j).length)
    cases o with
    | none => simp [Wd.dG,Wd.depT] at hd
    | some o =>
    rw [Wd.dG_r] at hd
    have ih := rdA_complete tg hc ok H y p (some false) F d t.2 k L _ gk jl hd
      (h.next jl fun r a b => (x.spec ok gk jl a b h1).pass) a.2
      (fun z hz => mem z (List.mem_append_right _ hz)) w2 h2 (by omega) (by omega) (by omega)
    rw [rdA]
    refine isSome_orElse (isSome_orElse (isSome_orElse' ?_))
    rw [if_neg (by simp)]
    refine range_hit (m:=(x.den j).length) (by rw [List.length_append]; omega) ?_
    rw [List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [Wd.mkpos,List.take_left,List.drop_left,H x false t.1 k L j gk jl h a.1
      (fun z hz => mem z (List.mem_append_left _ hz)) (fun q => by cases q) w1 h1 (by omega) (by omega),
      Option.bind_some,Option.isSome_map]
    exact ih
  | .cap s x, .c::p, o, F+1, d, q, k, L, j, c, gk, jl, hd, h, a, mem, wa, he, l, lK, lF => by
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    simp only [Wd.has] at wa
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := x.occ g' hc' ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    have e1 : (Wd.cap s x).den j = x.den j ++ [nodeRow j (j+(x.den j).length)] := by
      rw [Wd.den]; rfl
    rw [e1] at l lK lF ⊢
    rw [List.length_append,List.length_singleton] at l lK lF
    obtain ⟨d',ed,hd⟩ := (Wd.dG_c s x p o).mp hd
    have ih := rdA_complete tg hc ok H x p (some true) F d' q k' _ j g' j' hd h a.2 mem wa hc'
      (by omega) (by omega) (by omega)
    obtain ⟨c2,h2⟩ := Option.isSome_iff_exists.mp ih
    obtain ⟨e2,_,_,d2,i2,_⟩ := rdA_tree hc (fun q k j S {c} h => by
      obtain ⟨e,a,d,i,_,w⟩ := wordT_tree tg hc f _ _ _ _ _ h
      exact ⟨e,a,d,i,w⟩) _ _ _ _ _ _ _ _ h2
    obtain rfl := Wd.inc_unique ok g' j' h hc' i2 d2
    rw [rdA]
    refine isSome_orElse (isSome_orElse (isSome_orElse ?_))
    rw [List.dropLast_concat,if_pos rfl,ed,Option.bind_some,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [kt,Wd.mkpos,h2,Option.bind_some,if_neg ne,he]
    rfl
  | .cat _ _, .c::_, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, [], o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, .l::_, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, .r::_, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
"""+"".join("  | .%s, _, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by\n    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h\n"%q for q in ["one _","put _ _","sm _ _ _","inn _ _","ptr _ _ _","ovr _ _ _ _","nst _ _ _ _","hi _ _ _","mk _ _ _"])+"\n")
e.before("""  | hi s w N =>
    rw [Wd.inc] at he
""","""  | mk s w p =>
    rw [Wd.inc] at he
    obtain ⟨m,hm,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    rw [Wd.fin,key_fin hk] at fi
    simp only [Wd.has] at wa
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := w.occ g' hc' ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    have hj : 4 < j := by obtain ⟨_,_,_,_,h4,_⟩ := h; exact h4
    have e1 := Wd.mk_den (s:=s) hm j
    rw [e1] at l lK ⊢
    rw [List.length_append,List.length_singleton] at l lK
    have hd : w.dG p none = some m := hm
    have ih := rdA_complete tg hc ok H w p none ((w.den j).length+1) m q k' _ j g' j' hd h a.2 mem wa hc'
      (by omega) (by omega) (Nat.lt_succ_self _)
    obtain ⟨c2,h2⟩ := Option.isSome_iff_exists.mp ih
    obtain ⟨e2,_,_,d2,i2,_⟩ := rdA_tree hc (fun q k j S {c} h => by
      obtain ⟨e,a,d,i,_,w⟩ := wordT_tree tg hc f _ _ _ _ _ h
      exact ⟨e,a,d,i,w⟩) _ _ _ _ _ _ _ _ h2
    obtain rfl := Wd.inc_unique ok g' j' h hc' i2 d2
    have sl : ((w.den j ++ [nodeRow (w.mkpos p j) (j+(w.den j).length)]).getLastD ([],0)).1.getD 3 0 =
        w.mkpos p j := by
      have := w.mkpos_ge p j
      rw [List.getLastD_concat,nodeRow,if_neg (by omega)]; rfl
    rw [shutT,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [guard_pass (by rw [kt]; exact fi)]
    refine isSome_orElse (isSome_orElse (isSome_orElse (isSome_orElse (isSome_orElse ?_))))
    dsimp only
    rw [sl,List.dropLast_concat,if_pos rfl]
    refine range_hit (m:=m) (by
      have := Wd.dG_lt w p none j hd
      rw [List.length_append]; omega) ?_
    rw [kt]
    erw [h2]
    rw [Option.bind_some]
    show (if _ then _ else _ : Option Cnf).isSome = true
    rw [if_neg ne]
    erw [he]
    rfl
""")
e.before("""  | .hi s x N, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, l, lK => by
""","""  | .mk s x p, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, l, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [wordT]
    exact isSome_orElse (isSome_orElse' (shutT_complete tg hc ok
      (fun e' => wordT_complete tg hg hc ok e' f) _ rfl h a mem fi wa he l lK))
""")
e.before("""  | .hi s w N, k, c, h, t, m => by
""","""  | .mk s w p, k, c, h, t, m => by
    rw [Wd.inc] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,_⟩ := Option.bind_eq_some_iff.mp h
    exact Wd.atoms_key w hc t m
""")
e.before("""  | .hi s0 w N, X, h => by
""","""  | .mk s0 w p, X, h => by
    obtain ⟨s,m,h⟩ := Wd.has_rows w h
    refine ⟨s,m,h.imp id fun h j => ?_⟩
    obtain ⟨A,R,e⟩ := h j
    obtain ⟨Z,z⟩ := Wd.mk_ext s0 w p j
    exact ⟨A,R ++ Z,by rw [z,← List.append_assoc,e]⟩
""")
e.done()
