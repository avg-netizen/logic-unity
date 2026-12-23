from edlib import *
e=E('TreeRead.lean')
e.after("  | .nst s a b c => s.At n ∧ a.At n ∧ b.At n ∧ c.At n\n","  | .hi s w _ => s.At n ∧ w.At n\n")
e.rep("""    let R := W.dropLast
    (List.range R.length).findSome? fun q =>
""","""    let R := W.dropLast
    ((List.range R.length).findSome? fun q =>
""")
e.rep("""                    fin (cnfAdd (cnfAdd a b) c) towNote
          else none
      else none
""","""                    fin (cnfAdd (cnfAdd a b) c) towNote
          else none
      else none).orElse fun _ =>
    (List.range S.length).findSome? fun q =>
      let g := (S.drop q).map fun r => r.1.getD 3 0
      if 3 ≤ g.length ∧ S = S.take q ++ zr g.dropLast (j+q) ++
          [nodeRow (g.getLastD 0) (j+q+(g.length-1))] then
        (readSp (fun h j S => rec false h x.key j S) (g.dropLast.reverse ++ [g.getLastD 0]) h j
          (S.take q)).bind fun c => fin c (towN (g.length-3))
      else none
""")
e.before("/-- A closed row, with or without an interior pointer; `rec` reads the word inside. -/","""/-- Read consecutive pieces that start at the given slots. -/
def readSp (rec : Option Pat → ℕ → Pat → Option Cnf) : List ℕ → Option Pat → ℕ → Pat → Option Cnf
  | [], _, _, _ => none
  | [s], h, j, R => if s = j then rec h j R else none
  | s::s'::t, h, j, R => if s = j ∧ j ≤ s' ∧ s' ≤ j+R.length then (splits h).findSome? fun u =>
      (rec u.1 j (R.take (s'-j))).bind fun a =>
        (readSp rec (s'::t) u.2 s' (R.drop (s'-j))).map fun b => cnfAdd a b else none

""")
e.before("theorem cut3 ","""theorem readSp_tree {rec : Option Pat → ℕ → Pat → Option Cnf} {k : SKey}
    (hr : ∀ q j S {c : Cnf}, rec q j S = some c →
      ∃ e : Wd, e.At n ∧ e.den j = S ∧ e.inc D k = some c ∧ wants q (fun X => e.has X) = true) :
    ∀ (fl : List ℕ) (q : Option Pat) (j : ℕ) (R : Pat) {c : Cnf}, readSp rec fl q j R = some c →
      ∃ e : Wd, e.At n ∧ e.den j = R ∧ e.inc D k = some c ∧ wants q (fun X => e.has X) = true ∧
        fl.length ≤ e.wide+1 ∧ fl = flA e.parts (fl.length-1) j
  | [], _, _, _, _, h => by cases h
  | [s], q, j, R, c, h => by
    rw [readSp] at h
    split at h
    swap
    · cases h
    next e =>
    obtain ⟨x,a,b,d,w⟩ := hr _ _ _ h
    exact ⟨x,a,b,d,w,by simp,by rw [e]; rfl⟩
  | s::s'::t, q, j, R, c, h => by
    rw [readSp] at h
    split at h
    swap
    · cases h
    next g =>
    obtain ⟨g1,g2,g3⟩ := g
    obtain ⟨u,hu,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c2,h2,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x,ax,dx,ix,wx⟩ := hr _ _ _ h1
    obtain ⟨y,ay,dy,iy,wy,ly,fy⟩ := readSp_tree hr (s'::t) u.2 s' _ h2
    have lx : j+(x.den j).length = s' := by
      rw [dx,List.length_take,min_eq_left (by omega)]; omega
    refine ⟨.cat x y,by rw [Wd.At]; exact ⟨ax,ay⟩,?_,by rw [Wd.inc,ix,iy]; rfl,
      by simp only [Wd.has]; exact wants_split hu wx wy,?_,?_⟩
    · rw [Wd.den,two,lx,dx,dy,List.take_append_drop]
    · rw [List.length_cons,Wd.wide]; exact Nat.succ_le_succ ly
    · have e1 : (fun i => (Wd.cat x y).parts (i+1)) = y.parts := by funext i; rw [Wd.parts]
      have l1 : (s::s'::t).length-1 = ((s'::t).length-1)+1 := by simp
      rw [l1,flA,e1,Wd.parts,lx,← fy,g1]

""")
e.rep("""  rcases orElse_split h with h|h
  swap
  · obtain ⟨q1,hq,h⟩ := List.exists_of_findSome?_eq_some h
""","""  rcases orElse_split h with h|h
  swap
  · obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    swap
    · cases h
    next er =>
    obtain ⟨c',hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,aw,dw,iw,ww,lw,fw⟩ := readSp_tree (k:=x.key) (fun q j S {c} h => hr q x.key j S h) _ _ _ _ hw
    generalize hg : (S.drop m).map (fun r => r.1.getD 3 0) = g at h lw fw er
    obtain ⟨l3,er⟩ := er
    have ll : (g.dropLast.reverse ++ [g.getLastD 0]).length = g.length := by
      simp only [List.length_append,List.length_reverse,List.length_dropLast,List.length_singleton]
      omega
    rw [ll] at lw fw
    have wd : (g.length-3)+2 ≤ w.wide := by omega
    rw [show g.length-1 = (g.length-3+1)+1 by omega,flA_snoc] at fw
    obtain ⟨f1,f2⟩ := List.append_inj' fw rfl
    have f2 := List.singleton_inj.mp f2
    refine ⟨.hi s w (g.length-3),by rw [Wd.At]; exact ⟨as,aw⟩,?_,?_,
      fun hb => by rw [Wd.fin,key_fin ks]; exact q hb,by simp only [Wd.has]; exact ww,rfl⟩
    · rw [Wd.hi_den wd,dw,take_len hm,← f1,List.reverse_reverse,
        show g.length-3+2 = g.length-3+1+1 by omega,← f2,
        show g.length-3+1+1 = g.length-1 by omega]
      exact er.symm
    · split at h
      · cases h
      next ne =>
      rw [Wd.inc,ks,Option.bind_some,iw,Option.bind_some,if_neg (not_or.mpr ⟨ne,not_not.mpr wd⟩)]
      exact h
  rcases orElse_split h with h|h
  swap
  · obtain ⟨q1,hq,h⟩ := List.exists_of_findSome?_eq_some h
""")
e.after("  | .nst _ a b c => (a.atoms ++ b.atoms) ++ c.atoms\n","  | .hi _ w _ => w.atoms\n")
e.after("  | .nst _ a b c, j => by rw [Wd.den,nestS,List.length_append]; exact Nat.succ_pos _\n","""  | .hi s w N, j => by
    obtain ⟨Z,e⟩ := Wd.hi_ext s w N j
    rw [e,List.length_append]; exact Nat.add_pos_left (w.pos j) _
""")
e.before("""  | .ptr s a b, k, c, gk, h, ne => by
""","""  | .hi s w N, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne' =>
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    exact Wd.occ w gk hc (not_or.mp ne').1
""")
e.before("""  | .ptr _ a b, x, h, j => by
""","""  | .hi s w N, x, h, j => by
    obtain ⟨A,R,e⟩ := Wd.occ_rows w h j
    obtain ⟨Z,z⟩ := Wd.hi_ext s w N j
    exact ⟨A,R ++ Z,by rw [z,← List.append_assoc,e]⟩
""")
e.before("""  | .ptr _ x y, _, a, h => by
""","""  | .hi _ w _, _, a, h => by rw [Wd.At] at a; exact w.at_atoms a.2 h
""")
# completeness
e.rep("""    refine isSome_orElse (isSome_orElse (isSome_orElse ?_))
    rw [List.dropLast_concat,List.dropLast_concat,List.dropLast_concat]
""","""    refine isSome_orElse (isSome_orElse (isSome_orElse (isSome_orElse' ?_)))
    rw [List.dropLast_concat,List.dropLast_concat,List.dropLast_concat]
""")
e.before("theorem shutT_complete ","""theorem readSp_complete {cs : List SCand} (ok : D.Ok) (H : CompAt n g cs D K f) (g' : KGoodS k')
    (jl : Jumps L (fnS k')) : ∀ (m : ℕ) (e : Wd) (q : Option Pat) (j : ℕ) {c : Cnf}, m ≤ e.wide →
      AtT D.rank j → e.At n → e.In cs → wants q (fun X => e.has X) = true → e.inc D k' = some c →
      (e.den j).length < f → (e.den j).length ≤ K →
      (readSp (fun h j S => wordT n g cs D f false h k' j S) (flA e.parts m j) q j (e.den j)).isSome = true
  | 0, e, q, j, c, _, h, a, mem, wa, he, l, lK => by
    rw [flA,readSp,if_pos rfl]
    exact Option.isSome_iff_exists.mpr ⟨c,H e false q k' L j g' jl h a mem (fun q => by cases q) wa he l lK⟩
  | m+1, .cat x y, q, j, c, w, h, a, mem, wa, he, l, lK => by
    rw [Wd.inc] at he
    obtain ⟨d1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨d2,h2,_⟩ := Option.map_eq_some_iff.mp he
    rw [Wd.At] at a
    simp only [Wd.has] at wa
    obtain ⟨t,ht,w1,w2⟩ := splits_of wa
    have e1 : (Wd.cat x y).den j = x.den j ++ y.den (j+(x.den j).length) := by rw [Wd.den]; rfl
    have ep : (fun i => (Wd.cat x y).parts (i+1)) = y.parts := by funext i; rw [Wd.parts]
    have py := y.pos (j+(x.den j).length)
    rw [e1] at l lK ⊢
    rw [List.length_append] at l lK
    have ih := readSp_complete ok H g' jl m y t.2 (j+(x.den j).length) (Nat.succ_le_succ_iff.mp w)
      (h.next jl fun r a b => (x.spec ok g' jl a b h1).pass) a.2
      (fun z hz => mem z (List.mem_append_right _ hz)) w2 h2 (by omega) (by omega)
    rw [flA,ep,Wd.parts]
    obtain ⟨s,tl,es⟩ : ∃ s tl, flA y.parts m (j+(x.den j).length) = (j+(x.den j).length)::tl ∧ s = 0 := by
      cases m with
      | zero => exact ⟨0,[],rfl,rfl⟩
      | succ m => exact ⟨0,_,rfl,rfl⟩
    rw [es.1] at ih ⊢
    rw [readSp,if_pos ⟨rfl,Nat.le_add_right _ _,by rw [List.length_append]; omega⟩,
      List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [Nat.add_sub_cancel_left,List.take_left,List.drop_left,
      H x false t.1 k' L j g' jl h a.1 (fun z hz => mem z (List.mem_append_left _ hz))
        (fun q => by cases q) w1 h1 (by omega) (by omega),Option.bind_some,Option.isSome_map]
    exact ih
  | _+1, .one _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])
  | _+1, .put _ _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])
  | _+1, .sm _ _ _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])
  | _+1, .cap _ _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])
  | _+1, .inn _ _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])
  | _+1, .ptr _ _ _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])
  | _+1, .ovr _ _ _ _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])
  | _+1, .nst _ _ _ _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])
  | _+1, .hi _ _ _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])

theorem zr_starts : ∀ (l : List ℕ) (m : ℕ), (∀ s ∈ l, s ≠ 0) →
    (zr l m).map (fun r => r.1.getD 3 0) = l
  | [], _, _ => rfl
  | s::l, m, h => by
    have e : (nodeRow s m).1.getD 3 0 = s := by
      rw [nodeRow,if_neg (h s List.mem_cons_self)]; rfl
    rw [zr,List.map_cons,e,zr_starts l (m+1) fun s q => h s (List.mem_cons_of_mem _ q)]

""")
e.before("""  | ptr s x x' =>
""","""  | hi s w N =>
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    obtain ⟨ne,wd⟩ := not_or.mp ne
    have wd := not_not.mp wd
    rw [Wd.fin,key_fin hk] at fi
    simp only [Wd.has] at wa
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := w.occ g' hc' ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    have hj : 4 < j := by obtain ⟨_,_,_,_,h4,_⟩ := h; exact h4
    have e1 := Wd.hi_den (s:=s) wd j
    rw [e1] at l lK ⊢
    set R := w.den j with hR
    set fl := flA w.parts (N+1) j with hfl
    set cu := stA w.parts (N+2) j with hcu
    have l1 : fl.length = N+2 := flA_length _ _ _
    have f0 : ∀ s ∈ fl.reverse, s ≠ 0 := fun s m => by
      have := flA_ge _ _ _ s (List.mem_reverse.mp m); omega
    have c0 : cu ≠ 0 := by rw [hcu,stA]; omega
    have hg : ((R ++ zr fl.reverse (j+R.length) ++ [nodeRow cu (j+R.length+(N+2))]).drop R.length).map
        (fun r => r.1.getD 3 0) = fl.reverse ++ [cu] := by
      have q := zr_starts [cu] (j+R.length+(N+2)) (fun s m => by
        obtain rfl := List.mem_singleton.mp m; exact c0)
      rw [List.append_assoc,List.drop_left,List.map_append,zr_starts _ _ f0]
      exact congrArg _ q
    have gl : (fl.reverse ++ [cu]).length = N+3 := by
      rw [List.length_append,List.length_reverse,l1]; rfl
    simp only [List.length_append,List.length_singleton] at l lK
    rw [shutT,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [guard_pass (by rw [kt]; exact fi)]
    refine isSome_orElse (isSome_orElse (isSome_orElse (isSome_orElse
      (range_hit (m:=R.length) (by simp only [List.length_append,List.length_singleton]; omega) ?_))))
    dsimp only
    have gd : (fl.reverse ++ [cu]).getLastD 0 = cu := by simp
    rw [hg,gl,List.dropLast_concat,gd,List.reverse_reverse,if_pos ⟨by omega,by
      rw [List.append_assoc,List.take_left]; rfl⟩,kt]
    have ih := readSp_complete ok H g' j' (N+2) w q j wd h a.2 mem wa hc' (by omega) (by omega)
    rw [flA_snoc] at ih
    obtain ⟨c2,h2⟩ := Option.isSome_iff_exists.mp ih
    obtain ⟨e2,_,d2,i2,_⟩ := readSp_tree (k:=k') (fun q j S {c} h => by
      obtain ⟨e,a,d,i,_,w⟩ := wordT_tree tg hc f _ _ _ _ _ h
      exact ⟨e,a,d,i,w⟩) _ _ _ _ h2
    obtain rfl := Wd.inc_unique ok g' j' h hc' i2 d2
    rw [List.append_assoc,List.take_left]
    erw [h2]
    rw [Option.bind_some]
    dsimp only
    rw [if_neg ne]
    erw [he]
    rfl
""")
e.before("""  | .ptr s x y, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, l, lK => by
""","""  | .hi s x N, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, l, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [wordT]
    exact isSome_orElse (isSome_orElse' (shutT_complete ok
      (fun e' => wordT_complete tg hg hc ok e' f) _ rfl h a mem fi wa he l lK))
""")
e.before("""  | .ptr s a b, k, c, h, t, m => by
""","""  | .hi s w N, k, c, h, t, m => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,_⟩ := Option.bind_eq_some_iff.mp h
    exact Wd.atoms_key w hc t m
""")
e.before("""  | .ptr _ a b, X, h => by
""","""  | .hi s0 w N, X, h => by
    obtain ⟨s,m,h⟩ := Wd.has_rows w h
    refine ⟨s,m,h.imp id fun h j => ?_⟩
    obtain ⟨A,R,e⟩ := h j
    obtain ⟨Z,z⟩ := Wd.hi_ext s0 w N j
    exact ⟨A,R ++ Z,by rw [z,← List.append_assoc,e]⟩
""")
e.done()
