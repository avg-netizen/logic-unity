from edlib import *
e=E('TreeRead.lean')
e.after("  | .ovr s a _ m => s.At n ∧ a.At n ∧ m ≤ n\n","  | .nst s a b c => s.At n ∧ a.At n ∧ b.At n ∧ c.At n\n")
e.rep("""    (List.range S.length).findSome? fun m =>
      let X := unl (j-3) (j-4+m) (S.drop m)
      if S = S.take m ++ relabel (j-3) (j-4+m) X then (smallG n X).bind fun f =>
        if f = 0 then none else (rec false h x.key j (S.take m)).bind fun c => fin c f
      else none
""","""    ((List.range S.length).findSome? fun m =>
      let X := unl (j-3) (j-4+m) (S.drop m)
      if S = S.take m ++ relabel (j-3) (j-4+m) X then (smallG n X).bind fun f =>
        if f = 0 then none else (rec false h x.key j (S.take m)).bind fun c => fin c f
      else none).orElse fun _ =>
    let R := W.dropLast
    (List.range R.length).findSome? fun q =>
      if T = R ++ [nodeRow (j+q) (j+R.length)] ++ [nodeRow j (j+R.length+1)] then
        (List.range (R.drop q).length).findSome? fun p =>
          if S = T ++ [nodeRow (j+q+p) (j+R.length+2)] then
            (splits h).findSome? fun t => (splits t.1).findSome? fun u =>
              (rec false u.1 x.key j (R.take q)).bind fun a =>
                (rec false u.2 x.key (j+q) ((R.drop q).take p)).bind fun b =>
                  (rec false t.2 x.key (j+q+p) ((R.drop q).drop p)).bind fun c =>
                    fin (cnfAdd (cnfAdd a b) c) towNote
          else none
      else none
""")
e.rep("""  rcases orElse_split h with h|h
  swap
  · obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
""","""  rcases orElse_split h with h|h
  swap
  rcases orElse_split h with h|h
  swap
  · obtain ⟨q1,hq,h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    swap
    · cases h
    next eT =>
    obtain ⟨p,hp,h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    swap
    · cases h
    next er =>
    obtain ⟨t,ht,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u,hu,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c2,h2,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c3,h3,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,aa,da,ia,wa⟩ := hr _ _ _ _ h1
    obtain ⟨a',aa',da',ia',wa'⟩ := hr _ _ _ _ h2
    obtain ⟨a2,aa2,da2,ia2,wa2⟩ := hr _ _ _ _ h3
    have l1 := take_len hq
    have l2 := take_len hp
    refine ⟨.nst s a a' a2,by rw [Wd.At]; exact ⟨as,aa,aa',aa2⟩,?_,?_,
      fun hb => by rw [Wd.fin,key_fin ks]; exact q hb,
      by simp only [Wd.has]; exact wants_split ht (wants_split hu wa wa') wa2,rfl⟩
    · have l3 : j+q1+p+(((S.dropLast.dropLast.dropLast).drop q1).drop p).length =
          j+(S.dropLast.dropLast.dropLast).length := by
        rw [List.length_drop,List.length_drop]
        have := List.mem_range.mp hq
        have := List.mem_range.mp hp
        rw [List.length_drop] at this
        omega
      rw [Wd.den,nestS]
      simp only [da,l1,da',l2,da2,l3]
      rw [← er]
      conv_rhs => rw [eT]
      sorry
    · rw [Wd.inc,ks,Option.bind_some,ia,Option.bind_some,ia',Option.bind_some,ia2]; exact h
  · obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
""")
e.after("  | .ovr _ a _ _ => a.atoms\n","  | .nst _ a b c => (a.atoms ++ b.atoms) ++ c.atoms\n")
e.after("""  | .ovr _ a X _, j => by
    rw [Wd.den,Product.placed,List.length_append]; exact Nat.add_pos_left (a.pos j) _
""","""  | .nst _ a b c, j => by rw [Wd.den,nestS,List.length_append]; exact Nat.succ_pos _
""")
e.before("""  | .ptr s a b, k, c, gk, h, ne => by
""","""  | .nst s a b d, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne' =>
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    by_cases ea : x.isEmpty = true
    · by_cases eb : y.isEmpty = true
      · by_cases ec : z.isEmpty = true
        · rw [List.isEmpty_iff] at ea eb ec
          subst ea eb ec
          exact absurd rfl ne'
        · obtain ⟨t,m,e⟩ := Wd.occ d gk hz ec
          exact ⟨t,List.mem_append_right _ m,e⟩
      · obtain ⟨t,m,e⟩ := Wd.occ b gk hy eb
        exact ⟨t,List.mem_append_left _ (List.mem_append_right _ m),e⟩
    · obtain ⟨t,m,e⟩ := Wd.occ a gk hx ea
      exact ⟨t,List.mem_append_left _ (List.mem_append_left _ m),e⟩
""")
e.before("""  | .ptr _ a b, x, h, j => by
""","""  | .nst _ a b d, x, h, j => by
    rw [Wd.den]
    exact nest_rows (fun s j => x.step j) (fun m => Wd.occ_rows a m) (fun m => Wd.occ_rows b m)
      (fun m => Wd.occ_rows d m) (by simpa only [Wd.atoms,List.mem_append] using h) j
""")
e.before("theorem Wd.occ_rows : ∀","""/-- Rows found in one of the three words are found in the nested pointer row. -/
theorem nest_rows {A B C : ℕ → Pat} (X : Unit → ℕ → Pat) {p q r : Prop}
    (a : p → ∀ j, ∃ L R, L ++ X () (j+L.length) ++ R = A j)
    (b : q → ∀ j, ∃ L R, L ++ X () (j+L.length) ++ R = B j)
    (c : r → ∀ j, ∃ L R, L ++ X () (j+L.length) ++ R = C j) (h : (p ∨ q) ∨ r) (j : ℕ) :
    ∃ L R, L ++ X () (j+L.length) ++ R = nestS A B C j := by
  simp only [nestS]
  rcases h with (h|h)|h
  · obtain ⟨L,R,e⟩ := a h j
    refine ⟨L,?_,?_⟩
    swap
    · rw [← e]; simp only [List.append_assoc]; rfl
  · obtain ⟨L,R,e⟩ := b h (j+(A j).length)
    refine ⟨A j ++ L,?_,?_⟩
    swap
    · rw [← e,List.length_append,← Nat.add_assoc]; simp only [List.append_assoc]; rfl
  · obtain ⟨L,R,e⟩ := c h (j+(A j).length+(B (j+(A j).length)).length)
    refine ⟨A j ++ (B (j+(A j).length) ++ L),?_,?_⟩
    swap
    · rw [← e,List.length_append,List.length_append,← Nat.add_assoc,← Nat.add_assoc]
      simp only [List.append_assoc]; rfl

""")
e.before("""  | .ptr _ x y, _, a, h => by
""","""  | .nst _ x y w, _, a, h => by
    rw [Wd.At] at a
    exact (List.mem_append.mp h).elim (fun h => (List.mem_append.mp h).elim (x.at_atoms a.2.1)
      (y.at_atoms a.2.2.1)) (w.at_atoms a.2.2.2)
""")
# completeness: existing ovr is now one alternative deeper from the right
e.rep("""    refine isSome_orElse (isSome_orElse (range_hit (m:=(x.den j).length)
      (by rw [List.length_append,relabel_len]; omega) ?_))
""","""    refine isSome_orElse (isSome_orElse (isSome_orElse' (range_hit (m:=(x.den j).length)
      (by rw [List.length_append,relabel_len]; omega) ?_)))
""")
e.before("""  | ptr s x x' =>
""","""  | nst s x x' x2 =>
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c2,h2,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c3,h3,he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    rw [Wd.fin,key_fin hk] at fi
    simp only [Wd.has] at wa
    obtain ⟨t0,ht0,w12,w3⟩ := splits_of wa
    obtain ⟨u,hu,w1,w2⟩ := splits_of w12
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := (Wd.cat (.cat x x') x2).occ (c:=cnfAdd (cnfAdd c1 c2) c3) g'
      (by rw [Wd.inc,Wd.inc,h1,Option.bind_some,h2,Option.map_some,Option.bind_some,h3]; rfl) ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    set A := x.den j with hA
    set B := x'.den (j+A.length) with hB
    set C := x2.den (j+A.length+B.length) with hC
    have e1 : (Wd.nst s x x' x2).den j = (A ++ (B ++ C)) ++ [nodeRow (j+A.length) (j+(A ++ (B ++ C)).length)] ++
        [nodeRow j (j+(A ++ (B ++ C)).length+1)] ++
        [nodeRow (j+A.length+B.length) (j+(A ++ (B ++ C)).length+2)] := by
      have l3 : j+(A ++ (B ++ C)).length = j+A.length+B.length+C.length := by
        simp only [List.length_append]; omega
      rw [Wd.den,l3]
      simp only [nestS,List.append_assoc]
      rfl
    have pB : 0 < B.length := x'.pos _
    have pC : 0 < C.length := x2.pos _
    have lA : (x.den j).length = A.length := rfl
    have lB : (x'.den (j+A.length)).length = B.length := rfl
    have lC : (x2.den (j+A.length+B.length)).length = C.length := rfl
    rw [e1] at l lK ⊢
    simp only [List.length_append,List.length_singleton] at l lK
    rw [shutT,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [guard_pass (by rw [kt]; exact fi)]
    refine isSome_orElse (isSome_orElse (isSome_orElse ?_))
    rw [List.dropLast_concat,List.dropLast_concat,List.dropLast_concat]
    refine range_hit (m:=A.length) (by simp only [List.length_append]; omega) ?_
    rw [if_pos rfl]
    refine range_hit (m:=B.length) (by rw [List.drop_left]; simp only [List.length_append]; omega) ?_
    rw [if_pos rfl,List.findSome?_isSome_iff]
    refine ⟨t0,ht0,?_⟩
    rw [List.findSome?_isSome_iff]
    refine ⟨u,hu,?_⟩
    have n1 := h.next j' fun r a b => (x.spec ok g' j' a b h1).pass
    have n2 := n1.next j' fun r a b => (x'.spec ok g' j' a b h2).pass
    rw [List.take_left,List.drop_left,List.take_left,List.drop_left,kt,
      H x false u.1 k' _ j g' j' h a.2.1 (fun z hz => mem z (List.mem_append_left _
        (List.mem_append_left _ hz))) (fun q => by cases q) w1 h1 (by omega) (by omega),Option.bind_some,
      H x' false u.2 k' _ (j+A.length) g' j' n1 a.2.2.1 (fun z hz => mem z (List.mem_append_left _
        (List.mem_append_right _ hz))) (fun q => by cases q) w2 h2 (by omega) (by omega),Option.bind_some,
      H x2 false t0.2 k' _ (j+A.length+B.length) g' j' n2 a.2.2.2
        (fun z hz => mem z (List.mem_append_right _ hz)) (fun q => by cases q) w3 h3
        (by omega) (by omega),Option.bind_some]
    dsimp only
    rw [if_neg ne,he]
    rfl
""")
e.before("""  | .ptr s x y, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, l, lK => by
""","""  | .nst s x y w, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, l, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [wordT]
    exact isSome_orElse (isSome_orElse' (shutT_complete ok
      (fun e' => wordT_complete tg hg hc ok e' f) _ rfl h a mem fi wa he l lK))
""")
e.before("""  | .ptr s a b, k, c, h, t, m => by
""","""  | .nst s a b d, k, c, h, t, m => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,_⟩ := Option.bind_eq_some_iff.mp h
    exact (List.mem_append.mp m).elim (fun m => (List.mem_append.mp m).elim (Wd.atoms_key a hx t)
      (Wd.atoms_key b hy t)) (Wd.atoms_key d hz t)
""")
e.before("""  | .ptr _ a b, X, h => by
""","""  | .nst _ a b d, X, h => by
    have go : ∀ {s : Sp}, s ∈ (a.atoms ++ b.atoms) ++ d.atoms →
        (∀ j, ∃ A R, A ++ Product.placed s.step X (j+A.length) ++ R = nestS a.den b.den d.den j) →
        ∃ s ∈ (Wd.nst ‹_› a b d).atoms, s.has X = true ∨
          ∀ j, ∃ A R, A ++ Product.placed s.step X (j+A.length) ++ R = (Wd.nst ‹_› a b d).den j :=
      fun m h => ⟨_,m,.inr (by rw [Wd.den]; exact h)⟩
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with h|h
      · obtain ⟨s,m,h⟩ := Wd.has_rows a h
        have m := List.mem_append_left d.atoms (List.mem_append_left b.atoms m)
        rcases h with h|h
        · exact ⟨s,m,.inl h⟩
        · exact go m (nest_rows (p:=True) (q:=False) (r:=False) (fun _ => Product.placed s.step X)
            (fun _ => h) (fun h => h.elim) (fun h => h.elim) (.inl (.inl trivial)))
      · obtain ⟨s,m,h⟩ := Wd.has_rows b h
        have m := List.mem_append_left d.atoms (List.mem_append_right a.atoms m)
        rcases h with h|h
        · exact ⟨s,m,.inl h⟩
        · exact go m (nest_rows (p:=False) (q:=True) (r:=False) (fun _ => Product.placed s.step X)
            (fun h => h.elim) (fun _ => h) (fun h => h.elim) (.inl (.inr trivial)))
    · obtain ⟨s,m,h⟩ := Wd.has_rows d h
      have m := List.mem_append_right (a.atoms ++ b.atoms) m
      rcases h with h|h
      · exact ⟨s,m,.inl h⟩
      · exact go m (nest_rows (p:=False) (q:=False) (r:=True) (fun _ => Product.placed s.step X)
          (fun h => h.elim) (fun h => h.elim) (fun _ => h) (.inr trivial))
""")
e.done()
