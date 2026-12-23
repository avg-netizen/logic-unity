exec(open('edit1.py').read().split("# ---- Syn")[0])
e=E('TreeRead.lean')
e.after("  | .ptr s a b => s.At n ∧ a.At n ∧ b.At n\n","  | .ovr s a _ m => s.At n ∧ a.At n ∧ m ≤ n\n")
e.rep("def shutT (rec","def shutT (n : ℕ) (rec")
e.rep("""    if T = W ++ [nodeRow j (j+W.length)] then
      (if S""","""    (if T = W ++ [nodeRow j (j+W.length)] then
      (if S""")
e.rep("""            (rec false t.2 x.key (j+q) (W.drop q)).bind fun b => fin (cnfAdd a b) omegaNote
        else none
    else none
""","""            (rec false t.2 x.key (j+q) (W.drop q)).bind fun b => fin (cnfAdd a b) omegaNote
        else none
    else none).orElse fun _ =>
    (List.range S.length).findSome? fun m =>
      let X := unl (j-3) (j-4+m) (S.drop m)
      if S = S.take m ++ relabel (j-3) (j-4+m) X then (smallG n X).bind fun f =>
        if f = 0 then none else (rec false h x.key j (S.take m)).bind fun c => fin c f
      else none
""")
e.rep("shutT (wordT n g cs D f) cs D b h","shutT n (wordT n g cs D f) cs D b h")
e.rep("shutT (wordT n g cs (pureD w) (S.length+1)) cs","shutT n (wordT n g cs (pureD w) (S.length+1)) cs")
e.rep("shutT (wordT n g cs D f) cs D b q","shutT n (wordT n g cs D f) cs D b q")
e.rep("(h : shutT rec cs D b qq k j S = some c)","(h : shutT n rec cs D b qq k j S = some c)")
e.rep("""    rw [Wd.inc,ks,Option.bind_some,ia]; exact h
  split at h
  swap
  · cases h
  next eT =>
""","""    rw [Wd.inc,ks,Option.bind_some,ia]; exact h
  rcases orElse_split h with h|h
  swap
  · obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    swap
    · cases h
    next er =>
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next f0 =>
    obtain ⟨c',hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,aa,da,ia,wa⟩ := hr _ _ _ _ hw
    refine ⟨.ovr s a _ n,by rw [Wd.At]; exact ⟨as,aa,le_rfl⟩,by
      rw [Wd.den,Product.placed,da,take_len hm]; exact er.symm,?_,
      fun hb => by rw [Wd.fin,key_fin ks]; exact q hb,by simp only [Wd.has]; exact wa,rfl⟩
    split at h
    · cases h
    next ne =>
    rw [Wd.inc,ks,Option.bind_some,ia,Option.bind_some,hf,Option.bind_some,
      if_neg (not_or.mpr ⟨ne,f0⟩)]
    exact h
  split at h
  swap
  · cases h
  next eT =>
""")
e.after("  | .ptr _ a b => a.atoms ++ b.atoms\n","  | .ovr _ a _ _ => a.atoms\n")
e.after("  | .ptr _ a b, j => by rw [Wd.den,ptrStep,List.length_append]; exact Nat.succ_pos _\n","""  | .ovr _ a X _, j => by
    rw [Wd.den,Product.placed,List.length_append]; exact Nat.add_pos_left (a.pos j) _
""")
e.before("""  | .ptr s a b, k, c, gk, h, ne => by
""","""  | .ovr s a X n, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne' =>
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    exact Wd.occ a gk hc (not_or.mp ne').1
""")
e.before("""  | .ptr _ a b, x, h, j => by
""","""  | .ovr _ a X _, x, h, j => by
    obtain ⟨A,R,e⟩ := Wd.occ_rows a h j
    exact ⟨A,R ++ relabel (j-3) (j-4+(a.den j).length) X,by
      rw [Wd.den,Product.placed,← List.append_assoc,e]⟩
""")
e.before("""  | .ptr _ x y, _, a, h => by
""","""  | .ovr _ x _ _, _, a, h => by rw [Wd.At] at a; exact x.at_atoms a.2.1 h
""")
# completeness of shutT
e.rep("""    refine isSome_orElse ?_
    rw [List.dropLast_concat,List.dropLast_concat,if_pos rfl]
    refine isSome_orElse' ?_
    rw [if_pos rfl,kt,""","""    refine isSome_orElse (isSome_orElse' ?_)
    rw [List.dropLast_concat,List.dropLast_concat,if_pos rfl]
    refine isSome_orElse' ?_
    rw [if_pos rfl,kt,""")
e.rep("""    refine isSome_orElse ?_
    rw [List.dropLast_concat,List.dropLast_concat,if_pos rfl]
    refine isSome_orElse (range""","""    refine isSome_orElse (isSome_orElse' ?_)
    rw [List.dropLast_concat,List.dropLast_concat,if_pos rfl]
    refine isSome_orElse (range""")
e.before("""  | ptr s x x' =>
""","""  | ovr s x X m =>
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨t',ht',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    obtain ⟨ne,f0⟩ := not_or.mp ne
    rw [Wd.fin,key_fin hk] at fi
    simp only [Wd.has] at wa
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := x.occ g' hc' ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    have pX : 0 < X.length := by
      rcases X.eq_nil_or_concat with rfl|⟨A,r,rfl⟩
      · exact absurd (hasRankRaw_unique (smallG_sound ht').rank unit.rank) (small_ne_one f0)
      · simp
    have px := x.pos j
    have e1 : (Wd.ovr s x X m).den j =
        x.den j ++ relabel (j-3) (j-4+(x.den j).length) X := by rw [Wd.den]; rfl
    rw [e1] at l lK ⊢
    rw [List.length_append,relabel_len] at l lK
    rw [shutT,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [guard_pass (by rw [kt]; exact fi)]
    refine isSome_orElse (isSome_orElse (range_hit (m:=(x.den j).length)
      (by rw [List.length_append,relabel_len]; omega) ?_))
    dsimp only
    rw [List.drop_left,List.take_left,unl_relabel,if_pos rfl,smallG_mono a.2.2 ht',Option.bind_some,
      if_neg f0,kt,
      H x false q k' _ j g' j' h a.2.1 mem (fun q => by cases q) wa hc' (by omega) (by omega),
      Option.bind_some,if_neg ne,he]
    rfl
""")
e.before("""  | .ptr s x y, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, l, lK => by
""","""  | .ovr s x X m, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, l, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [wordT]
    exact isSome_orElse (isSome_orElse' (shutT_complete ok
      (fun e' => wordT_complete tg hg hc ok e' f) _ rfl h a mem fi wa he l lK))
""")
e.before("""  | .ptr s a b, k, c, h, t, m => by
""","""  | .ovr s a X n, k, c, h, t, m => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,_⟩ := Option.bind_eq_some_iff.mp h
    exact Wd.atoms_key a hc t m
""")
e.before("""  | .ptr _ a b, X, h => by
""","""  | .ovr _ a Y _, X, h => by
    obtain ⟨s,m,h⟩ := Wd.has_rows a h
    refine ⟨s,m,h.imp id fun h j => ?_⟩
    obtain ⟨A,R,e⟩ := h j
    exact ⟨A,R ++ relabel (j-3) (j-4+(a.den j).length) Y,by
      rw [Wd.den,Product.placed,← List.append_assoc,e]⟩
""")
e.done()
# ---- Fast
e=E('TreeFast.lean')
e.after("  | .ptr _ a b => a.trees ++ b.trees\n","  | .ovr _ a _ _ => a.trees\n")
e.before("  | .ptr _ _ _, _, _, _, _, _, h => absurd h List.not_mem_nil\n","  | .ovr _ _ _ _, _, _, _, _, _, h => absurd h List.not_mem_nil\n")
e.before("""  | .ptr s x y => by
    obtain ⟨a,h⟩ := s.at_ev
""","""  | .ovr s x _ m => by
    obtain ⟨a,h⟩ := s.at_ev
    obtain ⟨b,k⟩ := x.at_ev
    exact ⟨max a (max b m),fun n l => by
      rw [Wd.At]; exact ⟨h n (by omega),k n (by omega),by omega⟩⟩
""")
e.done()
# ---- All
e=E('TreeAll.lean')
e.after("  | .ptr _ a b => a.Small D ∧ b.Small D\n","  | .ovr _ a X n => (∃ f, smallG n X = some f ∧ f ≠ 0) ∧ a.Small D\n")
e.after("  | .ptr _ a b => a.FineW ∧ b.FineW\n","  | .ovr _ a X n => (∃ f, smallG n X = some f ∧ f ≠ 0) ∧ a.FineW\n")
e.before("  | .ptr _ x y, h, b => ⟨fine_small","  | .ovr _ x _ _, h, b => ⟨h.1,fine_small x h.2 b⟩\n")
e.before("  | .ptr _ a b, X, h => Bool.or_eq_true_iff.mpr\n","  | .ovr _ a _ _, X, h => Wd.trees_has a h\n")
e.before("""  | .cat a b, h => by
    rw [Wd.Small] at h
""","""  | .ovr _ a X n, h => by
    rw [Wd.Small] at h
    obtain ⟨⟨f,hf,f0⟩,h⟩ := h
    obtain ⟨a',s,k,c,t⟩ := small_top a h
    have g := (s.jumps t.key).1
    have ne : ¬ (c.isEmpty = true ∨ f = 0) := not_or.mpr ⟨t.sum.ne,f0⟩
    refine ⟨.ovr s a' X n,s,k,cnfMulPow c f,by rw [Wd.den,Wd.den,t.den],t.has,t.key,t.small,?_,
      t.sum.mul _,fun k' g' lt => ?_,rfl,fun _ => ⟨by rw [Wd.fin,key_fin t.key,sameS_refl g],
        opAmt_mul (small_pos f0) c⟩⟩
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,hf,Option.bind_some,if_neg ne,
        absorbS_same g]
    · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,hf,Option.bind_some,if_neg ne,
        absorbS_low g' g t.small (t.sum.mul _).lead lt]
""")
e.before("/-- **Every word of small steps has a sum in its largest step.** -/\n","""theorem small_pos {f : NONote} (h : f ≠ 0) : 0 < f := by
  change (0:NONote).repr < f.repr
  exact pos_iff_ne_zero.mpr (small_ne_zero h)

""")
e.done()
