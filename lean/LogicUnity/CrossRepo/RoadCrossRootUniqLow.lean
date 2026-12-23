import LogicUnity.CrossRepo.RoadCrossRootUniqLower
/-!
# The lower bound, second part: a larger letter, and the induction over trees
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
/-! ## A larger letter -/

theorem sum_unique (g : Good c) (g' : Good d) (h : cnfVal εF c = cnfVal εF d) : c = d :=
  (unique_pair epsilon_jump (cnfWt c+1)).2 _ _ (Nat.lt_succ_self _) g.clean g'.clean g.sorted g'.sorted h

theorem idxK_good {S : O → O} {z : O} (h : IdxK i εF S c z) : Good c :=
  ⟨h.sorted,h.clean,fun o e m w q => (digs_of_fine _ h.print o e m w q).lower (Nat.zero_le _)⟩

/-- The parts of a step have no index in it. -/
theorem idx_part {x : Expr} (hu : GoodE u) (hv : GoodE v) (hx : GoodE x) (h : x = u ∨ x = v) :
    idxDS i u v (pureD x) = [] := by
  have q := idxDS_ok (k:=i) hu hv (pureD_ok hx)
  have g := epsilon_jump
  have j := support epsilon_jump i
  have nS := section_normal j.normal j.eps (u.val εF) (v.val εF)
  by_contra ne
  have w := omega_le_sum (none_pos_of_fine _ q.print) ne
  have l : (pureD x).rank ≤ sectionAfter (stage εF i) (u.val εF) (v.val εF) 0 := by
    rw [pureD_rank]
    rcases h with rfl|rfl
    · exact (section_gt j.normal j.eps _ _ 0).le
    · exact (TransfiniteVeblenCodeSem.le_diag _ j.normal (j.eps.pos 0) _).trans ((TransfiniteVeblenCodeSem.sec_normal _ j.normal (j.eps.pos 0) _).strictMono.monotone zero_le)
  have o : offset (sectionAfter (stage εF i) (u.val εF) (v.val εF)) (pureD x).rank ≤ 1 :=
    (offset_spec nS _).2 (l.trans_lt (nS.strictMono zero_lt_one))
  exact absurd (w.trans (q.lo.trans o)) (not_le.mpr one_lt_omega0)

/-- A sum above the larger letter absorbs its index. -/
theorem idx_absorb {x : Expr} (hu : GoodE u) (hv : GoodE v) (hx : GoodE x) (gd : Good d)
    (h : x.val εF*ω ≤ cnfVal εF d) : cnfAdd (idxDS i u v (pureD x)) d = d := by
  have q := idxDS_ok (k:=i) hu hv (pureD_ok hx)
  have j := support epsilon_jump i
  have nS := section_normal j.normal j.eps (u.val εF) (v.val εF)
  have gi := idxK_good q
  refine sum_unique (gi.add gd) gd ?_
  rw [gi.val_add gd]
  have o : offset (sectionAfter (stage εF i) (u.val εF) (v.val εF)) (pureD x).rank ≤ (pureD x).rank+1 :=
    (offset_spec nS _).2 ((Order.lt_add_one_iff.mpr le_rfl).trans_le nS.strictMono.le_apply)
  have e : x.val εF*ω = (ω:O)^(x.val εF+1) := by rw [opow_add,opow_one,x.val_eps epsilon_jump]
  rw [pureD_rank] at o
  have l : x.val εF+1 < (ω:O)^(x.val εF+1) := by
    rw [← e]
    have p := x.val_pos epsilon_jump
    have p1 : 1 ≤ x.val εF := Order.one_le_iff_pos.mpr p
    calc x.val εF+1 ≤ x.val εF+x.val εF := by gcongr
      _ = x.val εF*2 := (Ordinal.mul_two _).symm
      _ < x.val εF*ω := (isNormal_mul_right p).strictMono (by exact_mod_cast natCast_lt_omega0 2)
  exact Ordinal.add_of_omega0_opow_le ((by rw [← pureD_rank x] at l o ⊢; exact (q.lo.trans o).trans_lt (by rw [pureD_rank] at l ⊢; exact l))) (e ▸ h)

theorem idx_alt : ∀ x : Cnf, cD (.idx x) ≤ 3+cP x
  | [] => le_rfl
  | (none,g)::s => le_rfl
  | (some y,g)::s => by
    rw [cD]
    split
    · rw [cP]; omega
    · exact le_rfl

theorem nil_add : ∀ d : Cnf, cnfAdd [] d = d
  | [] => rfl
  | (_,_)::_ => rfl

theorem big_cost {o : Op} {x : Expr} {X : Pat} {E : Desc} {sh : Bool} (h : finS o k (pureD x) c = some E)
    (g : KGoodS k) (hx : GoodE x) (gc : Good c) (a : AL (some (X,x)) k sh c) (s : o ≠ .opn ∨ sh = true) :
    cD E ≤ 3+cS (kC k) c+oC o := by
  unfold finS at h
  split at h
  · cases h
  next ne =>
  have pc := val_pos_ne ne
  have dom : ∀ {d : Cnf}, opAmt o c = some d → x.val εF*ω ≤ cnfVal εF d ∨ KIn x k := by
    intro d hd
    refine a.imp (fun a => ?_) id
    obtain ⟨_,_,_,v⟩ := opAmt_spec hd gc pc
    rw [v]
    cases o with
    | opn =>
      rw [if_pos (s.resolve_left fun q => q rfl)] at a
      exact a
    | cls =>
      refine mul_le_mul' ?_ le_rfl
      split at a
      · exact (le_mul_left _ omega0_pos).trans a
      · exact a
    | inn =>
      refine mul_le_mul' ?_ (left_le_opow _ omega0_pos)
      split at a
      · exact (le_mul_left _ omega0_pos).trans a
      · exact a
  cases k with
  | none =>
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
    have a := amt_cost 2 hd
    obtain ⟨gd,_,nd,_⟩ := opAmt_spec hd gc pc
    have b := idx_alt d
    have e := cP_le d
    have t : cnfAdd [(some x,0)] d = d := by
      refine sum_unique ((hx.digit 0).add gd) gd ?_
      rw [(hx.digit 0).val_add gd,digit_val]
      have v := (dom hd).resolve_right id
      have q : x.val εF*ω = (ω:O)^(x.val εF+1) := by rw [opow_add,opow_one,x.val_eps epsilon_jump]
      refine Ordinal.add_of_omega0_opow_le (b:=x.val εF+1) ?_ (q ▸ v)
      conv_lhs => rw [← x.val_eps epsilon_jump]
      exact (opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_add_one_iff.mpr le_rfl)
    change cD (.idx (cnfAdd [(some x,0)] d)) ≤ _
    rw [t]
    change _ ≤ _+cS 2 c+_
    omega
  | some k =>
    obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨gd,_,nd,_⟩ := opAmt_spec hd gc pc
    split at h
    swap
    · cases h
    obtain rfl := Option.some.inj h
    have a := amt_cost (kC (some k)) hd
    have t : cnfAdd (idxDS k.1 k.2.1 k.2.2 (pureD x)) d = d := by
      rcases dom hd with v|v
      · exact idx_absorb g.1 g.2 hx gd v
      · rw [idx_part g.1 g.2 hx v,nil_add]
    rw [cD_pure,t]
    have b := headS_cost k.1 k.2.1 k.2.2 d nd
    have e := cH_le (stL k.1 (cE k.2.1) (cE k.2.2)) (stB k.1 k.2.1 k.2.2 d) d
    change cS (stL k.1 (cE k.2.1) (cE k.2.2)) d ≤ _ at a
    omega

/-! ## The induction -/

mutual
/-- **The lower bound**: a tree with long leaves has at least the cost of its description. -/
theorem Tr.lower : ∀ (t : Tr) {D : Desc}, t.Long → t.desc = some D → cD D ≤ t.rows.length
  | .leaf U n, D, l, h => by
    rw [Tr.desc] at h
    rw [Tr.Long] at l
    rw [Tr.rows]; exact l D h
  | .src p, D, l, h => by
    rw [Tr.desc] at h
    rw [Tr.Long] at l
    split at h
    next q =>
      obtain rfl := Option.some.inj h
      rw [Tr.rows,cD_pure]; exact l q
    next => cases h
  | .stub U, D, l, h => by
    rw [Tr.desc] at h
    rw [Tr.Long] at l
    obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
    have a := Tr.lower U l hE
    have b := Desc_add_cost E (U.reads hE).ok (Good.one omegaNote)
    have e : cP [(none,omegaNote)] = 3 := by decide
    have len : (innRows U.rows).length = U.rows.length + 3 := by simp [innRows,closeAt]
    rw [Tr.rows,len]; omega
  | .row o U s w, D, l, h => by
    rw [Tr.desc] at h
    rw [Tr.Long] at l
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    obtain ⟨g,jl⟩ := Sp.jumps s hk
    have ok := (U.reads hE).ok
    have a := Tr.lower U l.1 hE
    have b := (Wd.lower w l.2.2 ok g jl hc (slot U.rows) none trivial trivial).main.resolve_left id
    have e := finS_cost h g ok (Wd.spec w ok g jl le_rfl E.rank_eps hc).good
    have b := b.1
    change cS (kC k) c+0 ≤ _ at b
    rw [Tr.rows,op_len]; omega
  | .big o U X s w, D, l, h => by
    rw [Tr.desc] at h
    rw [Tr.Long] at l
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next t =>
    obtain ⟨Dx,hX,hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain rfl := asExpr_some hx
    obtain ⟨g,jl⟩ := Sp.jumps s hk
    have rx := X.reads hX
    have gx := (rx.ok.expr (asExpr_pure x)).1
    have a := Tr.lower U l.1 hE
    have ax := Tr.lower X l.2.1 hX
    rw [cD_pure] at ax
    have three := cD_three E
    have gc := (Wd.spec w rx.ok g jl le_rfl (pureD x).rank_eps hc).good
    have b := Wd.lower w l.2.2.2 rx.ok g jl hc (slot U.rows) (some (X.rows,x)) ⟨ax,rx⟩ t.2.1
    rw [Tr.rows,op_len]
    rcases b.main with b|b
    · have p := (Wd.lower w l.2.2.2 rx.ok g jl hc (slot U.rows) none trivial trivial).main.resolve_left id
      have p := p.1
      change cS (kC k) c+0 ≤ _ at p
      have e := big_cost h g gx gc b (t.1.imp id fun q => q.1)
      omega
    · have b := b.1
      change cS (kC k) c+cE x ≤ _ at b
      have e := finS_cost h g rx.ok gc
      rw [cD_pure] at e
      omega
theorem Sp.lower : ∀ (s : Sp) {k : SKey}, s.Long → s.key = some k → ∀ j, kC k ≤ (s.step j).length
  | .eps, k, _, h, j => by
    rw [Sp.key] at h
    obtain rfl := Option.some.inj h
    exact le_rfl
  | .ins i p q, k, l, h, j => by
    rw [Sp.key] at h
    rw [Sp.Long] at l
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
    have a := Tr.lower p l.1 hp
    have b := Tr.lower q l.2 hq
    rw [← expr_cost hu] at a
    rw [← expr_cost hv] at b
    rw [Sp.step,stp_count]
    change stL i (cE u) (cE v) ≤ _
    rw [stL,stL]; omega
theorem Wd.lower : ∀ (w : Wd) {D : Desc} {k : SKey} {L : ℕ → Pat} {c : Cnf}, w.Long → D.Ok → KGoodS k →
    Jumps L (fnS k) → w.inc D k = some c → ∀ j, WL w k w.shut c (w.den j).length
  | .one s, D, k, L, c, l, ok, g, jl, h, j => by
    rw [Wd.inc] at h
    rw [Wd.Long] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    refine WL.absorb g (s.jumps hk).1 h (WL.atom (r:=0) hk j (Sp.lower s l hk j) (by rw [Wd.den]; rfl) ?_
      (fun p o => by simp [Wd.dep]) (fun p => by simp [Wd.dS]) fun X x _ q => .inl q)
    rw [cS,cS]; exact le_rfl
  | .put s X, D, k, L, c, l, ok, g, jl, h, j => by
    rw [Wd.inc] at h
    rw [Wd.Long] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Dx,hx,hw'⟩ := Option.bind_eq_some_iff.mp hw
    have a := Tr.lower X l.2 hx
    rw [← expr_cost hw'] at a
    refine WL.absorb g (s.jumps hk).1 h (WL.atom (r:=X.rows.length) hk j (Sp.lower s l.1 hk j)
      (by rw [Wd.den,Product.placed,List.length_append,relabel_len]) ?_
      (fun p o => by simp [Wd.dep]) (fun p => by simp [Wd.dS]) fun Y y r q => ?_)
    · rw [cS,cS]
      have : nN (0:NONote).1 = 0 := rfl
      omega
    · refine (Bool.or_eq_true_iff.mp q).imp id fun q => ?_
      obtain rfl := of_decide_eq_true q
      obtain rfl := Tr.same hw r
      exact ⟨le_rfl,(digit_val _).ge⟩
  | .sm s X n, D, k, L, c, l, ok, g, jl, h, j => by
    rw [Wd.inc] at h
    rw [Wd.Long] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    have a := l.2 f hf
    refine WL.absorb g (s.jumps hk).1 h (WL.atom (r:=X.length) hk j (Sp.lower s l.1 hk j)
      (by rw [Wd.den,Product.placed,List.length_append,relabel_len]) ?_
      (fun p o => by simp [Wd.dep]) (fun p => by simp [Wd.dS]) fun Y y r q => .inl q)
    rw [cS,cS]; omega
  | .cat a b, D, k, L, c, l, ok, g, jl, h, j => by
    rw [Wd.inc] at h
    rw [Wd.Long] at l
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    have gx := (Wd.spec a ok g jl le_rfl D.rank_eps hx).good
    have gy := (Wd.spec b ok g jl le_rfl D.rank_eps hy).good
    rw [Wd.den,Calc.two,List.length_append]
    exact WL.cat gx gy (Wd.lower a l.1 ok g jl hx _) (Wd.lower b l.2 ok g jl hy _)
  | .cap s a, D, k, L, c, l, ok, g, jl, h, j => by
    rw [Wd.inc] at h
    rw [Wd.Long] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    obtain ⟨g',jl'⟩ := s.jumps hk
    have gx := (Wd.spec a ok g' jl' le_rfl D.rank_eps hx).good
    have b := Wd.lower a l.2 ok g' jl' hx j
    refine WL.absorb g g' h ?_
    rw [Wd.den,capStep,List.length_append]
    exact fun m o q => (b m o (by cases m <;> exact q)).cap fun h => h.mul gx (big_pos 0 (by rw [nOne_repr,opow_zero]))
  | .inn s a, D, k, L, c, l, ok, g, jl, h, j => by
    rw [Wd.inc] at h
    rw [Wd.Long] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    obtain ⟨g',jl'⟩ := s.jumps hk
    have gx := (Wd.spec a ok g' jl' le_rfl D.rank_eps hx).good
    refine WL.absorb g g' h (WL.close gx (Wd.lower a l.2 ok g' jl' hx j)
      (big_pos 1 (by rw [omegaNote_repr,opow_one])) ?_ (fun m q => by cases m <;> exact q)
      (fun p o => by simp [Wd.dep]) (fun p => by simp [Wd.dS]))
    have : nN omegaNote.1 = 2 := by decide
    rw [Wd.den,innStep,capStep]
    simp only [List.length_append,List.length_singleton]; omega
  | .ptr s a b, D, k, L, c, l, ok, g, jl, h, j => by
    rw [Wd.inc] at h
    rw [Wd.Long] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    obtain ⟨g',jl'⟩ := s.jumps hk
    have gx := (Wd.spec a ok g' jl' le_rfl D.rank_eps hx).good
    have gy := (Wd.spec b ok g' jl' le_rfl D.rank_eps hy).good
    refine WL.absorb g g' h (WL.close (gx.add gy) (WL.cat gx gy (Wd.lower a l.2.1 ok g' jl' hx j)
      (Wd.lower b l.2.2 ok g' jl' hy (j+(a.den j).length)))
      (big_pos 1 (by rw [omegaNote_repr,opow_one])) ?_ (fun m q => by cases m <;> exact q)
      (fun p o => by simp [Wd.dep]) (fun p => by simp [Wd.dS]))
    have : nN omegaNote.1 = 2 := by decide
    rw [Wd.den,ptrStep,capStep,Calc.two]
    simp only [List.length_append,List.length_singleton]; omega
  | .ovr s a X n, D, k, L, c, l, ok, g, jl, h, j => by
    rw [Wd.inc] at h
    rw [Wd.Long] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨g',jl'⟩ := s.jumps hk
    have gx := (Wd.spec a ok g' jl' le_rfl D.rank_eps hx).good
    have := l.2.2 f hf
    refine WL.absorb g g' h (WL.close gx (Wd.lower a l.2.1 ok g' jl' hx j)
      (note_pos fun q => ne (.inr q)) ?_ (fun m q => by cases m <;> exact q)
      (fun p o => by simp [Wd.dep]) (fun p => by simp [Wd.dS]))
    rw [Wd.den,Product.placed,List.length_append,relabel_len]; omega
  | .nst s a b e, D, k, L, c, l, ok, g, jl, h, j => by
    rw [Wd.inc] at h
    rw [Wd.Long] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    obtain ⟨g',jl'⟩ := s.jumps hk
    have gx := (Wd.spec a ok g' jl' le_rfl D.rank_eps hx).good
    have gy := (Wd.spec b ok g' jl' le_rfl D.rank_eps hy).good
    have gz := (Wd.spec e ok g' jl' le_rfl D.rank_eps hz).good
    refine WL.absorb g g' h (WL.close ((gx.add gy).add gz) (WL.cat (gx.add gy) gz (WL.cat gx gy
      (Wd.lower a l.2.1 ok g' jl' hx j) (Wd.lower b l.2.2.1 ok g' jl' hy (j+(a.den j).length)))
      (Wd.lower e l.2.2.2 ok g' jl' hz (j+(a.den j).length+(b.den (j+(a.den j).length)).length)))
      (big_pos _ towNote_repr) ?_ (fun m q => by cases m <;> exact q)
      (fun p o => by simp [Wd.dep]) (fun p => by simp [Wd.dS]))
    have : nN towNote.1 = 3 := by decide
    rw [Wd.den,nestS]
    simp only [List.length_append,List.length_singleton]; omega
  | .hi s w N, D, k, L, c, l, ok, g, jl, h, j => by
    rw [Wd.inc] at h
    rw [Wd.Long] at l
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have wd : N+2 ≤ w.wide := not_not.mp fun q => ne (.inr q)
    obtain ⟨g',jl'⟩ := s.jumps hk
    have gx := (Wd.spec w ok g' jl' le_rfl D.rank_eps hx).good
    have tp : ∃ y : O, (towN N).repr = (ω:O)^y := by
      cases N with
      | zero => exact ⟨_,towNote_repr⟩
      | succ N => exact ⟨_,powN_repr (towN N)⟩
    obtain ⟨y,hy⟩ := tp
    refine WL.absorb g g' h (WL.close gx (Wd.lower w l.2 ok g' jl' hx j)
      (big_pos y hy) ?_ (fun m q => by cases m <;> exact q)
      (fun p o => by simp [Wd.dep]) (fun p => by simp [Wd.dS]))
    have : nN (towN N).1 = N+3 := nN_tow N
    rw [Wd.hi_den wd,List.length_append,List.length_append,zrows_len,List.length_reverse,flA_length,
      List.length_singleton]
    omega
  | .mk s w p v, D, k, L, c, l, ok, g, jl, h, j => by
    rw [Wd.inc] at h
    rw [Wd.Long] at l
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    obtain ⟨g',jl'⟩ := s.jumps hk
    have gx := (Wd.spec w ok g' jl' le_rfl D.rank_eps hx).good
    have b := Wd.lower w l.2 ok g' jl' hx j
    refine WL.absorb g g' h ?_
    rw [Wd.mk_den ht,List.length_append,rowsTo_length]
    exact fun m o q => (b m o (by cases m <;> exact q)).cut ht fun h => h.mul gx (rp_pos _ _)
end

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
