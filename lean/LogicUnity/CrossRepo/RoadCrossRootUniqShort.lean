import LogicUnity.CrossRepo.RoadCrossRootUniqLow
/-!
# A canonical tape of least length

`tS D` is a tree with description `D`, long leaves and exactly `cD D` rows. With `Tr.lower` its tape is
shortest among all tapes of trees with long leaves and this rank.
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
variable {t : Cnf}

/-! ## The tree -/

/-- The smallest base. -/
def tA : Tr := .leaf (Product.advance atomRows) 0

/-- The shorter literal leaf of `w`. -/
def tM (w : Expr) : Tr := match sO w with
  | some p => if (Src.im4 epsStep p).length ≤ (blkW w).length then .src p else .leaf (blkW w) 0
  | none => .leaf (blkW w) 0

theorem tM_len (w : Expr) : (tM w).rows.length = cM w := by
  unfold tM cM
  cases sO w with
  | none => dsimp only; rw [Tr.rows]
  | some p =>
    dsimp only
    split
    next h => rw [Tr.rows,min_eq_left h]
    next h => rw [Tr.rows,min_eq_right (not_le.mp h).le]

mutual
/-- The short tree of an expression. -/
def tE : Expr → Tr
  | .seed => .src .seed
  | .move i u v s => if s.isEmpty = true then tM (.move i u v s) else
      tH (.ins i (tE u) (tE v)) (stB i u v s) s
/-- A row over the first letter itself, or over the smallest base. -/
def tH (x : Sp) (b : Bool) : Cnf → Tr
  | [] => tA
  | (none,e)::t => .row .opn tA x (tW x (letW x none e) t)
  | (some w,e)::t => if b = true then .row .opn (tE w) x (tF x t) else
      .row .opn tA x (tW x (letW x (some (tE w)) e) t)
/-- The word of a nonempty sum. -/
def tF (x : Sp) : Cnf → Wd
  | [] => .one x
  | (none,e)::t => tW x (letW x none e) t
  | (some w,e)::t => tW x (letW x (some (tE w)) e) t
/-- The letters of a sum after a word. -/
def tW (x : Sp) (a : Wd) : Cnf → Wd
  | [] => a
  | (none,e)::t => tW x (.cat a (letW x none e)) t
  | (some w,e)::t => tW x (.cat a (letW x (some (tE w)) e)) t
end

/-- The digits of an ε-sum, one row each; a digit `ω^ω` is a `stub`. -/
def tP (U : Tr) : Cnf → Tr
  | [] => U
  | (none,e)::t => tP (if e = omegaNote then .stub U else .row .opn U .eps (letW .eps none e)) t
  | (some w,e)::t => tP (.row .opn U .eps (letW .eps (some (tE w)) e)) t

/-- **The short tree of a description.** -/
def tS : Desc → Tr
  | .low f => if ((noteC f.1).all fun d => d.1.isSome || decide (0 < d.2)) = true then tP tA (noteC f.1)
      else .leaf (tapeW (.low f)) 0
  | .idx ((some w,e)::t) => if e = 0 then tP (tE w) t else tP tA ((some w,e)::t)
  | .idx c => tP tA c

/-- **The short tape.** -/
def tapeS (D : Desc) : Pat := (tS D).rows

/-! ## Its length -/

theorem letW_len (x : Sp) (o : Option Tr) (e : NONote) (j : ℕ) : ((letW x o e).den j).length =
    (x.step j).length+(o.map fun X => X.rows.length).getD 0+nN e.1 := by
  cases o with
  | none =>
    rw [letW,Wd.den,Product.placed,List.length_append,relabel_len,nN_cut]; rfl
  | some X =>
    unfold letW
    dsimp only
    split_ifs with h
    · subst h
      rw [Wd.den,Product.placed,List.length_append,relabel_len]; rfl
    · rw [Wd.den,Wd.den,Product.placed,Product.placed,List.length_append,List.length_append,relabel_len,
        relabel_len,nN_cut]; rfl

theorem step_len (i : ℕ) (p q : Tr) (j : ℕ) : ((Sp.ins i p q).step j).length =
    stL i p.rows.length q.rows.length := by rw [Sp.step,stp_count]

mutual
theorem tE_len : ∀ w : Expr, (tE w).rows.length = cE w
  | .seed => by rw [tE,cE]; rfl
  | .move i u v s => by
    rw [tE,cE]
    split
    · exact tM_len _
    next ne =>
      have k : ∀ j, ((Sp.ins i (tE u) (tE v)).step j).length = stL i (cE u) (cE v) := fun j => by
        rw [step_len,tE_len u,tE_len v]
      exact tH_len s _ _ k fun h => by obtain ⟨w,d,t,rfl,_⟩ := stB_form h; exact ⟨w,0,d,t,rfl⟩
theorem tH_len : ∀ (c : Cnf) (x : Sp) (b : Bool) {m : ℕ}, (∀ j, (x.step j).length = m) →
    (b = true → ∃ w e d t, c = (some w,e)::d::t) → (tH x b c).rows.length = cH m b c
  | [], x, b, m, _, _ => by rw [tH,cH]; rfl
  | (none,e)::t, x, b, m, h, _ => by
    rw [tH,cH,Tr.rows,op_len,tW_len t x _ h,letW_len,h]
    change 3+_+0 = _
    simp only [Option.map_none,Option.getD_none]; omega
  | [(some w,e)], x, b, m, h, q => by
    rw [tH,cH]
    split
    next hb => obtain ⟨_,_,_,_,h⟩ := q hb; cases h
    · rw [Tr.rows,op_len,tW_len [] x _ h,letW_len,h]
      change 3+_+0 = _
      simp only [Option.map_some,Option.getD_some,tE_len w]; omega
  | (some w,e)::(none,e')::t, x, b, m, h, _ => by
    rw [tH,cH]
    split
    · rw [Tr.rows,op_len,tE_len w,tF,tW_len t x _ h,letW_len,h,cS]
      change _+_+0 = _
      simp only [Option.map_none,Option.getD_none]; omega
    · rw [Tr.rows,op_len,tW_len _ x _ h,letW_len,h]
      change 3+_+0 = _
      simp only [Option.map_some,Option.getD_some,tE_len w]; omega
  | (some w,e)::(some w',e')::t, x, b, m, h, _ => by
    rw [tH,cH]
    split
    · rw [Tr.rows,op_len,tE_len w,tF,tW_len t x _ h,letW_len,h,cS]
      change _+_+0 = _
      simp only [Option.map_some,Option.getD_some,tE_len w']; omega
    · rw [Tr.rows,op_len,tW_len _ x _ h,letW_len,h]
      change 3+_+0 = _
      simp only [Option.map_some,Option.getD_some,tE_len w]; omega
theorem tW_len : ∀ (c : Cnf) (x : Sp) (a : Wd) {m : ℕ}, (∀ j, (x.step j).length = m) → ∀ j,
    ((tW x a c).den j).length = (a.den j).length+cS m c
  | [], x, a, m, _, j => by rw [tW,cS]; rfl
  | (none,e)::t, x, a, m, h, j => by
    rw [tW,tW_len t x _ h,Wd.den,Calc.two,List.length_append,letW_len,h,cS]
    simp only [Option.map_none,Option.getD_none]; omega
  | (some w,e)::t, x, a, m, h, j => by
    rw [tW,tW_len t x _ h,Wd.den,Calc.two,List.length_append,letW_len,h,cS]
    simp only [Option.map_some,Option.getD_some,tE_len w]; omega
end

theorem inn_len (U : Pat) : (innRows U).length = U.length+3 := by simp [innRows,closeAt]

theorem eps_len (j : ℕ) : (Sp.eps.step j).length = 2 := rfl

theorem tP_len : ∀ (c : Cnf) (U : Tr), (tP U c).rows.length = U.rows.length+cP c
  | [], U => by rw [tP]; rfl
  | (none,e)::t, U => by
    rw [tP,tP_len t,cP,eC]
    by_cases h : e = omegaNote
    · rw [if_pos h,if_pos (congrArg Subtype.val h),Tr.rows,inn_len]; omega
    · rw [if_neg h,if_neg fun q => h (Subtype.ext q),Tr.rows,op_len,letW_len,eps_len]
      change _+_+0+_ = _
      simp only [Option.map_none,Option.getD_none]; omega
  | (some w,e)::t, U => by
    rw [tP,tP_len t,cP,Tr.rows,op_len,letW_len,eps_len]
    change _+_+0+_ = _
    simp only [Option.map_some,Option.getD_some,tE_len w]; omega

theorem noteC_cost : ∀ f : ONote, f.NF → cP (noteC f) = wN eC f
  | .zero, _ => rfl
  | .oadd g m r, h => by
    have k : ∀ (n : ℕ) (e : NONote) (t : Cnf), cP (List.replicate n (none,e) ++ t) = n*eC e.1+cP t := by
      intro n e t
      induction n with
      | zero => simp
      | succ n ih => rw [List.replicate_succ,List.cons_append,cP,ih,Nat.succ_mul]; omega
    rw [noteC,k,noteC_cost r h.snd,dif_pos h.fst,wN]

theorem blkWS_low : ∀ (c : Cnf) (U : Pat), (∀ d ∈ c, d.1 = none ∧ d.2 ≠ omegaNote) →
    (blkWS epsStep U c).length = U.length+cP c
  | [], U, _ => by rw [blkWS]; rfl
  | (some w,e)::t, U, h => by cases (h _ List.mem_cons_self).1
  | (none,e)::t, U, h => by
    have q := (h _ List.mem_cons_self).2
    rw [blkWS,blkWS_low t _ fun d m => h d (List.mem_cons_of_mem _ m),cP,eC,if_neg fun q' => q (Subtype.ext q'),
      List.length_append,Product.placed,List.length_append,relabel_len,nN_cut]
    change _+(2+_)+_ = _
    omega

/-- A notation with a digit `1` that is attained lies below `ω^ω`. -/
theorem low_digits {f : NONote} (h : Att (.low f))
    (q : ¬ ((noteC f.1).all fun d => d.1.isSome || decide (0 < d.2)) = true) :
    f.repr < (ω:O)^(ω:O) := by
  refine h.resolve_right fun l => q ?_
  rw [List.all_eq_true]
  intro d m
  have : (0:NONote) < d.2 := by
    change (0:NONote).repr < d.2.repr
    rw [zero_repr]; exact limit_digits f.1 f.2 l d m
  simp [this]

theorem small_digits {f : NONote} (h : f.repr < (ω:O)^(ω:O)) : ∀ d ∈ noteC f.1, d.1 = none ∧ d.2 ≠ omegaNote := by
  rintro ⟨o,e⟩ m
  obtain rfl : o = none := noteC_none _ _ m
  refine ⟨rfl,?_⟩
  rintro rfl
  have := mem_le (o:=none) (e:=omegaNote) m
  rw [noteC_val f.1 f.2] at this
  change (ω:O)^omegaNote.repr ≤ _ at this
  rw [omegaNote_repr] at this
  exact absurd h (not_lt.mpr this)

/-- **The short tape has exactly `cD D` rows.** -/
theorem tapeS_len {D : Desc} (h : Att D) : (tapeS D).length = cD D := by
  unfold tapeS
  cases D with
  | low f =>
    rw [tS,cD]
    split
    · rw [tP_len,noteC_cost _ f.2]; rfl
    next q =>
      rw [Tr.rows,tapeW]
      change (blkWS epsStep _ (noteC f.1)).length = _
      rw [blkWS_low _ _ (small_digits (low_digits h q)),noteC_cost _ f.2]; rfl
  | idx c =>
    rcases c with _|⟨⟨_|w,e⟩,t⟩
    · rfl
    · change (tP tA _).rows.length = _
      rw [tP_len]; rfl
    · rw [tS,cD]
      split
      · rw [tP_len,tE_len]
      · rw [tP_len]; rfl

/-! ## Its description -/

/-- The description after an open row with sum `c`. -/
def opV : SKey → Desc → Cnf → Desc
  | none, D, c => D.add c
  | some q, D, c => pureD (headS q.1 q.2.1 q.2.2 (cnfAdd (idxDS q.1 q.2.1 q.2.2 D) c))

theorem tA_desc : tA.desc = some (.low 0) := adv_desc

/-- The value of an open row. -/
theorem open_desc {D : Desc} {U : Tr} {s : Sp} {e : Wd} {k : SKey} (hU : U.desc = some D) (hk : s.key = some k)
    (hi : e.inc D k = some c) (hf : e.fin k = true) (ne : c ≠ []) (p : Pos c)
    (fine : ∀ q, k = some q → (fineB q.1 q.2.1 && fineB q.1 q.2.2 && fineSumB q.1 c) = true) :
    (Tr.row .opn U s e).desc = some (opV k D c) := by
  have al : (c.all fun d => d.1.isSome || decide (0 < d.2)) = true := by
    rw [List.all_eq_true]
    rintro ⟨o,f⟩ m
    cases o with
    | none =>
      have : (0:NONote) < f := by
        change (0:NONote).repr < f.repr
        rw [zero_repr]; exact p f m
      simp [this]
    | some w => rfl
  have oa : opAmt .opn c = some c := if_pos al
  rw [Tr.desc,hU,Option.bind_some,hk,Option.bind_some,hi,Option.bind_some,
    if_neg (by rw [hf]; exact fun q => Bool.noConfusion q.2)]
  unfold finS
  rw [if_neg (by simpa using ne)]
  cases k with
  | none => dsimp only; rw [oa]; rfl
  | some q => dsimp only; rw [finish,oa,Option.bind_some,if_pos (fine q rfl)]; rfl

theorem head_self {i : ℕ} {u v : Expr} {s : Cnf} (h : GoodE (.move i u v s)) : headS i u v s = .move i u v s := by
  rcases headS_or i u v s with e|⟨w,rfl,e,_⟩
  · exact e
  · exfalso
    have gw := h.parts.2.2.1.head
    have v := cmp_eq_val epsilon_jump h.wf gw.wf e
    have q := (unique_pair epsilon_jump (w.wt+1)).1 _ _ (Nat.lt_succ_self _) gw.clean h.clean v.symm
    have := congrArg Expr.wt q
    rw [Expr.wt,cnfWt] at this
    omega

theorem key_ins {i : ℕ} {p q : Tr} {u v : Expr} (hp : p.desc = some (pureD u)) (hq : q.desc = some (pureD v)) :
    (Sp.ins i p q).key = some (some (i,u,v)) := by
  rw [Sp.key,hp,hq,Option.bind_some,Option.bind_some,asExpr_pure,asExpr_pure]; rfl

theorem tW_fin {s : Sp} {k : SKey} (hk : s.key = some k) (g : KGoodS k) : ∀ (c : Cnf) (a : Wd),
    a.fin k = true → (tW s a c).fin k = true
  | [], _, h => by rw [tW]; exact h
  | (none,e)::t, a, _ => by rw [tW]; exact tW_fin hk g t _ (by rw [Wd.fin]; exact fin_let hk g _ e)
  | (some w,e)::t, a, _ => by rw [tW]; exact tW_fin hk g t _ (by rw [Wd.fin]; exact fin_let hk g _ e)

theorem tF_fin {s : Sp} {k : SKey} (hk : s.key = some k) (g : KGoodS k) : ∀ (c : Cnf), c ≠ [] →
    (tF s c).fin k = true
  | [], h => absurd rfl h
  | (none,e)::t, _ => by rw [tF]; exact tW_fin hk g t _ (fin_let hk g _ e)
  | (some w,e)::t, _ => by rw [tF]; exact tW_fin hk g t _ (fin_let hk g _ e)

theorem tH_false (x : Sp) : ∀ s : Cnf, s ≠ [] → tH x false s = .row .opn tA x (tF x s)
  | [], h => absurd rfl h
  | (none,e)::t, _ => by rw [tH,tF]
  | (some w,e)::t, _ => by rw [tH,tF,if_neg Bool.false_ne_true]

theorem fine_row {i : ℕ} {u v : Expr} {s c : Cnf} (h : GoodE (.move i u v s)) (m : ∀ d ∈ c, d ∈ s) :
    ∀ q, (some (i,u,v) : SKey) = some q → (fineB q.1 q.2.1 && fineB q.1 q.2.2 && fineSumB q.1 c) = true := by
  obtain ⟨_,_,_,fu,fv,fs⟩ := h.parts
  intro q hq
  obtain rfl := Option.some.inj hq
  have fS : fineSumB i c = true := by
    rw [fineSumB,List.all_eq_true]
    rintro ⟨o,e⟩ n
    cases o with
    | none => rfl
    | some w => exact fineB_of (digs_of_fine _ fs _ e (m _ n) w rfl)
  dsimp only
  rw [fineB_of fu,fineB_of fv,fS]; rfl

theorem tM_desc {i : ℕ} {u v : Expr} (h : GoodE (.move i u v [])) (p : Printable 0 (.move i u v [])) :
    (tM (.move i u v [])).desc = some (pureD (.move i u v [])) := by
  have l : (Tr.leaf (blkW (.move i u v [])) 0).desc = some (pureD (.move i u v [])) := by
    refine desc_eq ?_ (by rw [Tr.rows]; exact blkW_reads h)
    rw [Tr.desc]
    exact leafG_blkW p 0
  unfold tM
  split
  next r hr =>
    split
    · obtain ⟨_,_,_,_,rfl,a,b,_⟩ := sO_move hr
      rw [Tr.desc,if_pos a,b]
    · exact l
  next => exact l

mutual
/-- **The short tree of an expression has the expression as its description.** -/
theorem tE_desc : ∀ w : Expr, GoodE w → Held w → (tE w).desc = some (pureD w)
  | .seed, _, _ => by rw [tE,Tr.desc,if_pos (by decide)]; rfl
  | .move i u v s, h, f => by
    obtain ⟨gu,gv,gs,fu,fv,fs⟩ := h.parts
    rw [tE]
    split
    next q =>
      obtain rfl : s = [] := by simpa using q
      exact tM_desc h (f.2 rfl)
    next q =>
    have ne : s ≠ [] := by simpa using q
    have hk := key_ins (i:=i) (tE_desc u gu f.1.1) (tE_desc v gv f.1.2.1)
    have g : KGoodS (some (i,u,v)) := ⟨gu,gv⟩
    have ps : Pos s := none_pos_of_fine _ fs
    cases b : stB i u v s with
    | false =>
      rw [tH_false _ _ ne,open_desc tA_desc hk (tF_inc s _ hk g gs f.1.2.2 ne) (tF_fin hk g s ne) ne ps
        (fine_row h fun _ m => m)]
      change some (pureD (headS i u v (cnfAdd [] s))) = _
      rw [nil_add,head_self h]
    | true =>
      obtain ⟨w,d,t,rfl,e⟩ := stB_form b
      have e := eqS_sound _ _ e
      have gt := gs.rest
      have sum : cnfAdd [(some w,0)] (d::t) = (some w,0)::d::t := by
        have g1 := gs.head.digit 0
        refine sum_unique (g1.add gt) gs ?_
        rw [g1.val_add gt,digit_val]
        change _ = (ω:O)^(w.val εF+(0:NONote).repr)+cnfVal εF (d::t)
        rw [zero_repr,add_zero,w.val_eps epsilon_jump]
      rw [tH,if_pos rfl,open_desc (tE_desc w gs.head f.1.2.2.1) hk (tF_inc (d::t) _ hk g gt f.1.2.2.2
        (List.cons_ne_nil _ _)) (tF_fin hk g _ (List.cons_ne_nil _ _)) (List.cons_ne_nil _ _)
        (fun x m => ps x (List.mem_cons_of_mem _ m)) (fine_row h fun _ m => List.mem_cons_of_mem _ m)]
      change some (pureD (headS i u v (cnfAdd (idxDS i u v (pureD w)) (d::t)))) = _
      rw [e,sum,head_self h]
theorem tF_inc : ∀ (c : Cnf) (s : Sp) {D : Desc} {k : SKey}, s.key = some k → KGoodS k → Good c →
    HeldS c → c ≠ [] → (tF s c).inc D k = some c
  | [], _, _, _, _, _, _, _, h => absurd rfl h
  | (none,e)::t, s, D, k, hk, g, gc, fc, _ => by
    obtain ⟨c',hi,gc',v⟩ := tW_inc t s _ (D:=D) hk g gc.rest fc (Good.one e) (inc_none hk g e)
    rw [tF,hi,sum_unique gc' gc (by rw [v,cnfVal,cnfVal,cnfVal,add_zero])]
  | (some w,e)::t, s, D, k, hk, g, gc, fc, _ => by
    obtain ⟨c',hi,gc',v⟩ := tW_inc t s _ (D:=D) hk g gc.rest fc.2 (gc.head.digit e)
      (inc_some hk g (tE_desc w gc.head fc.1) e)
    rw [tF,hi,sum_unique gc' gc (by rw [v,cnfVal,cnfVal,cnfVal,add_zero])]
theorem tW_inc : ∀ (c : Cnf) (s : Sp) (a : Wd) {D : Desc} {k : SKey} {c0 : Cnf}, s.key = some k →
    KGoodS k → Good c → HeldS c → Good c0 → a.inc D k = some c0 →
    ∃ c', (tW s a c).inc D k = some c' ∧ Good c' ∧ cnfVal εF c' = cnfVal εF c0 + cnfVal εF c
  | [], _, _, _, _, c0, _, _, _, _, g0, h => ⟨c0,by rw [tW]; exact h,g0,by rw [cnfVal,add_zero]⟩
  | (none,e)::t, s, a, D, k, c0, hk, g, gc, fc, g0, h => by
    have g1 := Good.one e
    obtain ⟨c',hi,gc',vc⟩ := tW_inc t s (.cat a (letW s none e)) (D:=D) hk g gc.rest fc (g0.add g1)
      (by rw [Wd.inc,h,Option.bind_some,inc_none hk g]; rfl)
    refine ⟨c',by rw [tW]; exact hi,gc',?_⟩
    rw [vc,g0.val_add g1,cnfVal,cnfVal,cnfVal,add_zero,add_assoc]
  | (some w,e)::t, s, a, D, k, c0, hk, g, gc, fc, g0, h => by
    have g1 := gc.head.digit e
    obtain ⟨c',hi,gc',vc⟩ := tW_inc t s (.cat a (letW s (some (tE w)) e)) (D:=D) hk g gc.rest fc.2
      (g0.add g1) (by rw [Wd.inc,h,Option.bind_some,inc_some hk g (tE_desc w gc.head fc.1)]; rfl)
    refine ⟨c',by rw [tW]; exact hi,gc',?_⟩
    rw [vc,g0.val_add g1,cnfVal,cnfVal,cnfVal,add_zero,add_assoc]
end

theorem desc_rank {D E : Desc} (ok : D.Ok) (ok' : E.Ok) (h : D.rank = E.rank) : D = E := by
  have r := tapeW_reads ok
  exact r.unique ⟨by rw [← h]; exact r.block,ok',r.len⟩

/-- Rows of the ε-step one by one. -/
theorem tP_desc : ∀ (c : Cnf) {U : Tr} {E : Desc} {α : O}, U.desc = some E → E.rank = ε_ α →
    Good c → HeldS c → Pos c → ∃ F, (tP U c).desc = some F ∧ F.rank = ε_ (α+cnfVal εF c)
  | [], U, E, α, h, r, _, _, _ => ⟨E,by rw [tP]; exact h,by rw [r,cnfVal,add_zero]⟩
  | (o,e)::t, U, E, α, h, r, g, f, p => by
    have hk : Sp.eps.key = some none := by rw [Sp.key]
    have key : ∀ {V : Tr} {d : Cnf}, V.desc = some (E.add d) → Good d → Pos d → HeldS t →
        cnfVal εF ((o,e)::t) = cnfVal εF d+cnfVal εF t →
        ∃ F, (tP V t).desc = some F ∧ F.rank = ε_ (α+cnfVal εF ((o,e)::t)) := by
      intro V d hV gd pd ft v
      obtain ⟨_,β,b1,b2⟩ := Desc.add_spec (U.reads h).ok gd pd
      obtain rfl : β = α := epsilon_jump.normal.strictMono.injective (b1.symm.trans r)
      obtain ⟨F,hF,rF⟩ := tP_desc t hV b2 g.rest ft fun x m => p x (List.mem_cons_of_mem _ m)
      exact ⟨F,hF,by rw [rF,v,add_assoc]⟩
    cases o with
    | none =>
      have gd := Good.one e
      have pd : Pos [((none : Option Expr),e)] := fun x m => p x (by
        rw [List.mem_singleton.mp m]; exact List.mem_cons_self)
      rw [tP]
      refine key (d:=[(none,e)]) ?_ gd pd f (by rw [cnfVal,cnfVal,cnfVal,add_zero])
      split
      next q => subst q; rw [Tr.desc,h]; rfl
      next => exact open_desc h hk (inc_none hk trivial e) (fin_let hk trivial _ e) (List.cons_ne_nil _ _) pd
                (fun _ q => by cases q)
    | some w =>
      have gd := g.head.digit e
      rw [tP]
      refine key (d:=[(some w,e)]) ?_ gd (pos_digit w e) f.2 (by rw [cnfVal,cnfVal,cnfVal,add_zero])
      exact open_desc h hk (inc_some hk trivial (tE_desc w g.head f.1) e) (fin_let hk trivial _ e)
        (List.cons_ne_nil _ _) (pos_digit w e) (fun _ q => by cases q)

/-- **The short tree of an attained description has this description.** -/
theorem tS_desc {D : Desc} (ok : D.Ok) (h : Att D) : (tS D).desc = some D := by
  have fin : ∀ {V : Tr}, (∃ F, V.desc = some F ∧ F.rank = D.rank) → V.desc = some D := by
    rintro V ⟨F,hF,r⟩
    rw [hF,desc_rank (V.reads hF).ok ok r]
  have r0 : (Desc.low 0).rank = ε_ (0:O) := by
    change ε_ (0:NONote).repr = _; rw [zero_repr]
  cases D with
  | low f =>
    rw [tS]
    split
    next q =>
      refine fin ?_
      obtain ⟨F,hF,r⟩ := tP_desc (noteC f.1) tA_desc r0 (sum_good (D:=.low f) trivial) (noteC_good f) (by
        intro e m
        have := List.all_eq_true.mp q _ m
        simp only [Option.isSome_none,Bool.false_or,decide_eq_true_eq] at this
        have : (0:NONote).repr < e.repr := this
        rwa [zero_repr] at this)
      exact ⟨F,hF,by rw [r,zero_add,noteC_val f.1 f.2]; rfl⟩
    next q =>
      refine desc_eq ?_ (tapeW_reads ok)
      rw [Tr.desc]
      exact low_leaf (low_digits h q) 0
  | idx c =>
    obtain ⟨gc,pc,w,e,t,rfl⟩ := ok
    have h : HeldS ((some w,e)::t) := h
    rw [tS]
    split
    next q =>
      subst q
      refine fin ?_
      obtain ⟨F,hF,r⟩ := tP_desc t (tE_desc w gc.head h.1) (α:=cnfVal εF [(some w,0)]) rfl gc.rest h.2
        fun x m => pc x (List.mem_cons_of_mem _ m)
      refine ⟨F,hF,?_⟩
      rw [r]
      change _ = ε_ (cnfVal εF ((some w,0)::t))
      rw [cnfVal,cnfVal,cnfVal,add_zero]
    next q =>
      refine fin ?_
      obtain ⟨F,hF,r⟩ := tP_desc ((some w,e)::t) tA_desc r0 gc h pc
      exact ⟨F,hF,by rw [r,zero_add]; rfl⟩

/-! ## Its leaves are long -/

theorem leaf_long {U : Pat} {n : ℕ} {D : Desc} (h : (Tr.leaf U n).desc = some D) (l : cD D ≤ U.length) :
    (Tr.leaf U n).Long := by
  rw [Tr.Long]
  intro E hE
  rw [Tr.desc] at h
  rw [h] at hE
  obtain rfl := Option.some.inj hE
  exact l

theorem tA_long : tA.Long := leaf_long tA_desc (by decide)

theorem cut_long (e : NONote) (n : ℕ) : ∀ f, smallG n (cutW e.1) = some f → nN f.1 ≤ (cutW e.1).length := by
  intro f h
  rw [smallG_cutW] at h
  obtain rfl := Option.some.inj h
  rw [nN_cut]

theorem letW_long {s : Sp} (hs : s.Long) (o : Option Tr) (h : ∀ X, o = some X → X.Long) (e : NONote) :
    (letW s o e).Long := by
  cases o with
  | none => rw [letW,Wd.Long]; exact ⟨hs,cut_long e 0⟩
  | some X =>
    unfold letW
    dsimp only
    split
    · rw [Wd.Long]; exact ⟨hs,h X rfl⟩
    · rw [Wd.Long,Wd.Long]; exact ⟨hs,⟨hs,h X rfl⟩,cut_long e 0⟩

theorem tM_long {i : ℕ} {u v : Expr} (d : (tM (.move i u v [])).desc = some (pureD (.move i u v []))) :
    (tM (.move i u v [])).Long := by
  unfold tM at d ⊢
  split
  next r hr =>
    rw [hr] at d
    dsimp only at d
    split
    · obtain ⟨_,_,_,_,rfl,a,b,_⟩ := sO_move hr
      rw [Tr.Long,b]
      exact fun _ => cE_src _ hr
    next q =>
      rw [if_neg q] at d
      exact leaf_long d (by rw [cD_pure]; exact cE_blk _)
  next hr =>
    rw [hr] at d
    exact leaf_long d (by rw [cD_pure]; exact cE_blk _)

mutual
theorem tE_long : ∀ w : Expr, GoodE w → Held w → (tE w).Long
  | .seed, _, _ => by
    rw [tE,Tr.Long]; intro _; decide
  | .move i u v s, h, f => by
    obtain ⟨gu,gv,gs,_⟩ := h.parts
    have d := tE_desc _ h f
    rw [tE] at d ⊢
    split
    next q =>
      rw [if_pos q] at d
      obtain rfl : s = [] := by simpa using q
      exact tM_long d
    next q =>
      exact tH_long s _ _ (by rw [Sp.Long]; exact ⟨tE_long u gu f.1.1,tE_long v gv f.1.2.1⟩) gs f.1.2.2
theorem tH_long : ∀ (c : Cnf) (x : Sp) (b : Bool), x.Long → Good c → HeldS c → (tH x b c).Long
  | [], x, b, _, _, _ => by rw [tH]; exact tA_long
  | (none,e)::t, x, b, hx, g, f => by
    rw [tH,Tr.Long]
    exact ⟨tA_long,hx,tW_long t x _ hx (letW_long hx none (fun _ h => by cases h) e) g.rest f⟩
  | (some w,e)::t, x, b, hx, g, f => by
    have hw := tE_long w g.head f.1
    rw [tH]
    split
    · rw [Tr.Long]; exact ⟨hw,hx,tF_long t x hx g.rest f.2⟩
    · rw [Tr.Long]
      exact ⟨tA_long,hx,tW_long t x _ hx (letW_long hx _ (fun _ h => by obtain rfl := Option.some.inj h; exact hw) e)
        g.rest f.2⟩
theorem tF_long : ∀ (c : Cnf) (x : Sp), x.Long → Good c → HeldS c → (tF x c).Long
  | [], x, hx, _, _ => by rw [tF,Wd.Long]; exact hx
  | (none,e)::t, x, hx, g, f => by
    rw [tF]; exact tW_long t x _ hx (letW_long hx none (fun _ h => by cases h) e) g.rest f
  | (some w,e)::t, x, hx, g, f => by
    rw [tF]
    exact tW_long t x _ hx (letW_long hx _ (fun _ h => by
      obtain rfl := Option.some.inj h; exact tE_long w g.head f.1) e) g.rest f.2
theorem tW_long : ∀ (c : Cnf) (x : Sp) (a : Wd), x.Long → a.Long → Good c → HeldS c → (tW x a c).Long
  | [], x, a, _, ha, _, _ => by rw [tW]; exact ha
  | (none,e)::t, x, a, hx, ha, g, f => by
    rw [tW]
    exact tW_long t x _ hx (by
      rw [Wd.Long]; exact ⟨ha,letW_long hx none (fun _ h => by cases h) e⟩) g.rest f
  | (some w,e)::t, x, a, hx, ha, g, f => by
    rw [tW]
    exact tW_long t x _ hx (by
      rw [Wd.Long]
      exact ⟨ha,letW_long hx _ (fun _ h => by
        obtain rfl := Option.some.inj h; exact tE_long w g.head f.1) e⟩) g.rest f.2
end

theorem tP_long : ∀ (c : Cnf) (U : Tr), U.Long → Good c → HeldS c → (tP U c).Long
  | [], U, h, _, _ => by rw [tP]; exact h
  | (none,e)::t, U, h, g, f => by
    rw [tP]
    refine tP_long t _ ?_ g.rest f
    split
    · rw [Tr.Long]; exact h
    · rw [Tr.Long]
      exact ⟨h,by rw [Sp.Long]; trivial,letW_long (by rw [Sp.Long]; trivial) none (fun _ h => by cases h) e⟩
  | (some w,e)::t, U, h, g, f => by
    rw [tP]
    refine tP_long t _ ?_ g.rest f.2
    rw [Tr.Long]
    exact ⟨h,by rw [Sp.Long]; trivial,letW_long (by rw [Sp.Long]; trivial) _ (fun _ h => by
      obtain rfl := Option.some.inj h; exact tE_long w g.head f.1) e⟩

theorem tS_long {D : Desc} (ok : D.Ok) (h : Att D) : (tS D).Long := by
  cases D with
  | low f =>
    have d := tS_desc ok h
    have l := tapeS_len h
    unfold tapeS at l
    rw [tS] at d l ⊢
    split
    next q => exact tP_long _ _ tA_long (sum_good (D:=.low f) trivial) (noteC_good f)
    next q =>
      rw [if_neg q] at d l
      exact leaf_long d l.ge
  | idx c =>
    obtain ⟨gc,pc,w,e,t,rfl⟩ := ok
    have h : HeldS ((some w,e)::t) := h
    rw [tS]
    split
    · exact tP_long _ _ (tE_long w gc.head h.1) gc.rest h.2
    · exact tP_long _ _ tA_long gc h

/-! ## Least length -/

/-- **`tapeS` is a shortest tape.** For every attained description: the tape `tapeS D` is in the class,
says `D`, comes from a tree with long leaves and has `cD D` rows; and no tree with long leaves and this
description has fewer. -/
theorem tapeS_least {D : Desc} (ok : D.Ok) (h : Att D) :
    TreeBase (tapeS D) ∧ Reads (tapeS D) D ∧ (tS D).Long ∧ (tapeS D).length = cD D ∧
    ∀ t : Tr, t.Long → t.desc = some D → (tapeS D).length ≤ t.rows.length := by
  have d := tS_desc ok h
  have l := tapeS_len h
  exact ⟨⟨tS D,rfl,by rw [d]; rfl⟩,(tS D).reads d,tS_long ok h,l,fun t lt ht => by
    rw [l]; exact Tr.lower t lt ht⟩

/-- **The same by rank**: any tree of the class with long leaves is at least as long as the short tape
of its rank, and this tape is in the class with the same rank. -/
theorem short_rank {t : Tr} {D : Desc} (h : t.desc = some D) :
    TreeIn (stem ++ tapeS D) ∧ (∀ x, HasRankRaw (stem ++ t.rows) x ↔ HasRankRaw (stem ++ tapeS D) x) ∧
    (t.Long → (tapeS D).length ≤ t.rows.length) ∧
    ∀ s : Tr, s.desc.isSome = true → (∀ x, HasRankRaw (stem ++ s.rows) x → HasRankRaw (stem ++ t.rows) x) →
      s.Long → (tapeS D).length ≤ s.rows.length := by
  have r := t.reads h
  obtain ⟨b,rb,_,_,m⟩ := tapeS_least r.ok (t.att h)
  have same : ∀ x, HasRankRaw (stem ++ t.rows) x ↔ HasRankRaw (stem ++ tapeS D) x := fun x =>
    ⟨fun k => hasRankRaw_unique r.block.rank k ▸ rb.block.rank,
      fun k => hasRankRaw_unique rb.block.rank k ▸ r.block.rank⟩
  refine ⟨⟨_,rfl,b⟩,same,fun l => m t l h,fun s hs q l => ?_⟩
  obtain ⟨E,hE⟩ := Option.isSome_iff_exists.mp hs
  have rs := s.reads hE
  obtain rfl := desc_rank rs.ok r.ok (hasRankRaw_unique (q _ rs.block.rank) r.block.rank)
  exact m s l hE

/-- The short tape is never longer than the plain canonical tape. -/
theorem short_plain {D : Desc} (ok : D.Ok) (h : Att D) : (tapeS D).length ≤ (tapeW D).length := by
  rw [tapeS_len h]
  have b := cS_blk D.sum (T:=epsStep) (U:=Product.advance atomRows) (m:=2) fun _ => le_rfl
  have c := cP_le D.sum
  refine le_trans ?_ b
  cases D with
  | low f =>
    rw [cD,← noteC_cost _ f.2]
    change 3+cP (noteC f.1) ≤ 3+cS 2 (noteC f.1)
    exact Nat.add_le_add_left c 3
  | idx x => exact (idx_alt x).trans (Nat.add_le_add_left c 3)

/-! ## Examples: both savings occur -/

/-- `stub`: rank `ε_(ω^ω)` with 6 rows against 7. -/
theorem stub_short : (tapeS (.low (powN omegaNote))).length = 6 ∧ (tapeW (.low (powN omegaNote))).length = 7 := by
  decide +kernel

theorem small_cost : cD (pureD smallE) = 20 ∧ (blkW smallE).length = 38 ∧ (tapeW (pureD smallE)).length = 43 := by
  decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
