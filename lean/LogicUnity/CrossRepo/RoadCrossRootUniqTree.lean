import LogicUnity.CrossRepo.RoadCrossRootUniqMixed

/-!
# CROSS-ROOT: a canonical tree for a description

`treeW D` is a tree of the recursive class, computed by recursion on the description `D`; its rows are
`tapeW D`, the tape of `WriteTape` with the plain blocks `cutW`. `treeW_desc`: the tree has the description `D`
if `D` is attained (`Att`): no sum inside is empty unless the expression has no digit below the seed, and
an index below `ε₀` is below `ω^ω` or a limit.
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
variable {T : ℕ → Pat} {G : O → O} {U V X P : Pat} {a x y : O} {c : Cnf} {w : Expr} {D E : Desc} {i j d n : ℕ}
open Compose.Tm (Ex Sound pathLeaf pathLeaf_sound eps_form eps_fix)

/-! ## Attained descriptions -/

mutual
/-- A move with an empty sum has no digit below the seed, at any depth. -/
def Held : Expr → Prop
  | .seed => True
  | .move i u v s => (Held u ∧ Held v ∧ HeldS s) ∧ (s = [] → Printable 0 (.move i u v []))
def HeldS : Cnf → Prop
  | [] => True
  | (none,_)::t => HeldS t
  | (some w,_)::t => Held w ∧ HeldS t
end

mutual
theorem held_of_printable : ∀ (w : Expr) {i : ℕ}, Printable i w → Held w
  | .seed, _, _ => trivial
  | .move _ u v s, _, h => ⟨⟨held_of_printable u h.2.1,held_of_printable v h.2.2.1,
      heldS_of_printable s h.2.2.2⟩,fun e => by subst e; exact h.lower (Nat.zero_le _)⟩
theorem heldS_of_printable : ∀ (c : Cnf) {i : ℕ}, PrintableSum i c → HeldS c
  | [], _, _ => trivial
  | (none,_)::_, _, h => h.elim
  | (some w,_)::t, _, h => ⟨held_of_printable w h.1,heldS_of_printable t h.2⟩
end

/-- **The attained descriptions.** -/
def Att : Desc → Prop
  | .low f => f.repr < (ω:O)^(ω:O) ∨ Order.IsSuccLimit f.repr
  | .idx c => HeldS c

/-! ## The canonical tree -/

/-- The letter of a digit. -/
def letW (s : Sp) (X : Option Tr) (e : NONote) : Wd :=
  match X with
  | none => .sm s (cutW e.1) 0
  | some X => if e = 0 then .put s X else .ovr s (.put s X) (cutW e.1) 0

mutual
/-- The canonical tree of an expression. -/
def treeE : Expr → Tr
  | .seed => .src .seed
  | .move i u v s =>
    if s.isEmpty = true then .leaf (blkW (.move i u v s)) 0 else
      .row .opn (treeE u) (.ins i (treeE u) (treeE v))
        (wordW (.ins i (treeE u) (treeE v)) (.one (.ins i (treeE u) (treeE v))) s)
/-- The letters of a sum after a word. -/
def wordW (s : Sp) (a : Wd) : Cnf → Wd
  | [] => a
  | (none,e)::t => wordW s (.cat a (letW s none e)) t
  | (some w,e)::t => wordW s (.cat a (letW s (some (treeE w)) e)) t
end

/-- The digits of a notation, with repetitions. -/
def noteC : ONote → Cnf
  | .zero => []
  | .oadd e n a => List.replicate n (none,if h : e.NF then ⟨e,h⟩ else 0) ++ noteC a

/-- The sum of a description. -/
def Desc.sum : Desc → Cnf
  | .low f => noteC f.1
  | .idx c => c

/-- The canonical tape of a description. -/
def tapeW (D : Desc) : Pat := blkWS epsStep (Product.advance atomRows) D.sum

/-- **The canonical tree of a description.** -/
def treeW (D : Desc) : Tr :=
  if (D.sum.all fun d => d.1.isSome || decide (0 < d.2)) = true then
    match D.sum with
    | [] => .leaf (tapeW D) 0
    | (o,e)::t => .row .opn (.leaf (Product.advance atomRows) 0) .eps
        (wordW .eps (letW .eps (o.map treeE) e) t)
  else .leaf (tapeW D) 0

/-! ## Its rows -/

theorem step_pos (s : Sp) (hj : 4 < j) : 0 < (s.step j).length := by
  cases s with
  | eps => rw [Sp.step]; exact epsilon_jump.toSegment.pos hj
  | ins i p q =>
    rw [Sp.step]
    change 0 < (lifted epsStep i j ++ _).length
    rw [List.length_append]
    exact Nat.add_pos_left ((support epsilon_jump i).toSegment.pos hj) _

theorem letW_none (s : Sp) (e : NONote) (j : ℕ) :
    (letW s none e).den j = Product.placed s.step (cutW e.1) j := by rw [letW,Wd.den]

theorem letW_some (s : Sp) (Y : Tr) (e : NONote) (hj : 4 < j) :
    (letW s (some Y) e).den j = Product.placed s.step (product Y.rows (cutW e.1)) j := by
  unfold letW
  dsimp only
  split_ifs with h
  · subst h
    rw [Wd.den,show cutW (0:NONote).1 = [] from rfl]
    simp [product,Above.liftAt]
  · rw [Wd.den,placed_product _ _ (by omega) (step_pos s hj)]
    rfl

mutual
theorem treeE_rows : ∀ w : Expr, (treeE w).rows = blkW w
  | .seed => by rw [treeE,Tr.rows,blkW]; rfl
  | .move i u v s => by
    rw [treeE]
    split_ifs with h
    · rw [Tr.rows]
    · have e : (Sp.ins i (treeE u) (treeE v)).step = stp i (blkW u) (blkW v) := by
        rw [Sp.step,treeE_rows u,treeE_rows v]
      have r := wordW_rows s (Sp.ins i (treeE u) (treeE v)) (.one (.ins i (treeE u) (treeE v)))
        (U:=blkW u) (blkW_block u).2
      rw [Wd.den,e] at r
      rw [Tr.rows,opRows,treeE_rows u,blkW]
      exact r.symm
theorem wordW_rows : ∀ (c : Cnf) (s : Sp) (a : Wd) {U : Pat}, 0 < U.length →
    blkWS s.step (U ++ a.den (slot U)) c = U ++ (wordW s a c).den (slot U)
  | [], _, _, _, _ => by rw [blkWS,wordW]
  | (none,e)::t, s, a, U, l => by
    rw [blkWS,wordW,← wordW_rows t s _ l,Wd.den,Calc.two,letW_none,slot_add,List.append_assoc]
  | (some w,e)::t, s, a, U, l => by
    have g := slot_gt l
    rw [blkWS,wordW,← wordW_rows t s _ l,Wd.den,Calc.two,letW_some _ _ _ (by omega),treeE_rows w,
      slot_add,List.append_assoc]
end

theorem adv_pos : 0 < (Product.advance atomRows).length := by decide

theorem treeW_rows (D : Desc) : (treeW D).rows = tapeW D := by
  unfold treeW
  split_ifs with h
  swap
  · rw [Tr.rows]
  split
  · rw [Tr.rows]
  next o e t q =>
  rw [Tr.rows,Tr.rows,opRows,← wordW_rows t .eps _ adv_pos,tapeW,q,Sp.step]
  have g := slot_gt adv_pos
  cases o with
  | none => rw [blkWS]; congr 2
  | some w => rw [blkWS]; congr 2; rw [Option.map_some,letW_some _ _ _ g,Sp.step,treeE_rows]

/-! ## The rank of the canonical tape -/

theorem blkW_reads (h : GoodE w) : Reads (blkW w) (pureD w) :=
  ⟨by rw [pureD_rank]; exact (blkW_block w).1,pureD_ok h,(blkW_block w).2⟩

theorem noteC_val : ∀ f : ONote, f.NF → cnfVal εF (noteC f) = f.repr
  | .zero, _ => rfl
  | .oadd e n a, h => by
    have k : ∀ (m : ℕ) (g : NONote) (t : Cnf), cnfVal εF (List.replicate m (none,g) ++ t) =
        (ω:O)^g.repr*(m:O) + cnfVal εF t := by
      intro m g t
      induction m with
      | zero => simp
      | succ m ih =>
        have e1 : ((m+1:ℕ):O) = 1+(m:O) := by exact_mod_cast Nat.add_comm m 1
        rw [List.replicate_succ,List.cons_append,cnfVal,ih,e1,mul_add,mul_one,add_assoc]
    rw [noteC,k,noteC_val a h.snd,dif_pos h.fst]
    rfl

theorem tapeW_reads (ok : D.Ok) : Reads (tapeW D) D := by
  have b0 : Block (Product.advance atomRows) (ε_ (0:O)) := firstEpsilon_block
  obtain ⟨b,l⟩ := blkWS_block D.sum epsilon_jump b0 adv_pos
  rw [zero_add] at b
  refine ⟨?_,ok,l⟩
  cases D with
  | low f =>
    rw [Desc.sum,noteC_val f.1 f.2] at b
    exact b
  | idx c => exact b

/-! ## The sum of the word -/

theorem GoodE.parts {i : ℕ} {u v : Expr} {s : Cnf} (h : GoodE (.move i u v s)) :
    GoodE u ∧ GoodE v ∧ Good s ∧ Fine i u ∧ Fine i v ∧ FineSum i s := by
  obtain ⟨⟨wu,wv,ws⟩,⟨_,cu,cv,cs,ss⟩,⟨_,fu,fv,fs⟩⟩ := h
  exact ⟨⟨wu,cu,fu.lower (Nat.zero_le _)⟩,⟨wv,cv,fv.lower (Nat.zero_le _)⟩,
    ⟨ss,cs,fun o e m w q => (digs_of_fine _ fs o e m w q).lower (Nat.zero_le _)⟩,fu,fv,fs⟩

theorem Good.head {w : Expr} {e : NONote} {t : Cnf} (h : Good ((some w,e)::t)) : GoodE w :=
  ⟨h.sorted.1.1,h.clean.1,h.fine _ _ List.mem_cons_self w rfl⟩

theorem Good.rest {d : Option Expr × NONote} {t : Cnf} (h : Good (d::t)) : Good t := by
  obtain ⟨o,e⟩ := d
  refine ⟨cnfSorted_tail h.sorted,?_,fun o e m => h.fine o e (List.mem_cons_of_mem _ m)⟩
  cases o with
  | none => exact h.clean
  | some w => exact h.clean.2

theorem fineB_of {k : ℕ} (h : Fine k w) : fineB k w = true := by
  cases w with
  | seed => rfl
  | move => exact decide_eq_true h.1

theorem zero_add_note (e : NONote) : 0 + e = e := note_inj (by rw [NONote.repr_add,zero_repr,zero_add])

theorem inc_none {s : Sp} {k : SKey} (hk : s.key = some k) (g : KGoodS k) (e : NONote) :
    (letW s none e).inc D k = some [(none,e)] := by
  rw [letW,Wd.inc,hk,Option.bind_some,smallG_cutW,Option.bind_some,absorbS_same g]

theorem inc_some {s : Sp} {k : SKey} (hk : s.key = some k) (g : KGoodS k) {Y : Tr}
    (hY : Y.desc = some (pureD w)) (e : NONote) :
    (letW s (some Y) e).inc D k = some [(some w,e)] := by
  unfold letW
  dsimp only
  have p : (Wd.put s Y).inc D k = some [(some w,0)] := by
    rw [Wd.inc,hk,Option.bind_some,hY,Option.bind_some,asExpr_pure,Option.bind_some,absorbS_same g]
  split_ifs with h
  · rw [p,h]
  · rw [Wd.inc,hk,Option.bind_some,p,Option.bind_some,smallG_cutW,Option.bind_some,
      if_neg (by rintro (q|q); · cases q
                 · exact h q),absorbS_same g]
    have h0 : (0:NONote) < e := by
      change (0:NONote).repr < e.repr
      rw [zero_repr]
      exact pos_iff_ne_zero.mpr fun q => h (note_inj (q.trans zero_repr.symm))
    change some (if (0:NONote) < e then [(some w,0+e)] else _) = _
    rw [if_pos h0,zero_add_note]

theorem fin_let {s : Sp} {k : SKey} (hk : s.key = some k) (g : KGoodS k) (Y : Option Tr) (e : NONote) :
    (letW s Y e).fin k = true := by
  have q : (s.key.map (sameS k)).getD false = true := by rw [hk]; exact sameS_refl g
  cases Y with
  | none => rw [letW,Wd.fin]; exact q
  | some Y => unfold letW; dsimp only; split_ifs <;> (rw [Wd.fin]; exact q)

theorem fin_word {s : Sp} {k : SKey} (hk : s.key = some k) (g : KGoodS k) : ∀ (c : Cnf) (a : Wd),
    a.fin k = true → (wordW s a c).fin k = true
  | [], _, h => by rw [wordW]; exact h
  | (none,e)::t, a, _ => by
    rw [wordW]; exact fin_word hk g t _ (by rw [Wd.fin]; exact fin_let hk g _ e)
  | (some w,e)::t, a, _ => by
    rw [wordW]; exact fin_word hk g t _ (by rw [Wd.fin]; exact fin_let hk g _ e)

theorem Good.none (e : NONote) : Good [(none,e)] := Good.one e

/-- An open row over a word whose sum has only positive digits below the seed. -/
theorem open_row {U : Tr} {s : Sp} {e : Wd} {k : SKey} (hU : U.desc = some D) (hk : s.key = some k)
    (hi : e.inc D k = some c) (hf : e.fin k = true) (ne : c ≠ []) (p : Pos c)
    (fine : ∀ q, k = some q → (fineB q.1 q.2.1 && fineB q.1 q.2.2 && fineSumB q.1 c) = true) :
    (Tr.row .opn U s e).desc.isSome = true := by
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

/-- Reading decides the description. -/
theorem desc_eq {s : Tr} (h : s.desc.isSome = true) (r : Reads s.rows D) : s.desc = some D := by
  obtain ⟨E,e⟩ := Option.isSome_iff_exists.mp h
  rw [e,(s.reads e).unique r]

mutual
/-- **The canonical tree of an expression has the expression as its description.** -/
theorem treeE_desc : ∀ w : Expr, GoodE w → Held w → (treeE w).desc = some (pureD w)
  | .seed, _, _ => by rw [treeE,Tr.desc,if_pos (by decide)]; rfl
  | .move i u v s, h, f => by
    refine desc_eq ?_ (by rw [treeE_rows]; exact blkW_reads h)
    obtain ⟨gu,gv,gs,fu,fv,fs⟩ := h.parts
    rw [treeE]
    split_ifs with q
    · obtain rfl : s = [] := by simpa using q
      rw [Tr.desc]
      exact leafG_blkW (f.2 rfl) 0
    · have ne : s ≠ [] := by simpa using q
      have du := treeE_desc u gu f.1.1
      have dv := treeE_desc v gv f.1.2.1
      have hk : (Sp.ins i (treeE u) (treeE v)).key = some (some (i,u,v)) := by
        rw [Sp.key,du,dv,Option.bind_some,Option.bind_some,asExpr_pure,asExpr_pure]; rfl
      have g : KGoodS (some (i,u,v)) := ⟨gu,gv⟩
      have ps : Pos s := none_pos_of_fine _ fs
      obtain ⟨c',hi,gc,vc,_⟩ := wordW_inc s (Sp.ins i (treeE u) (treeE v)) (.one (.ins i (treeE u) (treeE v)))
        (D:=pureD u) hk g gs f.1.2.2 (Good.one 0)
        (by rw [Wd.inc,hk,Option.bind_some,absorbS_same g])
      have e : c' = s := by
        have one : cnfVal εF [((none : Option Expr),(0:NONote))] = 1 := by
          rw [cnfVal,cnfVal,zero_repr,opow_zero,add_zero]
        rw [one,Ordinal.one_add_of_omega0_le (omega_le_sum ps ne)] at vc
        exact (unique_pair epsilon_jump (cnfWt c'+1)).2 _ _ (Nat.lt_succ_self _) gc.clean gs.clean
          gc.sorted gs.sorted vc
      subst e
      refine open_row du hk hi (fin_word hk g _ _ ?_) ne ps ?_
      · rw [Wd.fin,hk]; exact sameS_refl g
      · intro q hq
        obtain rfl := Option.some.inj hq
        have fS : fineSumB i c' = true := by
          rw [fineSumB,List.all_eq_true]
          rintro ⟨o,e⟩ m
          cases o with
          | none => rfl
          | some w => exact fineB_of (digs_of_fine _ fs _ e m w rfl)
        dsimp only
        rw [fineB_of fu,fineB_of fv,fS]; rfl
theorem wordW_inc : ∀ (c : Cnf) (s : Sp) (a : Wd) {D : Desc} {k : SKey} {c0 : Cnf}, s.key = some k →
    KGoodS k → Good c → HeldS c → Good c0 → a.inc D k = some c0 →
    ∃ c', (wordW s a c).inc D k = some c' ∧ Good c' ∧ cnfVal εF c' = cnfVal εF c0 + cnfVal εF c ∧
      (Pos c0 → Pos c → Pos c')
  | [], _, _, _, _, c0, _, _, _, _, g0, h => ⟨c0,by rw [wordW]; exact h,g0,by rw [cnfVal,add_zero],
      fun p _ => p⟩
  | (none,e)::t, s, a, D, k, c0, hk, g, gc, fc, g0, h => by
    have g1 := Good.one e
    obtain ⟨c',hi,gc',vc,pc⟩ := wordW_inc t s (.cat a (letW s none e)) (D:=D) hk g gc.rest fc (g0.add g1)
      (by rw [Wd.inc,h,Option.bind_some,inc_none hk g]; rfl)
    refine ⟨c',by rw [wordW]; exact hi,gc',?_,fun p q => pc (p.add fun f m => ?_)
      fun f m => q f (List.mem_cons_of_mem _ m)⟩
    · rw [vc,g0.val_add g1,cnfVal,cnfVal,cnfVal,add_zero,add_assoc]
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      exact q _ List.mem_cons_self
  | (some w,e)::t, s, a, D, k, c0, hk, g, gc, fc, g0, h => by
    have g1 := gc.head.digit e
    obtain ⟨c',hi,gc',vc,pc⟩ := wordW_inc t s (.cat a (letW s (some (treeE w)) e)) (D:=D) hk g gc.rest fc.2
      (g0.add g1) (by rw [Wd.inc,h,Option.bind_some,inc_some hk g (treeE_desc w gc.head fc.1)]; rfl)
    refine ⟨c',by rw [wordW]; exact hi,gc',?_,fun p q => pc (p.add (pos_digit w e))
      fun f m => q f (List.mem_cons_of_mem _ m)⟩
    rw [vc,g0.val_add g1,cnfVal,cnfVal,cnfVal,add_zero,add_assoc]
end

/-! ## The canonical tree of a description -/

/-- Letters of finite exponent are read in a leaf. -/
theorem word_ex {L : Pat → Option Compose.Tm} (s : Sound L) : ∀ (c : Cnf) {U : Pat} {a : O},
    (∀ d ∈ c, d.1 = none ∧ (ω:O)^d.2.repr < (ω:O)^(ω:O)) → Ex L U → Block U (ε_ a) →
    Ex L (blkWS epsStep U c)
  | [], _, _, _, h, _ => by rw [blkWS]; exact h
  | (some w,e)::t, _, _, q, _, _ => by cases (q _ List.mem_cons_self).1
  | (none,e)::t, U, a, q, h, b => by
    have l : 0 < U.length := by
      by_contra q
      obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos q)
      exact (one_lt_omega0.trans (omega0_lt_epsilon a)).ne (hasRankRaw_unique unit.rank b.rank)
    rw [blkWS]
    exact word_ex s t (fun d m => q d (List.mem_cons_of_mem _ m))
      (h.index s (cutW_ex e.1) b (cutW_block e.1 e.2) (q _ List.mem_cons_self).2)
      (epsilon_jump.advances.index (cutW_block e.1 e.2) b l)

theorem noteC_none : ∀ (f : ONote), ∀ d ∈ noteC f, d.1 = none
  | .zero, _, m => absurd m List.not_mem_nil
  | .oadd e n a, d, m => by
    rcases List.mem_append.mp m with m|m
    · rw [List.eq_of_mem_replicate m]
    · exact noteC_none a d m

theorem adv_ex {L : Pat → Option Compose.Tm} : Ex L (Product.advance atomRows) :=
  Compose.Tm.atom_ex.next (by decide)

theorem leaf_ex {f : NONote} (h : Ex (pathLeaf epsStep n) U) (b : Block U (ε_ f.repr)) :
    (leafG n U).isSome = true := by
  obtain ⟨A,hA,r⟩ := h.get (pathLeaf_sound epsilon_jump n) (Nat.lt_succ_self _)
  have v := r.unique (x:=ε_ f.repr) (by rw [eps_fix]; exact b)
  obtain ⟨g,rfl⟩ := Compose.Tm.eps_form r.1 (by rw [v,eps_fix])
  unfold leafG
  cases describe (epsStep 5) (stem ++ U) with
  | some w => rfl
  | none =>
    change ((Compose.Tm.expo (Compose.Tm.pathLeaf epsStep n) (U.length+1) U).bind _).isSome = true
    rw [hA]; rfl

theorem low_leaf {f : NONote} (h : f.repr < (ω:O)^(ω:O)) (n : ℕ) :
    (leafG n (tapeW (.low f))).isSome = true := by
  refine leaf_ex (f:=f) ?_ (tapeW_reads (D:=.low f) trivial).block
  refine word_ex (pathLeaf_sound epsilon_jump n) _ (a:=0) (fun d m => ⟨noteC_none _ d m,?_⟩) adv_ex firstEpsilon_block
  obtain ⟨o,e⟩ := d
  obtain rfl : o = none := noteC_none _ _ m
  refine lt_of_le_of_lt ?_ h
  have := mem_le (o:=none) (e:=e) m
  rw [Desc.sum,noteC_val f.1 f.2] at this
  exact this

theorem limit_digits : ∀ f : ONote, f.NF → Order.IsSuccLimit f.repr → ∀ d ∈ noteC f, 0 < d.2.repr
  | .zero, _, _, _, m => absurd m List.not_mem_nil
  | .oadd e n a, h, l, d, m => by
    have ra := noteC_val a h.snd
    have r : (ONote.oadd e n a).repr = (ω:O)^e.repr*(n:O)+a.repr := rfl
    have ez : 0 < e.repr ∧ (a.repr ≠ 0 → Order.IsSuccLimit a.repr) := by
      by_cases az : a.repr = 0
      · refine ⟨pos_iff_ne_zero.mpr fun ez => ?_,fun q => (q az).elim⟩
        rw [r,az,ez,opow_zero,one_mul,add_zero] at l
        exact absurd (omega0_le_of_isSuccLimit l) (not_le.mpr (natCast_lt_omega0 _))
      · refine ⟨pos_iff_ne_zero.mpr fun ez => ?_,fun _ => ?_⟩
        · have q := h.snd'.repr_lt
          rw [ez,opow_zero] at q
          exact az (Order.lt_one_iff.mp q)
        · rw [r,isSuccLimit_add_iff] at l
          exact l.resolve_right fun q => az q.1
    rcases List.mem_append.mp m with m|m
    · rw [List.eq_of_mem_replicate m]
      dsimp only
      rw [dif_pos h.fst]
      exact ez.1
    · refine limit_digits a h.snd (ez.2 fun q => ?_) d m
      have := mem_le (o:=d.1) (e:=d.2) m
      rw [ra,q] at this
      exact absurd this (not_le.mpr (opow_pos _ omega0_pos))

theorem adv_desc : (Tr.leaf (Product.advance atomRows) 0).desc = some (.low 0) := by
  have r : Reads (Product.advance atomRows) (.low 0) := by
    refine ⟨?_,trivial,adv_pos⟩
    change Block _ (ε_ (0:NONote).repr)
    rw [zero_repr]; exact firstEpsilon_block
  refine desc_eq ?_ r
  rw [Tr.desc]
  exact leaf_ex (f:=0) adv_ex r.block

theorem noteC_good (f : NONote) : HeldS (noteC f.1) := by
  have k : ∀ c : Cnf, (∀ d ∈ c, d.1 = none) → HeldS c := by
    intro c
    induction c with
    | nil => intro _; trivial
    | cons d c ih =>
      intro h
      obtain ⟨o,e⟩ := d
      obtain rfl : o = none := h _ List.mem_cons_self
      exact ih fun d m => h d (List.mem_cons_of_mem _ m)
  exact k _ (noteC_none f.1)

theorem noteC_sorted : ∀ f : ONote, f.NF → cnfSorted εF (noteC f)
  | .zero, _ => ⟨trivial,trivial⟩
  | .oadd e n a, h => by
    have k : ∀ (t : Cnf) (g : NONote), cnfSorted εF t → cnfVal εF t < (ω:O)^(g.repr+1) → ∀ m : ℕ,
        cnfSorted εF (List.replicate m (none,g) ++ t) := by
      intro t g st lt m
      induction m with
      | zero => exact st
      | succ m ih =>
        rw [List.replicate_succ,List.cons_append]
        refine ⟨ih.1,?_⟩
        cases m with
        | succ m => exact ⟨le_rfl,ih.2⟩
        | zero =>
          cases t with
          | nil => trivial
          | cons d t =>
            obtain ⟨o,b⟩ := d
            refine ⟨?_,st.2⟩
            have := (mem_le (o:=o) (e:=b) List.mem_cons_self).trans_lt lt
            exact Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp this)
    rw [noteC]
    refine k _ _ (noteC_sorted a h.snd) ?_ n
    rw [noteC_val a h.snd,dif_pos h.fst]
    exact h.snd'.repr_lt.trans ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one _))

theorem sum_good (ok : D.Ok) : Good D.sum := by
  cases D with
  | idx c => exact ok.1
  | low f =>
    refine ⟨noteC_sorted f.1 f.2,?_,fun o e m w q => ?_⟩
    · have k : ∀ c : Cnf, (∀ d ∈ c, d.1 = none) → CleanSum εF c := by
        intro c
        induction c with
        | nil => intro _; trivial
        | cons d c ih =>
          intro h
          obtain ⟨o,e⟩ := d
          obtain rfl : o = none := h _ List.mem_cons_self
          exact ih fun d m => h d (List.mem_cons_of_mem _ m)
      exact k _ (noteC_none f.1)
    · rw [show o = none from noteC_none f.1 _ m] at q; cases q

/-- **The canonical tree of an attained description has this description.** -/
theorem treeW_desc (ok : D.Ok) (h : Att D) : (treeW D).desc = some D := by
  refine desc_eq ?_ (by rw [treeW_rows]; exact tapeW_reads ok)
  have hs : HeldS D.sum := by
    cases D with
    | low f => exact noteC_good f
    | idx c => exact h
  have gs := sum_good ok
  have leaf : (∀ c, D ≠ .idx c) → ((D.sum.all fun d => d.1.isSome || decide (0 < d.2)) = true → D.sum = []) →
      (Tr.leaf (tapeW D) 0).desc.isSome = true := by
    intro nd q
    rw [Tr.desc]
    cases D with
    | idx c => exact absurd rfl (nd c)
    | low f =>
      refine low_leaf (h.resolve_right fun l => ?_) 0
      have p := limit_digits f.1 f.2 l
      have e := q (by
        rw [List.all_eq_true]
        intro d m
        have : (0:NONote) < d.2 := by
          change (0:NONote).repr < d.2.repr
          rw [zero_repr]; exact p d m
        simp [this])
      have v := noteC_val f.1 f.2
      rw [show noteC f.1 = [] from e] at v
      have v : (0:O) = f.repr := v
      rw [← v] at l
      exact l.ne_bot rfl
  unfold treeW
  split_ifs with q
  swap
  · refine leaf ?_ (fun h => absurd h q)
    rintro c rfl
    refine q ?_
    rw [List.all_eq_true]
    rintro ⟨o,f⟩ m
    cases o with
    | some w => rfl
    | none =>
      have : (0:NONote) < f := by
        change (0:NONote).repr < f.repr
        rw [zero_repr]; exact ok.2.1 f m
      simp [this]
  split
  next e =>
    refine leaf ?_ (fun _ => e)
    rintro c rfl
    obtain ⟨w,f,t,e'⟩ := ok.2.2
    rw [Desc.sum,e'] at e; cases e
  next o e t eq =>
    rw [eq] at hs gs q
    have ps : Pos ((o,e)::t) := by
      intro f m
      have := List.all_eq_true.mp q _ m
      simp only [Option.isSome_none,Bool.false_or,decide_eq_true_eq] at this
      have : (0:NONote).repr < f.repr := this
      rwa [zero_repr] at this
    have hk : Sp.eps.key = some none := by rw [Sp.key]
    have first : (letW .eps (o.map treeE) e).inc (.low 0) none = some [(o,e)] ∧ Good [(o,e)] ∧
        HeldS t := by
      cases o with
      | none => exact ⟨inc_none hk trivial e,Good.one e,hs⟩
      | some w => exact ⟨inc_some hk trivial (treeE_desc w gs.head hs.1) e,gs.head.digit e,hs.2⟩
    obtain ⟨c',hi,gc,vc,pc⟩ := wordW_inc t .eps _ hk trivial gs.rest first.2.2 first.2.1 first.1
    refine open_row adv_desc hk hi (fin_word hk trivial _ _ (fin_let hk trivial _ e)) ?_
      (pc (fun f m => ps f (by
        rw [List.mem_singleton.mp m]; exact List.mem_cons_self))
        fun f m => ps f (List.mem_cons_of_mem _ m)) (fun _ q => by cases q)
    rintro rfl
    have l : (0:O) < cnfVal εF [(o,e)] := by
      cases o <;> (rw [cnfVal,cnfVal,add_zero]; exact opow_pos _ omega0_pos)
    exact absurd (vc : (0:O) = _) (l.trans_le le_self_add).ne

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
