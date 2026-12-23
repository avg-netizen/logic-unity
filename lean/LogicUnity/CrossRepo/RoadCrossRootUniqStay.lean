import LogicUnity.CrossRepo.RoadCrossRootUniqLit
import LogicUnity.CrossRepo.RoadCrossRootUniqTotal

/-!
# CROSS-ROOT: when the tape written by `tapeD` is in the class

`tapeD_in`: for a well-formed description `D`, the tape `tapeD D` is in the class exactly if `D` is the description
of some tree (`Att`) and no move with an empty sum in it contains an infinite exponent (`Fr`). `canonG_in`:
the same for the value of `canonG` at a tape of the class.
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
variable {T : ℕ → Pat} {G : O → O} {U V X P Q : Pat} {a x y : O} {c : Cnf} {w : Expr} {D E : Desc} {i j d n : ℕ}
open Compose.Tm (Ex Sound pathLeaf pathLeaf_sound eps_form eps_fix)

/-! ## Finite cuts -/

theorem cut_fin : ∀ {e : ONote}, (natOf e).isSome = true → cutOf e = cutW e
  | .zero, _ => rfl
  | .oadd .zero n .zero, _ => by
    have e0 : smallTower 0 = atomRows := by rw [smallTower,sequence_zero]
    change Calc.cutP (Calc.cutT 0) (smallTower 0) (towerExp 0) (.oadd .zero n .zero) = _
    unfold Calc.cutP
    rw [if_neg (by decide),e0]
    rfl
  | .oadd .zero _ (.oadd _ _ _), h => by simp [natOf] at h
  | .oadd (.oadd _ _ _) _ _, h => by simp [natOf] at h

mutual
theorem lo_blk : ∀ w : Expr, loB w = true → blkE w = blkW w
  | .seed, _ => by rw [blkE,blkW]
  | .move i u v s, h => by
    simp only [loB,Bool.and_eq_true_iff] at h
    rw [blkE,blkW,lo_blk u h.1.1,lo_blk v h.1.2,lo_blkS s _ _ h.2]
theorem lo_blkS : ∀ (c : Cnf) (T : ℕ → Pat) (U : Pat), loS c = true → blkS T U c = blkWS T U c
  | [], _, _, _ => by rw [blkS,blkWS]
  | (none,e)::t, T, U, h => by
    simp only [loS,Bool.and_eq_true_iff] at h
    rw [blkS,blkWS,cut_fin h.1,lo_blkS t _ _ h.2]
  | (some w,e)::t, T, U, h => by
    simp only [loS,Bool.and_eq_true_iff] at h
    rw [blkS,blkWS,cut_fin h.1.2,lo_blk w h.1.1,lo_blkS t _ _ h.2]
end

theorem lowS_blkS : ∀ (f : ONote) (U : Pat), f.NF → lowS U f = blkS epsStep U (noteC f)
  | .zero, _, _ => by rw [lowS,noteC,blkS]
  | .oadd e n a, U, h => by
    have k : ∀ (m : ℕ) (g : NONote) (U : Pat) (t : Cnf), blkS epsStep U (List.replicate m (none,g) ++ t) =
        blkS epsStep ((fun U => U ++ Product.placed epsStep (cutOf g.1) (slot U))^[m] U) t := by
      intro m g
      induction m with
      | zero => intros; rfl
      | succ m ih =>
        intro U t
        rw [Function.iterate_succ_apply,← ih]
        change blkS epsStep U ((none,g) :: (List.replicate m (none,g) ++ t)) = _
        rw [blkS]
    rw [lowS,noteC,k,lowS_blkS a _ h.snd,dif_pos h.fst]

theorem tapeD_eq (D : Desc) : tapeD D = blkS epsStep (Product.advance atomRows) D.sum := by
  cases D with
  | low f => exact lowS_blkS f.1 _ f.2
  | idx c => rfl

theorem blkE_reads (h : GoodE w) : Reads (blkE w) (pureD w) :=
  ⟨by rw [pureD_rank]; exact (blkE_block w).1,pureD_ok h,(blkE_block w).2⟩

/-- No move with an empty sum contains an infinite exponent. -/
def Fr : Desc → Prop
  | .low _ => True
  | .idx c => frS c = true

mutual
/-- `Held` together with finite exponents below the moves with an empty sum. -/
def Stay : Expr → Prop
  | .seed => True
  | .move i u v s => (Stay u ∧ Stay v ∧ StayS s) ∧ (s = [] → Printable 0 (.move i u v []) ∧ loB (.move i u v []) = true)
def StayS : Cnf → Prop
  | [] => True
  | (none,_)::t => StayS t
  | (some w,_)::t => Stay w ∧ StayS t
end

mutual
theorem stay_of : ∀ w : Expr, Held w → frB w = true → Stay w
  | .seed, _, _ => trivial
  | .move i u v s, h, f => by
    simp only [frB,Bool.and_eq_true_iff] at f
    refine ⟨⟨stay_of u h.1.1 f.1.1.1,stay_of v h.1.2.1 f.1.1.2,stayS_of s h.1.2.2 f.1.2⟩,fun e => ⟨h.2 e,?_⟩⟩
    subst e
    have g : loB u = true ∧ loB v = true := by simpa using f.2
    rw [loB,g.1,g.2]; rfl
theorem stayS_of : ∀ c : Cnf, HeldS c → frS c = true → StayS c
  | [], _, _ => trivial
  | (none,_)::t, h, f => stayS_of t h f
  | (some w,_)::t, h, f => by
    rw [frS,Bool.and_eq_true_iff] at f
    exact ⟨stay_of w h.1 f.1,stayS_of t h.2 f.2⟩
end

/-! ## The tree -/

/-- The letter of a digit. -/
def letQ (s : Sp) (X : Option Tr) (e : NONote) : Wd :=
  match X with
  | none => .sm s (cutOf e.1) 0
  | some X => if e = 0 then .put s X else .ovr s (.put s X) (cutOf e.1) 0

mutual
/-- The canonical tree of an expression. -/
def treeQ : Expr → Tr
  | .seed => .src .seed
  | .move i u v s =>
    if s.isEmpty = true then .leaf (blkE (.move i u v s)) 0 else
      .row .opn (treeQ u) (.ins i (treeQ u) (treeQ v))
        (wordQ (.ins i (treeQ u) (treeQ v)) (.one (.ins i (treeQ u) (treeQ v))) s)
/-- The letters of a sum after a word. -/
def wordQ (s : Sp) (a : Wd) : Cnf → Wd
  | [] => a
  | (none,e)::t => wordQ s (.cat a (letQ s none e)) t
  | (some w,e)::t => wordQ s (.cat a (letQ s (some (treeQ w)) e)) t
end

/-- **The canonical tree of a description.** -/
def treeP (D : Desc) : Tr :=
  if (D.sum.all fun d => d.1.isSome || decide (0 < d.2)) = true then
    match D.sum with
    | [] => .leaf (tapeD D) 0
    | (o,e)::t => .row .opn (.leaf (Product.advance atomRows) 0) .eps
        (wordQ .eps (letQ .eps (o.map treeQ) e) t)
  else .leaf (tapeD D) 0

theorem letQ_none (s : Sp) (e : NONote) (j : ℕ) :
    (letQ s none e).den j = Product.placed s.step (cutOf e.1) j := by rw [letQ,Wd.den]

theorem letQ_some (s : Sp) (Y : Tr) (e : NONote) (hj : 4 < j) :
    (letQ s (some Y) e).den j = Product.placed s.step (product Y.rows (cutOf e.1)) j := by
  unfold letQ
  dsimp only
  split_ifs with h
  · subst h
    rw [Wd.den,show cutOf (0:NONote).1 = [] from rfl]
    simp [product,Above.liftAt]
  · rw [Wd.den,placed_product _ _ (by omega) (step_pos s hj)]
    rfl

mutual
theorem treeQ_rows : ∀ w : Expr, (treeQ w).rows = blkE w
  | .seed => by rw [treeQ,Tr.rows,blkE]; rfl
  | .move i u v s => by
    rw [treeQ]
    split_ifs with h
    · rw [Tr.rows]
    · have e : (Sp.ins i (treeQ u) (treeQ v)).step = stp i (blkE u) (blkE v) := by
        rw [Sp.step,treeQ_rows u,treeQ_rows v]
      have r := wordQ_rows s (Sp.ins i (treeQ u) (treeQ v)) (.one (.ins i (treeQ u) (treeQ v)))
        (U:=blkE u) (blkE_block u).2
      rw [Wd.den,e] at r
      rw [Tr.rows,opRows,treeQ_rows u,blkE]
      exact r.symm
theorem wordQ_rows : ∀ (c : Cnf) (s : Sp) (a : Wd) {U : Pat}, 0 < U.length →
    blkS s.step (U ++ a.den (slot U)) c = U ++ (wordQ s a c).den (slot U)
  | [], _, _, _, _ => by rw [blkS,wordQ]
  | (none,e)::t, s, a, U, l => by
    rw [blkS,wordQ,← wordQ_rows t s _ l,Wd.den,Calc.two,letQ_none,slot_add,List.append_assoc]
  | (some w,e)::t, s, a, U, l => by
    have g := slot_gt l
    rw [blkS,wordQ,← wordQ_rows t s _ l,Wd.den,Calc.two,letQ_some _ _ _ (by omega),treeQ_rows w,
      slot_add,List.append_assoc]
end

theorem treeP_rows (D : Desc) : (treeP D).rows = tapeD D := by
  unfold treeP
  split_ifs with h
  swap
  · rw [Tr.rows]
  split
  · rw [Tr.rows]
  next o e t q =>
  rw [Tr.rows,Tr.rows,opRows,← wordQ_rows t .eps _ adv_pos,tapeD_eq,q,Sp.step]
  have g := slot_gt adv_pos
  cases o with
  | none => rw [blkS]; congr 2
  | some w => rw [blkS]; congr 2; rw [Option.map_some,letQ_some _ _ _ g,Sp.step,treeQ_rows]

theorem incC_none {s : Sp} {k : SKey} (hk : s.key = some k) (g : KGoodS k) (e : NONote) :
    (letQ s none e).inc D k = some [(none,e)] := by
  rw [letQ,Wd.inc,hk,Option.bind_some,smallG_cutOf,Option.bind_some,absorbS_same g]

theorem incC_some {s : Sp} {k : SKey} (hk : s.key = some k) (g : KGoodS k) {Y : Tr}
    (hY : Y.desc = some (pureD w)) (e : NONote) :
    (letQ s (some Y) e).inc D k = some [(some w,e)] := by
  unfold letQ
  dsimp only
  have p : (Wd.put s Y).inc D k = some [(some w,0)] := by
    rw [Wd.inc,hk,Option.bind_some,hY,Option.bind_some,asExpr_pure,Option.bind_some,absorbS_same g]
  split_ifs with h
  · rw [p,h]
  · rw [Wd.inc,hk,Option.bind_some,p,Option.bind_some,smallG_cutOf,Option.bind_some,
      if_neg (by rintro (q|q); · cases q
                 · exact h q),absorbS_same g]
    have h0 : (0:NONote) < e := by
      change (0:NONote).repr < e.repr
      rw [zero_repr]
      exact pos_iff_ne_zero.mpr fun q => h (note_inj (q.trans zero_repr.symm))
    change some (if (0:NONote) < e then [(some w,0+e)] else _) = _
    rw [if_pos h0,zero_add_note]

theorem finC_let {s : Sp} {k : SKey} (hk : s.key = some k) (g : KGoodS k) (Y : Option Tr) (e : NONote) :
    (letQ s Y e).fin k = true := by
  have q : (s.key.map (sameS k)).getD false = true := by rw [hk]; exact sameS_refl g
  cases Y with
  | none => rw [letQ,Wd.fin]; exact q
  | some Y => unfold letQ; dsimp only; split_ifs <;> (rw [Wd.fin]; exact q)

theorem finC_word {s : Sp} {k : SKey} (hk : s.key = some k) (g : KGoodS k) : ∀ (c : Cnf) (a : Wd),
    a.fin k = true → (wordQ s a c).fin k = true
  | [], _, h => by rw [wordQ]; exact h
  | (none,e)::t, a, _ => by
    rw [wordQ]; exact finC_word hk g t _ (by rw [Wd.fin]; exact finC_let hk g _ e)
  | (some w,e)::t, a, _ => by
    rw [wordQ]; exact finC_word hk g t _ (by rw [Wd.fin]; exact finC_let hk g _ e)

mutual
/-- **The canonical tree of an expression has the expression as its description.** -/
theorem treeQ_desc : ∀ w : Expr, GoodE w → Stay w → (treeQ w).desc = some (pureD w)
  | .seed, _, _ => by rw [treeQ,Tr.desc,if_pos (by decide)]; rfl
  | .move i u v s, h, f => by
    refine desc_eq ?_ (by rw [treeQ_rows]; exact blkE_reads h)
    obtain ⟨gu,gv,gs,fu,fv,fs⟩ := h.parts
    rw [treeQ]
    split_ifs with q
    · obtain rfl : s = [] := by simpa using q
      rw [Tr.desc]
      rw [lo_blk _ (f.2 rfl).2]
      exact leafG_blkW (f.2 rfl).1 0
    · have ne : s ≠ [] := by simpa using q
      have du := treeQ_desc u gu f.1.1
      have dv := treeQ_desc v gv f.1.2.1
      have hk : (Sp.ins i (treeQ u) (treeQ v)).key = some (some (i,u,v)) := by
        rw [Sp.key,du,dv,Option.bind_some,Option.bind_some,asExpr_pure,asExpr_pure]; rfl
      have g : KGoodS (some (i,u,v)) := ⟨gu,gv⟩
      have ps : Pos s := none_pos_of_fine _ fs
      obtain ⟨c',hi,gc,vc,_⟩ := wordQ_inc s (Sp.ins i (treeQ u) (treeQ v)) (.one (.ins i (treeQ u) (treeQ v)))
        (D:=pureD u) hk g gs f.1.2.2 (Good.one 0)
        (by rw [Wd.inc,hk,Option.bind_some,absorbS_same g])
      have e : c' = s := by
        have one : cnfVal εF [((none : Option Expr),(0:NONote))] = 1 := by
          rw [cnfVal,cnfVal,zero_repr,opow_zero,add_zero]
        rw [one,Ordinal.one_add_of_omega0_le (omega_le_sum ps ne)] at vc
        exact (unique_pair epsilon_jump (cnfWt c'+1)).2 _ _ (Nat.lt_succ_self _) gc.clean gs.clean
          gc.sorted gs.sorted vc
      subst e
      refine open_row du hk hi (finC_word hk g _ _ ?_) ne ps ?_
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
theorem wordQ_inc : ∀ (c : Cnf) (s : Sp) (a : Wd) {D : Desc} {k : SKey} {c0 : Cnf}, s.key = some k →
    KGoodS k → Good c → StayS c → Good c0 → a.inc D k = some c0 →
    ∃ c', (wordQ s a c).inc D k = some c' ∧ Good c' ∧ cnfVal εF c' = cnfVal εF c0 + cnfVal εF c ∧
      (Pos c0 → Pos c → Pos c')
  | [], _, _, _, _, c0, _, _, _, _, g0, h => ⟨c0,by rw [wordQ]; exact h,g0,by rw [cnfVal,add_zero],
      fun p _ => p⟩
  | (none,e)::t, s, a, D, k, c0, hk, g, gc, fc, g0, h => by
    have g1 := Good.one e
    obtain ⟨c',hi,gc',vc,pc⟩ := wordQ_inc t s (.cat a (letQ s none e)) (D:=D) hk g gc.rest fc (g0.add g1)
      (by rw [Wd.inc,h,Option.bind_some,incC_none hk g]; rfl)
    refine ⟨c',by rw [wordQ]; exact hi,gc',?_,fun p q => pc (p.add fun f m => ?_)
      fun f m => q f (List.mem_cons_of_mem _ m)⟩
    · rw [vc,g0.val_add g1,cnfVal,cnfVal,cnfVal,add_zero,add_assoc]
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      exact q _ List.mem_cons_self
  | (some w,e)::t, s, a, D, k, c0, hk, g, gc, fc, g0, h => by
    have g1 := gc.head.digit e
    obtain ⟨c',hi,gc',vc,pc⟩ := wordQ_inc t s (.cat a (letQ s (some (treeQ w)) e)) (D:=D) hk g gc.rest fc.2
      (g0.add g1) (by rw [Wd.inc,h,Option.bind_some,incC_some hk g (treeQ_desc w gc.head fc.1)]; rfl)
    refine ⟨c',by rw [wordQ]; exact hi,gc',?_,fun p q => pc (p.add (pos_digit w e))
      fun f m => q f (List.mem_cons_of_mem _ m)⟩
    rw [vc,g0.val_add g1,cnfVal,cnfVal,cnfVal,add_zero,add_assoc]
end

/-- Letters of finite exponent are read in a leaf. -/
theorem wordQ_ex {L : Pat → Option Compose.Tm} (s : Sound L) : ∀ (c : Cnf) {U : Pat} {a : O},
    (∀ d ∈ c, d.1 = none ∧ (ω:O)^d.2.repr < (ω:O)^(ω:O)) → Ex L U → Block U (ε_ a) →
    Ex L (blkS epsStep U c)
  | [], _, _, _, h, _ => by rw [blkS]; exact h
  | (some w,e)::t, _, _, q, _, _ => by cases (q _ List.mem_cons_self).1
  | (none,e)::t, U, a, q, h, b => by
    have l : 0 < U.length := by
      by_contra q
      obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos q)
      exact (one_lt_omega0.trans (omega0_lt_epsilon a)).ne (hasRankRaw_unique unit.rank b.rank)
    rw [blkS]
    exact wordQ_ex s t (fun d m => q d (List.mem_cons_of_mem _ m))
      (h.index s (cutT_ex _ _) b ((cutOf_spec e).1) (q _ List.mem_cons_self).2)
      (epsilon_jump.advances.index ((cutOf_spec e).1) b l)

theorem low_leafC {f : NONote} (h : f.repr < (ω:O)^(ω:O)) (n : ℕ) :
    (leafG n (tapeD (.low f))).isSome = true := by
  refine leaf_ex (f:=f) ?_ (tapeD_reads (D:=.low f) trivial).block
  rw [tapeD_eq]
  refine wordQ_ex (pathLeaf_sound epsilon_jump n) _ (a:=0) (fun d m => ⟨noteC_none _ d m,?_⟩) adv_ex firstEpsilon_block
  obtain ⟨o,e⟩ := d
  obtain rfl : o = none := noteC_none _ _ m
  refine lt_of_le_of_lt ?_ h
  have := mem_le (o:=none) (e:=e) m
  rw [Desc.sum,noteC_val f.1 f.2] at this
  exact this

/-- **The canonical tree of an attained description has this description.** -/
theorem treeP_desc (ok : D.Ok) (h : Att D) (fr : Fr D) : (treeP D).desc = some D := by
  refine desc_eq ?_ (by rw [treeP_rows]; exact tapeD_reads ok)
  have hs : StayS D.sum := by
    cases D with
    | low f =>
      refine stayS_of _ (noteC_good f) ((frS_iff _).mpr fun o e m w q => ?_)
      rw [show o = none from noteC_none f.1 _ m] at q; cases q
    | idx c => exact stayS_of c h fr
  have gs := sum_good ok
  have leaf : (∀ c, D ≠ .idx c) → ((D.sum.all fun d => d.1.isSome || decide (0 < d.2)) = true → D.sum = []) →
      (Tr.leaf (tapeD D) 0).desc.isSome = true := by
    intro nd q
    rw [Tr.desc]
    cases D with
    | idx c => exact absurd rfl (nd c)
    | low f =>
      refine low_leafC (h.resolve_right fun l => ?_) 0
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
  unfold treeP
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
    have first : (letQ .eps (o.map treeQ) e).inc (.low 0) none = some [(o,e)] ∧ Good [(o,e)] ∧
        StayS t := by
      cases o with
      | none => exact ⟨incC_none hk trivial e,Good.one e,hs⟩
      | some w => exact ⟨incC_some hk trivial (treeQ_desc w gs.head hs.1) e,gs.head.digit e,hs.2⟩
    obtain ⟨c',hi,gc,vc,pc⟩ := wordQ_inc t .eps _ hk trivial gs.rest first.2.2 first.2.1 first.1
    refine open_row adv_desc hk hi (finC_word hk trivial _ _ (finC_let hk trivial _ e)) ?_
      (pc (fun f m => ps f (by
        rw [List.mem_singleton.mp m]; exact List.mem_cons_self))
        fun f m => ps f (List.mem_cons_of_mem _ m)) (fun _ q => by cases q)
    rintro rfl
    have l : (0:O) < cnfVal εF [(o,e)] := by
      cases o <;> (rw [cnfVal,cnfVal,add_zero]; exact opow_pos _ omega0_pos)
    exact absurd (vc : (0:O) = _) (l.trans_le le_self_add).ne


/-! ## The exact condition -/

/-- **The tape written by `tapeD` is in the class exactly under these two conditions.** -/
theorem tapeD_in (ok : D.Ok) : TreeBase (tapeD D) ↔ Att D ∧ Fr D := by
  constructor
  · rintro ⟨s,e,h⟩
    obtain ⟨E,h⟩ := Option.isSome_iff_exists.mp h
    have r := s.reads h
    rw [e] at r
    obtain rfl := r.unique (tapeD_reads ok)
    refine ⟨s.att h,?_⟩
    have l : LC (fun w => frB w = true) s.rows := by
      rw [e]; exact fun V m w hw => lo_fr w (tapeD_lc _ V m w hw)
    have q := Tr.her her_fr fr_src s h l
    cases E with
    | low f => trivial
    | idx c => exact (frS_iff c).mpr q
  · rintro ⟨h,f⟩
    exact ⟨treeP D,treeP_rows D,by rw [treeP_desc ok h f]; rfl⟩

/-- **`canonG` stays in the class exactly for the descriptions with `Fr`.** -/
theorem canonG_in (h : canonG n P = some Q) (k : TreeIn P) :
    ∃ D, descT (P.drop 3) = some D ∧ Q = stem ++ tapeD D ∧ (TreeIn Q ↔ Fr D) := by
  obtain ⟨U,rfl,s,rfl,hs⟩ := k
  obtain ⟨D,hs⟩ := Option.isSome_iff_exists.mp hs
  have r := s.reads hs
  have d : (stem ++ s.rows).drop 3 = s.rows := rfl
  unfold canonG at h
  rw [d,if_pos rfl] at h
  obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain rfl := (treeG_sound hE).unique r
  refine ⟨E,(descT_iff _ _).mpr ⟨s,rfl,hs⟩,rfl,?_⟩
  constructor
  · rintro ⟨V,e,t⟩
    rw [← List.append_cancel_left e] at t
    exact ((tapeD_in r.ok).mp t).2
  · intro f
    exact ⟨_,rfl,(tapeD_in r.ok).mpr ⟨s.att hs,f⟩⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
