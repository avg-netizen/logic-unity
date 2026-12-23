import LogicUnity.CrossRepo.RoadCrossRootLeafSame

/-!
# CROSS-ROOT: which clauses of the joint class lie over trees

* `pure_clear`: a pure tape is clear. `mixed_tree`: a recognized tape is over a tree.
* `MRow.tree`, `MixIn.tree`: a row over a mixed word is a tree, with the same rows and description.
* `RowOn`: the rows of the limit clauses over a base; `RowOn.gen`: over a described base they are
  described. `covered_split`: a limit clause is over a tree, or a row over a chain base (`ChainIn`),
  or the closing at the own position, or a closing over the reading segment (`ReadIn`). The rank
  conditions of the clauses are not used.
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
open LogicUnity.CrossRepo.DotCrossRootJunkWord (Clear)
variable {U V P Q : Pat} {D E : Desc} {c d : Cnf} {u v w w' : Expr} {k k' : Key} {x y : O} {n : ℕ}

/-! ## Pure tapes are clear -/

theorem pure_clear (v : Valid P) (q : RawNodeProjection.Pure P) : Clear P := by
  have go : ∀ {P Q : Pat}, Reaches P Q → Valid P → RawNodeProjection.Pure P →
      Valid Q ∧ RawNodeProjection.Pure Q := by
    intro P Q r
    induction r with
    | refl => exact fun v p => ⟨v,p⟩
    | tail r s ih =>
      intro v p
      obtain ⟨k,e⟩ := s
      exact ih (raw_call_valid v e) (RawNodeProjection.pure_closed v p ⟨k,e⟩)
  intro Q r
  obtain ⟨v',q'⟩ := go r v q
  exact RawNodeProjection.pure_no_M v' q'

/-! ## Mixed words -/

theorem expr_eps (w : Expr) : (ω:O)^(w.val εF) = w.val εF := by
  conv_lhs => rw [← expr_fixed w]
  rw [omega0_opow_epsilon,expr_fixed]

theorem under_le (ok : D.Ok) (gu : GoodE u) (gv : GoodE v) (gw : GoodE w) (gw' : GoodE w')
    (l : w.val εF ≤ w'.val εF) (h : under D u v w' = true) : under D u v w = true := by
  have g := epsilon_jump
  unfold under at h ⊢
  rcases Bool.or_eq_true_iff.mp h with h|h
  · rcases Bool.or_eq_true_iff.mp h with h|h
    · have a := cmpG_spec (pureD_ok gw') ok
      have b := cmpG_spec (pureD_ok gw) ok
      rw [pureD_rank] at a b
      have : (cmpG (pureD w) D != .gt) = true := by
        cases e : cmpG (pureD w) D with
        | lt => rfl
        | eq => rfl
        | gt =>
          rw [e] at b
          have b : D.rank < w.val εF := b
          cases e' : cmpG (pureD w') D with
          | lt => rw [e'] at a; exact absurd (b.trans_le l) (not_lt.mpr (show w'.val εF < D.rank from a).le)
          | eq => rw [e'] at a; exact absurd (b.trans_le l) (not_lt.mpr (show w'.val εF = D.rank from a).le)
          | gt => rw [e'] at h; cases h
      rw [this]; rfl
    · have a := l.trans_lt (cmp_lt_val g gw'.wf gu.wf (eq_of_beq h))
      have b := cmpExpr_spec g gw.wf gu.wf
      have : cmpExpr w u = .lt := by
        cases e : cmpExpr w u with
        | lt => rfl
        | eq => rw [e] at b; exact absurd a (not_lt.mpr (show w.val εF = u.val εF from b).ge)
        | gt => rw [e] at b; exact absurd a (not_lt.mpr (show u.val εF < w.val εF from b).le)
      rw [this]; simp
  · have a := l.trans_lt (cmp_lt_val g gw'.wf gv.wf (eq_of_beq h))
    have b := cmpExpr_spec g gw.wf gv.wf
    have : cmpExpr w v = .lt := by
      cases e : cmpExpr w v with
      | lt => rfl
      | eq => rw [e] at b; exact absurd a (not_lt.mpr (show w.val εF = v.val εF from b).ge)
      | gt => rw [e] at b; exact absurd a (not_lt.mpr (show v.val εF < w.val εF from b).le)
    rw [this]; simp

theorem lead_le (ok : D.Ok) (gu : GoodE u) (gv : GoodE v) (gc : Good c) (gd : Good d)
    (l : cnfVal εF c ≤ cnfVal εF d) (h : lowLead D u v d = true) : lowLead D u v c = true := by
  have g := epsilon_jump
  rcases c with _|⟨⟨_|w,f⟩,t⟩
  · rfl
  · rfl
  have gw : GoodE w := ⟨gc.sorted.1.1,gc.clean.1,gc.fine _ _ List.mem_cons_self w rfl⟩
  have cw : coreBound ≤ w.val εF := w.val_ge_coreBound g
  have l := ((le_sum_iff g gc.sorted (expr_eps w) cw).mpr le_rfl).trans l
  rcases d with _|⟨⟨_|w',f'⟩,t'⟩
  · exact absurd (l : _ ≤ (0:O)) (not_le.mpr (w.val_pos g))
  · exact absurd (cw.trans l) (not_le.mpr (none_small gd.sorted))
  have gw' : GoodE w' := ⟨gd.sorted.1.1,gd.clean.1,gd.fine _ _ List.mem_cons_self w' rfl⟩
  exact under_le ok gu gv gw gw' ((le_sum_iff g gd.sorted (expr_eps w) cw).mp l) h

/-- `k'` is below `k` over `D`, with the sum `c`. -/
def LowK (D : Desc) (k k' : Key) (c : Cnf) : Prop :=
  sameK k k' ≠ true ∧ lowOK D k.1 k.2.1 k.2.2 k'.1 k'.2.1 k'.2.2 c = true

theorem LowK.abs (h : LowK D k k' c) : absorb D k k' c = some [] := by
  rw [absorb,if_neg h.1,if_pos h.2]

theorem LowK.le (ok : D.Ok) (g : KGood k) (gc : Good c) (gd : Good d) (h : LowK D k k' d)
    (l : cnfVal εF c ≤ cnfVal εF d) : LowK D k k' c := by
  refine ⟨h.1,?_⟩
  obtain ⟨a,h⟩ := Bool.and_eq_true_iff.mp h.2
  obtain ⟨b,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨a,Bool.and_eq_true_iff.mpr ⟨b,Bool.and_eq_true_iff.mpr
    ⟨e,lead_le ok g.pos g.coef gc gd l h⟩⟩⟩

theorem repAdd_nil : ∀ m, repAdd ([] : Cnf) m = []
  | 0 => rfl
  | m+1 => by rw [repAdd,repAdd_nil m]; rfl

/-- A word in a lower step has the sum 0, piece by piece. -/
theorem wd_low (ok : D.Ok) (g : KGood k) (g' : KGood k') {s : Sp} (hk : s.key = some (some k')) :
    ∀ (e : Wrd) {c : Cnf}, e.inc = some c → LowK D k k' c → (e.wd s).inc D (some k) = some []
  | .one, c, h, l => by
    rw [Wrd.inc] at h
    obtain rfl := Option.some.inj h
    rw [Wrd.wd,Wd.inc,hk,Option.bind_some]; exact l.abs
  | .put X, c, h, l => by
    rw [Wrd.inc] at h
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨Dx,hx,hw⟩ := Option.bind_eq_some_iff.mp hw
    rw [Wrd.wd,Wd.inc,hk,Option.bind_some,Syn.tr_desc X hx,Option.bind_some,hw,Option.bind_some]
    exact l.abs
  | .sm X n, c, h, l => by
    rw [Wrd.inc] at h
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Wrd.wd,Wd.inc,hk,Option.bind_some,hf,Option.bind_some]; exact l.abs
  | .cat a b, c, h, l => by
    rw [Wrd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    have ga := (Wrd.spec a hx).1
    have gb := (Wrd.spec b hy).1
    have v := ga.val_add gb
    rw [Wrd.wd,Wd.inc,
      wd_low ok g g' hk a hx (l.le ok g ga (ga.add gb) (by rw [v]; exact le_self_add)),
      Option.bind_some,
      wd_low ok g g' hk b hy (l.le ok g gb (ga.add gb) (by rw [v]; exact le_add_self))]
    rfl
  | .rep a m, c, h, l => by
    rw [Wrd.inc] at h
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
    have ga := (Wrd.spec a hx).1
    have le : ∀ m, cnfVal εF x ≤ cnfVal εF (repAdd x m)
      | 0 => le_rfl
      | m+1 => by rw [repAdd,(ga.rep m).val_add ga]; exact le_add_self
    rw [Wrd.wd,repW_inc (wd_low ok g g' hk a hx (l.le ok g ga (ga.rep m) (le m))) m,repAdd_nil]
  | .cap a, c, h, l => by
    rw [Wrd.inc] at h
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Wrd.wd,Wd.inc,hk,Option.bind_some,Wrd.wd_inc a (k:=some k') g' hk hx,Option.bind_some,
      if_neg (nonempty_of a hx)]
    exact l.abs

theorem key_tr {i : ℕ} {p q : Syn} (h : atKey i p q = some k) :
    Sp.key (.ins i p.tr q.tr) = some (some k) := by
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
  rw [Sp.key,Syn.tr_desc p hp,Syn.tr_desc q hq,Option.bind_some,Option.bind_some,hu,hv]; rfl

def MW.wd : MW → Wd
  | .at i p q e => e.wd (.ins i p.tr q.tr)
  | .cat a b => .cat a.wd b.wd
  | .cap i p q a => .cap (.ins i p.tr q.tr) a.wd

theorem MW.wd_den : ∀ e : MW, e.wd.den = e.den
  | .at i p q e => by rw [MW.wd,Wrd.wd_den,Sp.step,Syn.tr_rows,Syn.tr_rows,MW.den]
  | .cat a b => by rw [MW.wd,Wd.den,MW.wd_den a,MW.wd_den b,MW.den]
  | .cap i p q a => by rw [MW.wd,Wd.den,MW.wd_den a,MW.den]

theorem MW.wd_inc (ok : D.Ok) : ∀ (e : MW) {k : Key} {c : Cnf}, KGood k → e.inc D k = some c →
    e.wd.inc D (some k) = some c
  | .at i p q e, k, c, g, h => by
    rw [MW.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    have g' := (key_jumps hk).1
    rw [MW.wd]
    by_cases s : sameK k k' = true
    · rw [absorb,if_pos s] at h
      obtain rfl := Option.some.inj h
      obtain rfl := sameK_eq g g' s
      exact Wrd.wd_inc e (k:=some k') g' (key_tr hk) hc
    · rw [absorb,if_neg s] at h
      split at h
      next l =>
        obtain rfl := Option.some.inj h
        exact wd_low ok g g' (key_tr hk) e hc ⟨s,l⟩
      next => cases h
  | .cat a b, k, c, g, h => by
    rw [MW.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [MW.wd,Wd.inc,MW.wd_inc ok a g hx,Option.bind_some,MW.wd_inc ok b g hy]; rfl
  | .cap i p q a, k, c, g, h => by
    rw [MW.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    rw [MW.wd,Wd.inc,key_tr hk,Option.bind_some,MW.wd_inc ok a (key_jumps hk).1 hx,Option.bind_some]
    exact h

/-- **A row over a mixed word is a tree**, with the same rows and the same description. -/
theorem MRow.tree (s : MRow) (h : s.desc.isSome = true) : TreeBase s.rows := by
  obtain ⟨E,h⟩ := Option.isSome_iff_exists.mp h
  rw [MRow.desc] at h
  obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  have ok := (Syn.reads s.base hD).ok
  refine ⟨.row s.op s.base.tr (.ins s.stage s.pos.tr s.coef.tr) s.word.wd,?_,?_⟩
  · rw [Tr.rows,Syn.tr_rows,MW.wd_den]; rfl
  · unfold finM at h
    split at h
    · cases h
    next ne =>
    obtain ⟨no,ne⟩ := not_or.mp ne
    rw [Tr.desc,Syn.tr_desc _ hD,Option.bind_some,key_tr hk,Option.bind_some,
      MW.wd_inc ok _ (key_jumps hk).1 hc,Option.bind_some,if_neg (fun q => no q.1),finS,if_neg ne]
    rw [h]; rfl

theorem MixIn.tree (h : MixIn P) : TreeIn P := by
  obtain ⟨s,rfl,h⟩ := h
  exact ⟨_,rfl,s.tree h⟩

theorem TreeIn.ordZ (h : TreeIn P) : OrdZ P := by
  obtain ⟨U,rfl,h⟩ := h
  exact .base h

theorem mixed_tree (r : recognized epsStep P = true) : TreeIn P := by
  obtain ⟨u,h⟩ := Option.isSome_iff_exists.mp r
  obtain ⟨p,hp,_⟩ := Option.map_eq_some_iff.mp h
  have e := (PointerCover.Stack.Mixed.Parse.decoded epsilon_jump.toSegment hp).2
  have e : stem ++ p.rows epsStep = P := e
  exact ⟨_,e.symm,(SymBase.mixed (by rw [e]; exact r)).gen.tree⟩

/-! ## Rows over a base -/

/-- A closing over a word in one inscribed step or in the ε-step, or a smallest interior row. -/
inductive RowOn (U : Pat) : Pat → Prop
  | step (p q : Src) (e : SegE (Option Src)) (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true) :
      RowOn U (closeAt U (e.den (advAtoms (gStep p q) LX) (slot U)))
  | eps (e : SegE Unit) : RowOn U (closeAt U (e.den (fun _ => epsStep) (slot U)))
  | epsInner : RowOn U (innRows U)
  | inner (p q : Src) (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true) : RowOn U (innGRows U p q)

theorem RowOn.gen (h : GenBase U) (r : RowOn U V) : GenBase V := by
  obtain ⟨s,rfl,hs⟩ := h
  cases r with
  | step p q e lp lq =>
    refine ⟨.step 0 .cls s (.src p) (.src q) (ofSeg ofLetter e),?_,
      step_desc hs lp lq (ofSeg_inc letter_inc e) (by decide)⟩
    rw [Syn.rows,Syn.rows,Syn.rows,ofSeg_den (letter_den _)]
    rfl
  | eps e =>
    refine ⟨.eps .cls s (ofSeg (fun _ => .one) e),?_,?_⟩
    · rw [Syn.rows,ofSeg_den (A:=fun _ => epsStep) (fun _ => by rw [Wrd.den])]
      rfl
    · obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp
        (ofSeg_inc (k:=fun _ : Unit => Wrd.one) (fun _ => by rw [Wrd.inc]; rfl) e)
      rw [Syn.desc,hD,hc]; rfl
  | epsInner =>
    refine ⟨.stub s,by rw [Syn.rows],?_⟩
    rw [Syn.desc,Option.isSome_map]
    exact hs
  | inner p q lp lq =>
    refine ⟨.step 0 .inn s (.src p) (.src q) .one,?_,
      step_desc hs lp lq (by rw [Wrd.inc]; rfl) (by decide)⟩
    rw [Syn.rows,Syn.rows,Syn.rows,Wrd.den]
    rfl

def segO : SegE Unit → SegE (Option Src)
  | .atom _ => .atom none
  | .cat a b => .cat (segO a) (segO b)
  | .rep a m => .rep (segO a) m
  | .cap a => .cap (segO a)

theorem segO_den (L : ℕ → Pat) : ∀ e : SegE Unit,
    (segO e).den (advAtoms L LX) = e.den (fun _ => L)
  | .atom _ => rfl
  | .cat a b => by rw [segO,SegE.den,segO_den L a,segO_den L b]; rfl
  | .rep a m => by rw [segO,SegE.den,segO_den L a]; rfl
  | .cap a => by rw [segO,SegE.den,segO_den L a]; rfl

theorem RowOn.word {p q : Src} (e : SegE Unit) (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true) :
    RowOn U (closeAt U (e.den (fun _ => gStep p q) (slot U))) := by
  rw [← segO_den]; exact .step p q _ lp lq

theorem RowOn.letter {p q r : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    (lr : r.lv4.isSome = true) :
    RowOn U (closeAt U (Product.placed (gStep p q) (Src.im4 epsStep r) (slot U))) := by
  have h : Src.im4 epsStep r = LX r := by rw [LX,ltr,if_pos lr]
  rw [h]; exact .step p q (.atom (some r)) lp lq

/-! ## The bases of the closing clauses -/

/-- The bases with readers along the chain: the self-position base of level `m` with `k` readers
of the position `s`. -/
def Chained (U : Pat) : Prop := ∃ (s : Src) (m k : ℕ), s.lv4.isSome = true ∧ U = gBase s m k

theorem goodBase_split (h : goodBase U n = true) : GenBase U ∨ Chained U := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact .inl (SymBase.mixed h).gen
  obtain ⟨c,_,h⟩ := List.any_eq_true.mp h
  obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp h
  rcases Bool.or_eq_true_iff.mp h with h|h
  · obtain rfl := of_decide_eq_true h
    exact .inl ⟨.src (Src.ofNat c.unpair.1 c.unpair.1),by rw [Syn.rows],by rw [src_desc l]; rfl⟩
  · exact .inr ⟨_,_,_,l,of_decide_eq_true h⟩

/-- A row over a chain base. -/
def ChainIn (P : Pat) : Prop := ∃ U V, Chained U ∧ RowOn U V ∧ P = stem ++ V

/-- A closing over the reading segment at a position from the sources. -/
def ReadIn (P : Pat) : Prop := ∃ (U : Pat) (p : Src), (GenBase U ∨ Chained U) ∧ p.lv4.isSome = true ∧
  P = stem ++ closeAt U (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot U))

theorem GenBase.row (h : GenBase U) (r : RowOn U V) (e : P = stem ++ V) : TreeIn P :=
  ⟨V,e,(r.gen h).tree⟩

theorem row_split (h : goodBase U n = true) (r : RowOn U V) (e : P = stem ++ V) :
    TreeIn P ∨ ChainIn P :=
  (goodBase_split h).imp (fun h => h.row r e) (fun h => ⟨U,V,h,r,e⟩)

/-- **The limit clauses, by their rows alone**: a tree, a row over a chain base, the closing at the
own position, or a closing over the reading segment. -/
theorem covered_split (h : Covered13 P) : TreeIn P ∨ ChainIn P ∨ SelfClosing P ∨ ReadIn P := by
  have go : TreeIn P ∨ ChainIn P → TreeIn P ∨ ChainIn P ∨ SelfClosing P ∨ ReadIn P := by tauto
  have rec' : ∀ {U : Pat}, recognized epsStep (stem ++ U) = true → GenBase U := fun h => (SymBase.mixed h).gen
  have des : ∀ {U : Pat} {w : Expr}, describe (epsStep 5) (stem ++ U) = some w → GenBase U :=
    fun h => rec' (Option.isSome_iff_exists.mpr ⟨_,h⟩)
  rcases h with h|⟨U,p,q,lp,lq,e,r⟩
  swap; · exact .inl ((rec' r).row (.inner p q lp lq) e)
  rcases h with h|⟨U,p,q,w,lp,lq,e,r⟩
  swap; · exact .inl ((rec' r).row (.step p q w lp lq) e)
  rcases h with h|⟨U,p,q,w,_,lp,lq,e,r,_⟩
  swap; · exact .inl ((des r).row (.word w lp lq) e)
  rcases h with h|⟨U,w,_,e,r⟩|⟨U,_,e,r⟩|⟨p,mp,m,k,w,hp,_,e⟩|⟨p,mp,m,k,hp,_,e⟩
  rotate_left
  · exact .inl ((des r).row (.eps w) e)
  · exact .inl ((des r).row .epsInner e)
  · exact go (.inr ⟨_,_,⟨p,m,k,by rw [hp]; rfl,rfl⟩,.eps w,e⟩)
  · exact go (.inr ⟨_,_,⟨p,m,k,by rw [hp]; rfl,rfl⟩,.epsInner,e⟩)
  rcases h with h|⟨U,p,q,w,_,_,_,lp,lq,e,r,_⟩
  swap; · exact .inl ((des r).row (.step p q w lp lq) e)
  rcases h with h|⟨U,p,q,w,_,_,_,lp,lq,e,r,_⟩
  swap; · exact .inl ((des r).row (.word w lp lq) e)
  rcases h with h|⟨U,p,q,r,_,_,_,_,_,_,_,lp,lq,lr,e,gb,_⟩
  swap; · exact go (row_split gb (.letter lp lq lr) e)
  rcases h with h|⟨U,p,q,_,_,_,_,w,_,_,_,lp,lq,e,gb,_⟩
  swap; · exact go (row_split gb (.word w lp lq) e)
  rcases h with h|⟨n,Q,h,_⟩
  swap
  · obtain ⟨c,h⟩ := firstSome_some h
    unfold exprTry at h
    split at h
    next b => exact go (row_split b.2.2.1 (.word _ b.1 b.2.1) b.2.2.2)
    next => cases h
  rcases h with h|⟨n,Q,h,_⟩
  swap
  · obtain ⟨c,h⟩ := firstSome_some h
    unfold twiceTry at h
    split at h
    next b => exact go (row_split b.2.2.1 (.word (.cat (.atom ()) (.atom ())) b.1 b.2.1) b.2.2.2)
    next => cases h
  rcases h with ⟨U,p,q,_,_,_,_,_,_,_,lp,lq,e,gb,_⟩|h|⟨n,Q,h,_⟩|⟨n,Q,h,_⟩
  · exact go (row_split gb (.word (.atom ()) lp lq) e)
  · exact .inr (.inr (.inl h))
  · obtain ⟨c,h⟩ := firstSome_some h
    unfold indexTry at h
    split at h
    next b => exact go (row_split b.2.2.2.1 (.letter b.1 b.2.1 b.2.2.1) b.2.2.2.2)
    next => cases h
  · obtain ⟨c,h⟩ := firstSome_some h
    unfold readTry at h
    split at h
    next b => exact .inr (.inr (.inr ⟨_,_,goodBase_split b.2.1,b.1,b.2.2⟩))
    next => cases h

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pure_clear
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.mixed_tree
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.MixIn.tree
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.RowOn.gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covered_split
