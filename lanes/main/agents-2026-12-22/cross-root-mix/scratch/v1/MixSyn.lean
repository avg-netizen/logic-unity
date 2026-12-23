import MixLaw
import GenRead

/-!
# CROSS-ROOT: closings over words of different steps

`MW` is the syntax of a word relative to its largest step `(i,u,v)` over a base with
description `D`: words in that step, words in smaller steps, closings of words mixed from
smaller steps, concatenation, closing.
`MW.inc` computes the sum added in the largest step; a smaller word adds nothing.
`MW.spec`: every such word is a `Pass`. `mix_reads`: a closing or interior row over it has the
description of the row over the largest step alone.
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
variable {U V P Q S X : Pat} {D E : Desc} {i j k m n f K : ℕ} {o : Op} {c d : Cnf}
variable {u v w u' v' : Expr} {G : O → O} {z r p α β β' : O} {L : ℕ → Pat} {g : Pat → Option Desc}

/-- The step with stage `i`, position `P` and coefficient `Q`. -/
abbrev stp (i : ℕ) (P Q : Pat) : ℕ → Pat := inscribe (atBlock P) Q (lifted epsStep i)

inductive MW
  | top (e : Wrd)
  | low (i : ℕ) (p q : Syn) (e : Wrd)
  | lowCap (i : ℕ) (p q : Syn) (a : MW)
  | cat (a b : MW)
  | cap (a : MW)

def MW.den (L : ℕ → Pat) : MW → ℕ → Pat
  | .top e => e.den L
  | .low i p q e => e.den (stp i p.rows q.rows)
  | .lowCap i p q a => capStep (a.den (stp i p.rows q.rows))
  | .cat a b => two (a.den L) (b.den L)
  | .cap a => capStep (a.den L)

/-- `w` is below every point of the largest step above the base. -/
def under (D : Desc) (u v w : Expr) : Bool :=
  cmpG (pureD w) D != .gt || cmpExpr w u == .lt || cmpExpr w v == .lt

def lowLead (D : Desc) (u v : Expr) : Cnf → Bool
  | (some w,_)::_ => under D u v w
  | _ => true

def lowOK (D : Desc) (i : ℕ) (u v : Expr) (i' : ℕ) (u' v' : Expr) (c : Cnf) : Bool :=
  (decide (i' < i) || (decide (i' = i) && (cmpExpr u' u == .lt ||
    (cmpExpr u' u == .eq && cmpExpr v' v == .lt)))) &&
    (under D u v u' && (under D u v v' && lowLead D u v c))

def MW.inc (D : Desc) : MW → ℕ → Expr → Expr → Option Cnf
  | .top e, _, _, _ => e.inc
  | .low i' p q e, i, u, v => (p.desc.bind asExpr).bind fun u' => (q.desc.bind asExpr).bind fun v' =>
      e.inc.bind fun c => if lowOK D i u v i' u' v' c = true then some [] else none
  | .lowCap i' p q a, i, u, v => (p.desc.bind asExpr).bind fun u' => (q.desc.bind asExpr).bind fun v' =>
      (a.inc D i' u' v').bind fun c => if c.isEmpty = false ∧
        lowOK D i u v i' u' v' (cnfMulPow c nOne) = true then some [] else none
  | .cat a b, i, u, v => (a.inc D i u v).bind fun c => (b.inc D i u v).map fun d => cnfAdd c d
  | .cap a, i, u, v => (a.inc D i u v).bind fun c => if c.isEmpty = true then none else some (cnfMulPow c nOne)

/-! ## Points above the base -/

theorem under_spec (ok : D.Ok) (gu : GoodE u) (gv : GoodE v) (gw : GoodE w)
    (h : under D u v w = true) (zp : D.rank < p)
    (mem : p ∈ Set.range (level (u.val εF) (stage εF i) (v.val εF))) : w.val εF < p := by
  have g := epsilon_jump
  have ji := support g i
  rcases Bool.or_eq_true_iff.mp h with h|h
  · rcases Bool.or_eq_true_iff.mp h with h|h
    · have q := cmpG_spec (pureD_ok gw) ok
      rw [pureD_rank] at q
      refine lt_of_le_of_lt ?_ zp
      cases e : cmpG (pureD w) D with
      | lt => rw [e] at q; exact (show w.val εF < D.rank from q).le
      | eq => rw [e] at q; exact (show w.val εF = D.rank from q).le
      | gt => rw [e] at h; cases h
    · exact (cmp_lt_val g gw.wf gu.wf (eq_of_beq h)).trans_le
        (point_ge_pos ji.normal ji.eps (v.val_pos g) mem)
  · exact (cmp_lt_val g gw.wf gv.wf (eq_of_beq h)).trans_le (reach_coeff ji.normal ji.eps mem)

theorem point_ge_core (mem : p ∈ Set.range (level (u.val εF) (stage εF i) (v.val εF))) :
    coreBound ≤ p :=
  (u.val_ge_coreBound epsilon_jump).trans (point_ge_pos (support epsilon_jump i).normal
    (support epsilon_jump i).eps (v.val_pos epsilon_jump) mem)

/-- What the test on a smaller step gives at the points of the largest one. -/
theorem lowOK_spec (ok : D.Ok) (gu : GoodE u) (gv : GoodE v) (gu' : GoodE u') (gv' : GoodE v')
    (gc : Good c) {i' : ℕ} (h : lowOK D i u v i' u' v' c = true) (zp : D.rank < p)
    (mem : p ∈ Set.range (level (u.val εF) (stage εF i) (v.val εF))) :
    level (u'.val εF) (stage εF i') (v'.val εF) p = p ∧ cnfVal εF c < p := by
  have g := epsilon_jump
  have ji := support g i
  obtain ⟨lex,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hu,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hv,hc⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨lower_fixed g (v.val_pos g) mem ?_ (under_spec ok gu gv gu' hu zp mem)
    (under_spec ok gu gv gv' hv zp mem),?_⟩
  · rcases Bool.or_eq_true_iff.mp lex with q|q
    · exact .inl (of_decide_eq_true q)
    obtain ⟨a,q⟩ := Bool.and_eq_true_iff.mp q
    refine .inr ?_
    rcases Bool.or_eq_true_iff.mp q with q|q
    · exact .inl ⟨of_decide_eq_true a,cmp_lt_val g gu'.wf gu.wf (eq_of_beq q)⟩
    · obtain ⟨b,q⟩ := Bool.and_eq_true_iff.mp q
      exact .inr ⟨of_decide_eq_true a,cmp_eq_val g gu'.wf gu.wf (eq_of_beq b),
        cmp_lt_val g gv'.wf gv.wf (eq_of_beq q)⟩
  · have cp := point_ge_core mem
    rcases c with _|⟨⟨_|w,e⟩,t⟩
    · exact (Expr.val_pos g .seed).trans_le cp
    · exact (none_small gc.sorted).trans_le cp
    · have gw : GoodE w := ⟨gc.sorted.1.1,gc.clean.1,gc.fine _ _ List.mem_cons_self w rfl⟩
      have ep : (ω:O)^p = p := by
        obtain ⟨y,rfl⟩ := mem
        exact ji.eps.atLevel ji.normal _ _ y
      refine not_le.mp fun q => absurd ((le_sum_iff g gc.sorted ep cp).mp q) (not_le.mpr ?_)
      exact under_spec ok gu gv gw hc zp mem

theorem Good.nil : Good ([] : Cnf) := ⟨⟨trivial,trivial⟩,trivial,fun _ _ m => absurd m List.not_mem_nil⟩

theorem val_pos_ne (ne : c.isEmpty ≠ true) : 0 < cnfVal εF c := by
  rcases c with _|⟨⟨o,e⟩,t⟩
  · exact absurd rfl ne
  · exact cnfVal_pos_cons εF o e t

/-- **Every word is a pass**, with the computed sum, over every ε-base from `D.rank` on. -/
theorem MW.spec (ok : D.Ok) : ∀ (e : MW) {i : ℕ} {u v : Expr} {L : ℕ → Pat} {c : Cnf} {z : O},
    GoodE u → GoodE v → Jumps L (level (u.val εF) (stage εF i) (v.val εF)) →
    D.rank ≤ z → (ω:O)^z = z → e.inc D i u v = some c → Good c ∧
      Pass (level (u.val εF) (stage εF i) (v.val εF)) z (e.den L) (cnfVal εF c)
  | .top e, i, u, v, L, c, z, _, _, jl, _, ez, h => by
    obtain ⟨gc,pc,sp⟩ := Wrd.spec e h
    exact ⟨gc,top_pass jl ez pc sp⟩
  | .low i' p q e, i, u, v, L, c, z, gu, gv, jl, dz, ez, h => by
    obtain ⟨u',hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v',hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next t =>
    obtain rfl := Option.some.inj h
    obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
    have rp := Syn.reads p hp
    have rq := Syn.reads q hq
    obtain ⟨gu',eu⟩ := rp.ok.expr hu
    obtain ⟨gv',ev⟩ := rq.ok.expr hv
    obtain ⟨gc,pc,sp⟩ := Wrd.spec e hc
    have j' := linked_level (eu ▸ rp.block) (ev ▸ rq.block) (support epsilon_jump i')
    have k := fun x a b => lowOK_spec (p:=x) ok gu gv gu' gv' gc t (dz.trans_lt a) b
    exact ⟨.nil,low_pass jl ez j' (fun x a b => (k x a b).1) (fun x a b => (k x a b).2)
      fun r _ er => top_pass j' er pc sp⟩
  | .lowCap i' p q a, i, u, v, L, c, z, gu, gv, jl, dz, ez, h => by
    obtain ⟨u',hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v',hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next t =>
    obtain ⟨ne,t⟩ := t
    obtain rfl := Option.some.inj h
    obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
    have rp := Syn.reads p hp
    have rq := Syn.reads q hq
    obtain ⟨gu',eu⟩ := rp.ok.expr hu
    obtain ⟨gv',ev⟩ := rq.ok.expr hv
    have j' := linked_level (eu ▸ rp.block) (ev ▸ rq.block) (support epsilon_jump i')
    have gc := (MW.spec ok a gu' gv' j' dz ez hc).1
    have vv := (cnfMulPow_spec gc.sorted nOne).2
    rw [nOne_repr,opow_one] at vv
    have k := fun x a b => lowOK_spec (p:=x) ok gu gv gu' gv' (gc.mul _) t (dz.trans_lt a) b
    refine ⟨.nil,low_pass jl ez j' (fun x a b => (k x a b).1) (fun x a b => (k x a b).2)
      fun r zr er => ?_⟩
    rw [vv]
    exact (MW.spec ok a gu' gv' j' (dz.trans zr) er hc).2.cap j' er
      (val_pos_ne (by rw [ne]; exact Bool.false_ne_true))
  | .cat a b, i, u, v, L, c, z, gu, gv, jl, dz, ez, h => by
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ga,pa⟩ := MW.spec ok a gu gv jl dz ez hx
    obtain ⟨gb,pb⟩ := MW.spec ok b gu gv jl dz ez hy
    exact ⟨ga.add gb,by rw [ga.val_add gb]; exact pa.two pb⟩
  | .cap a, i, u, v, L, c, z, gu, gv, jl, dz, ez, h => by
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain rfl := Option.some.inj h
    obtain ⟨ga,pa⟩ := MW.spec ok a gu gv jl dz ez hx
    have vv := (cnfMulPow_spec ga.sorted nOne).2
    rw [nOne_repr,opow_one] at vv
    exact ⟨ga.mul _,by rw [vv]; exact pa.cap jl ez (val_pos_ne ne)⟩

/-! ## Rows -/

/-- A closing or interior row over a mixed word. -/
structure MRow where
  op : Op
  base : Syn
  stage : ℕ
  pos : Syn
  coef : Syn
  word : MW

def MRow.rows (s : MRow) : Pat :=
  opRows s.op s.base.rows (s.word.den (stp s.stage s.pos.rows s.coef.rows) (slot s.base.rows))

/-- The description of a row over a word whose sum in the largest step is `c`. -/
def finM (o : Op) (i : ℕ) (u v : Expr) (D : Desc) (c : Cnf) : Option Desc :=
  if o = .opn ∨ c.isEmpty = true then none else finish o i u v D c

def MRow.desc (s : MRow) : Option Desc := s.base.desc.bind fun D =>
  (s.pos.desc.bind asExpr).bind fun u => (s.coef.desc.bind asExpr).bind fun v =>
    (s.word.inc D s.stage u v).bind (finM s.op s.stage u v D)

theorem finM_reads (rU : Reads U D) (gu : GoodE u) (gv : GoodE v)
    (jl : Jumps L (level (u.val εF) (stage εF i) (v.val εF))) (gc : Good c)
    {W : ℕ → Pat} (pw : Pass (level (u.val εF) (stage εF i) (v.val εF)) D.rank W (cnfVal εF c))
    (h : finM o i u v D c = some E) : Reads (opRows o U (W (slot U))) E := by
  unfold finM at h
  split at h
  · cases h
  next ne =>
  obtain ⟨no,ne⟩ := not_or.mp ne
  obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  swap
  · cases h
  next fine =>
  obtain rfl := Option.some.inj h
  obtain ⟨fine,f3⟩ := Bool.and_eq_true_iff.mp fine
  obtain ⟨f1,f2⟩ := Bool.and_eq_true_iff.mp fine
  have pc := val_pos_ne ne
  obtain ⟨gd,pd,nd,vd⟩ := opAmt_spec hd gc pc
  have om := omega_le_sum pd nd
  obtain ⟨hr,ok⟩ := head_rankS gu gv (fineB_spec f1 gu.fine) (fineB_spec f2 gv.fine)
    rU.ok gd (fineSumB_spec f3 gd) pd nd
  refine ⟨?_,ok,opRows_len _ _ _ rU.len⟩
  rw [← hr,vd]
  exact pw.rank jl D.rank_eps pc rU.block rU.len no (vd ▸ om)

/-- **Every described mixed row is a block of the computed rank.** -/
theorem MRow.reads (s : MRow) (h : s.desc = some E) : Reads s.rows E := by
  obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
  have rU := s.base.reads hD
  have rp := s.pos.reads hp
  have rq := s.coef.reads hq
  obtain ⟨gu,eu⟩ := rp.ok.expr hu
  obtain ⟨gv,ev⟩ := rq.ok.expr hv
  have jl := linked_level (eu ▸ rp.block) (ev ▸ rq.block) (support epsilon_jump s.stage)
  obtain ⟨gc,pw⟩ := s.word.spec rU.ok gu gv jl le_rfl D.rank_eps hc
  exact finM_reads rU gu gv jl gc pw h

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
