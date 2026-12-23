import LogicUnity.CrossRepo.RoadCrossRootGenDesc
import LogicUnity.CrossRepo.RoadCrossRootGenWord
import LogicUnity.CrossRepo.RoadCrossRootGenStage

/-!
# CROSS-ROOT: closings whose step is itself built from closings

`Syn` is the syntax of bases and `Wrd` that of words. Position and coefficient of an inscribed
step and all index letters are again bases of the syntax. `Syn.rows` writes the row list,
`Syn.desc` computes the description, `Syn.reads` is the soundness theorem.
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
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)

variable {U : Pat} {u v w : Expr} {c d : Cnf} {f : NONote} {z a b : O}

mutual
/-- Bases: a leaf with a search budget; the base step; the smallest pointer into one base step;
the inscribed step with position `p` and coefficient `q`. -/
inductive Syn
  | leaf (U : List (List ℕ × ℕ)) (n : ℕ) : Syn
  | src (p : Src) : Syn
  | eps (o : Op) (U : Syn) (e : Wrd) : Syn
  | stub (U : Syn) : Syn
  | step (i : ℕ) (o : Op) (U p q : Syn) (e : Wrd) : Syn
/-- Words: the step, its index step by a letter, concatenation, repetition, closing. -/
inductive Wrd
  | one : Wrd
  | put (X : Syn) : Wrd
  | sm (X : List (List ℕ × ℕ)) (n : ℕ) : Wrd
  | cat (a b : Wrd) : Wrd
  | rep (a : Wrd) (m : ℕ) : Wrd
  | cap (a : Wrd) : Wrd
end

mutual
def Syn.rows : Syn → Pat
  | .leaf U _ => U
  | .src p => Src.im4 epsStep p
  | .eps o U e => opRows o U.rows (e.den epsStep (slot U.rows))
  | .stub U => innRows U.rows
  | .step i o U p q e =>
      opRows o U.rows (e.den (inscribe (atBlock p.rows) q.rows (lifted epsStep i)) (slot U.rows))
def Wrd.den : Wrd → (ℕ → Pat) → ℕ → Pat
  | .one, L => L
  | .put X, L => Product.placed L X.rows
  | .sm X _, L => Product.placed L X
  | .cat a b, L => two (a.den L) (b.den L)
  | .rep a m, L => many (a.den L) m
  | .cap a, L => capStep (a.den L)
end

def leafG (n : ℕ) (U : Pat) : Option Desc :=
  ((describe (epsStep 5) (stem ++ U)).map pureD).orElse fun _ =>
    (Compose.Tm.expo (Compose.Tm.pathLeaf epsStep n) (U.length+1) U).bind fun
      | .ep f .z => some (.low f)
      | _ => none

/-- A term without epsilon numbers as a notation. -/
def toNote : Compose.Tm → Option NONote
  | .z => some 0
  | .pw e r => (toNote e).bind fun a => (toNote r).map fun b => powN a + b
  | .ep _ _ => none

theorem toNote_repr : ∀ {A : Compose.Tm} {f : NONote}, toNote A = some f → A.val = f.repr
  | .z, f, h => by obtain rfl := Option.some.inj h; exact zero_repr.symm
  | .pw e r, f, h => by
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [NONote.repr_add,powN_repr,← toNote_repr ha,← toNote_repr hb]
    rfl
  | .ep _ _, f, h => by cases h

/-- The exponent of a block of rank below `ε₀`. -/
def smallG (n : ℕ) (X : Pat) : Option NONote :=
  (Compose.Tm.expo (Compose.Tm.pathLeaf epsStep n) (X.length+1) X).bind toNote

theorem smallG_sound {n : ℕ} {X : Pat} {f : NONote} (h : smallG n X = some f) :
    Block X ((ω:O)^f.repr) := by
  obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp h
  have r := Compose.Tm.expo_reads (fun h => Compose.Tm.pathLeaf_sound epsilon_jump n h) _ hA
  exact toNote_repr h ▸ r.2

/-- The sum added to the index. An open word must add only digits of positive exponent. -/
def opAmt : Op → Cnf → Option Cnf
  | .opn, c => if c.all (fun d => d.1.isSome || decide (0 < d.2)) = true then some c else none
  | .cls, c => some (cnfMulPow c nOne)
  | .inn, c => some (cnfMulPow c omegaNote)

mutual
def Syn.desc : Syn → Option Desc
  | .leaf U n => leafG n U
  | .src p => if p.lv4.isSome = true then some (pureD (form p.term)) else none
  | .eps o U e => U.desc.bind fun D => e.inc.bind fun c => (opAmt o c).map D.add
  | .stub U => U.desc.map fun D => D.add [(none,omegaNote)]
  | .step i o U p q e => U.desc.bind fun D => (p.desc.bind asExpr).bind fun u =>
      (q.desc.bind asExpr).bind fun v => e.inc.bind fun c => (opAmt o c).bind fun d =>
        if (fineB i u && fineB i v && fineSumB i d) = true then
          some (pureD (headS i u v (cnfAdd (idxDS i u v D) d))) else none
/-- The sum a word adds to the index. -/
def Wrd.inc : Wrd → Option Cnf
  | .one => some [(none,0)]
  | .put X => (X.desc.bind asExpr).map fun w => [(some w,0)]
  | .sm X n => (smallG n X).map fun f => [(none,f)]
  | .cat a b => a.inc.bind fun c => b.inc.map fun d => cnfAdd c d
  | .rep a m => a.inc.map fun c => repAdd c m
  | .cap a => a.inc.map fun c => cnfMulPow c nOne
end

/-! ## Leaves and amounts -/

theorem leafG_sound {n : ℕ} {D : Desc} (h : leafG n U = some D) : Reads U D := by
  unfold leafG at h
  cases e : describe (epsStep 5) (stem ++ U) with
  | some w =>
    rw [e] at h
    obtain rfl := Option.some.inj h
    obtain ⟨hU,_,lU⟩ := base_of_described e
    obtain ⟨_,_,cl,wf⟩ := describe_in epsilon_jump e
    exact ⟨by rw [pureD_rank]; exact hU,
      pureD_ok ⟨wf,cl,fine_of_printable _ (described_printable epsilon_jump e)⟩,lU⟩
  | none =>
    rw [e] at h
    obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp (show (Compose.Tm.expo
      (Compose.Tm.pathLeaf epsStep n) (U.length+1) U).bind _ = some D from h)
    have r := Compose.Tm.expo_reads
      (fun h => Compose.Tm.pathLeaf_sound epsilon_jump n h) _ hA
    split at h
    next f =>
      obtain rfl := Option.some.inj h
      have b := r.2
      simp only [Compose.Tm.val,add_zero,Compose.Tm.eps_fix] at b
      have q := reads_low b
      exact ⟨q.block,trivial,q.len⟩
    next => cases h

theorem Lw_good (p : Src) : GoodE (form p.term) :=
  ⟨(form_data epsilon_jump _).2.1,(form_data epsilon_jump _).1,
    fine_of_printable _ (form_printable (Src.legal p))⟩

theorem src_reads {p : Src} (l : p.lv4.isSome = true) :
    Reads (Src.im4 epsStep p) (pureD (form p.term)) := by
  have b := (src_base l).1
  have r : (pureD (form p.term)).rank = p.term.rank εF := by
    rw [pureD_rank]; exact (form_data epsilon_jump _).2.2
  refine ⟨by rw [r]; exact b,pureD_ok (Lw_good p),?_⟩
  by_contra q
  have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos q)
  rw [e] at b
  have o := hasRankRaw_unique unit.rank b.rank
  have ge : coreBound ≤ p.term.rank εF := by
    rw [← (form_data epsilon_jump p.term).2.2]; exact Expr.val_ge_coreBound epsilon_jump _
  have h := nonote_repr_lt_coreBound nOne
  rw [nOne_repr] at h
  exact absurd (o ▸ ge) (not_le.mpr h)

theorem Good.rep (h : Good c) : ∀ m, Good (repAdd c m)
  | 0 => h
  | m+1 => (h.rep m).add h

theorem Good.mul (h : Good c) (f : NONote) : Good (cnfMulPow c f) := by
  refine ⟨(cnfMulPow_spec h.sorted f).1,?_,?_⟩
  · rcases c with _|⟨⟨o,e⟩,t⟩
    · exact h.clean
    · change CleanSum εF (if (0:NONote) < f then [(o,e+f)] else (o,e)::t)
      split
      · cases o with
        | none => trivial
        | some w => exact ⟨h.clean.1,trivial⟩
      · exact h.clean
  · rcases c with _|⟨⟨o,e⟩,t⟩
    · exact h.fine
    · change Digs (Fine 0) (if (0:NONote) < f then [(o,e+f)] else (o,e)::t)
      split
      · intro o' e' m w ow
        obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp m)
        exact h.fine _ e List.mem_cons_self w ow
      · exact h.fine

theorem pos_mul (hf : (0:NONote) < f) (c : Cnf) : Pos (cnfMulPow c f) := by
  rcases c with _|⟨⟨o,e⟩,t⟩
  · intro e m; exact absurd m List.not_mem_nil
  · intro e' m
    rw [show cnfMulPow ((o,e)::t) f = [(o,e+f)] from if_pos hf] at m
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    rw [NONote.repr_add]
    have h : (0:NONote).repr < f.repr := hf
    exact h.trans_le le_add_self

theorem omega_pos_note : (0:NONote) < omegaNote := by
  change (0:NONote).repr < omegaNote.repr
  rw [omegaNote_repr]; exact omega0_pos

theorem opAmt_spec {o : Op} (h : opAmt o c = some d) (g : Good c) (p : 0 < cnfVal εF c) :
    Good d ∧ Pos d ∧ d ≠ [] ∧ cnfVal εF d = opAdd o (cnfVal εF c) := by
  have ne : ∀ {d : Cnf}, 0 < cnfVal εF d → d ≠ [] := by
    rintro d h rfl; exact lt_irrefl _ h
  cases o with
  | opn =>
    change (if c.all (fun d => d.1.isSome || decide (0 < d.2)) = true then some c else none) =
      some d at h
    split at h
    next k =>
      obtain rfl := Option.some.inj h
      refine ⟨g,fun e m => ?_,ne p,rfl⟩
      have q := List.all_eq_true.mp k _ m
      have q : (0:NONote) < e := by simpa using q
      exact q
    next => cases h
  | cls =>
    obtain rfl := Option.some.inj h
    have v := (cnfMulPow_spec g.sorted nOne).2
    rw [nOne_repr,opow_one] at v
    exact ⟨g.mul _,pos_mul nOne_pos c,ne (by rw [v]; exact mul_pos p omega0_pos),v⟩
  | inn =>
    obtain rfl := Option.some.inj h
    have v := (cnfMulPow_spec g.sorted omegaNote).2
    rw [omegaNote_repr] at v
    exact ⟨g.mul _,pos_mul omega_pos_note c,ne (by rw [v]; exact mul_pos p (opow_pos _ omega0_pos)),v⟩

/-! ## Soundness -/

mutual
/-- **Every described syntax tree is a block of the described rank.** -/
theorem Syn.reads : ∀ (s : Syn) {D : Desc}, s.desc = some D → Reads s.rows D
  | .leaf U n, D, h => by
    rw [Syn.desc] at h
    rw [Syn.rows]
    exact leafG_sound h
  | .src p, D, h => by
    rw [Syn.desc] at h
    rw [Syn.rows]
    split at h
    next l =>
      obtain rfl := Option.some.inj h
      exact src_reads l
    next => cases h
  | .eps o U e, D, h => by
    rw [Syn.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
    have r := Syn.reads U hE
    obtain ⟨gc,pc,sp⟩ := Wrd.spec e hc
    obtain ⟨gd,pd,nd,vd⟩ := opAmt_spec hd gc pc
    have om := omega_le_sum pd nd
    obtain ⟨ok,α,x,y⟩ := Desc.add_spec r.ok gd pd
    rw [Syn.rows]
    refine ⟨?_,ok,opRows_len _ _ _ r.len⟩
    have b := jump_op epsilon_jump r.block E.rank_eps r.len o (S:=e.den epsStep) sp pc
      (vd ▸ om)
    have q : offset εF (ε_ α) = α + 1 := offset_point epsilon_jump.normal α
    rw [x,q,← vd,add_assoc,Ordinal.one_add_of_omega0_le om] at b
    rw [y]
    exact b
  | .stub U, D, h => by
    rw [Syn.desc] at h
    obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
    have r := Syn.reads U hE
    have po : Pos [(none,omegaNote)] := by
      intro e m
      obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      rw [omegaNote_repr]; exact omega0_pos
    obtain ⟨ok,α,x,y⟩ := Desc.add_spec r.ok (Good.one omegaNote) po
    rw [Syn.rows]
    refine ⟨?_,ok,by simp [innRows,closeAt]⟩
    rw [y,one_val,omegaNote_repr]
    exact inner_close (x ▸ r.block) r.len
  | .step i o U p q e, D, h => by
    rw [Syn.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next fine =>
    obtain rfl := Option.some.inj h
    obtain ⟨fine,f3⟩ := Bool.and_eq_true_iff.mp fine
    obtain ⟨f1,f2⟩ := Bool.and_eq_true_iff.mp fine
    obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
    have r := Syn.reads U hE
    have rp := Syn.reads p hp
    have rq := Syn.reads q hq
    obtain ⟨gu,eu⟩ := rp.ok.expr hu
    obtain ⟨gv,ev⟩ := rq.ok.expr hv
    obtain ⟨gc,pc,sp⟩ := Wrd.spec e hc
    obtain ⟨gd,pd,nd,vd⟩ := opAmt_spec hd gc pc
    have om := omega_le_sum pd nd
    have j := linked_level (eu ▸ rp.block) (ev ▸ rq.block) (support epsilon_jump i)
    obtain ⟨hr,ok⟩ := head_rankS gu gv (fineB_spec f1 gu.fine) (fineB_spec f2 gv.fine)
      r.ok gd (fineSumB_spec f3 gd) pd nd
    rw [Syn.rows]
    refine ⟨?_,ok,opRows_len _ _ _ r.len⟩
    have b := jump_op j r.block E.rank_eps r.len o
      (S:=e.den (inscribe (atBlock p.rows) q.rows (lifted epsStep i))) sp pc (vd ▸ om)
    rw [← hr,vd]
    exact b
/-- **Every described word adds its computed sum**, for every step. -/
theorem Wrd.spec : ∀ (e : Wrd) {c : Cnf}, e.inc = some c → Good c ∧ 0 < cnfVal εF c ∧
    ∀ {L : ℕ → Pat} {F' : O → O}, Advances L F' →
      Segment (e.den L) ∧ Acts (e.den L) F' (cnfVal εF c)
  | .one, c, h => by
    rw [Wrd.inc] at h
    obtain rfl := Option.some.inj h
    have v : cnfVal εF [(none,(0:NONote))] = 1 := by rw [one_val,zero_repr,opow_zero]
    refine ⟨Good.one 0,by rw [v]; exact zero_lt_one,fun adv => ?_⟩
    rw [Wrd.den,v]
    exact ⟨adv.toSegment,adv.step⟩
  | .put X, c, h => by
    rw [Wrd.inc] at h
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨E,hE,hw⟩ := Option.bind_eq_some_iff.mp hw
    have r := Syn.reads X hE
    obtain ⟨gw,ew⟩ := r.ok.expr hw
    refine ⟨gw.digit 0,by rw [digit_val]; exact w.val_pos epsilon_jump,fun adv => ?_⟩
    rw [Wrd.den,digit_val,← ew]
    exact ⟨adv.toSegment.placed _,adv.index r.block⟩
  | .sm X n, c, h => by
    rw [Wrd.inc] at h
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨Good.one f,by rw [one_val]; exact opow_pos _ omega0_pos,fun adv => ?_⟩
    rw [Wrd.den,one_val]
    exact ⟨adv.toSegment.placed _,adv.index (smallG_sound hf)⟩
  | .cat a b, c, h => by
    rw [Wrd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ga,pa,sa⟩ := Wrd.spec a hx
    obtain ⟨gb,pb,sb⟩ := Wrd.spec b hy
    refine ⟨ga.add gb,by rw [ga.val_add gb]; exact pa.trans_le le_self_add,fun adv => ?_⟩
    rw [Wrd.den,ga.val_add gb]
    exact ⟨segment_two (sa adv).1 (sb adv).1,two_acts (sa adv).2 (sb adv).2⟩
  | .rep a m, c, h => by
    rw [Wrd.inc] at h
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ga,pa,sa⟩ := Wrd.spec a hx
    have v := (repAdd_spec ga.sorted m).2
    refine ⟨ga.rep m,?_,fun adv => ?_⟩
    · rw [v]
      exact mul_pos pa (by exact_mod_cast Nat.succ_pos m : (0:O) < ((m+1 : ℕ) : O))
    · rw [Wrd.den,v]
      exact ⟨segment_many (sa adv).1 m,many_acts (sa adv).2 m⟩
  | .cap a, c, h => by
    rw [Wrd.inc] at h
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ga,pa,sa⟩ := Wrd.spec a hx
    have v := (cnfMulPow_spec ga.sorted nOne).2
    rw [nOne_repr,opow_one] at v
    refine ⟨ga.mul _,by rw [v]; exact mul_pos pa omega0_pos,fun adv => ?_⟩
    rw [Wrd.den,v]
    exact ⟨(sa adv).1.cap,cap_acts (sa adv).1 adv.normal (sa adv).2 pa⟩
end

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
