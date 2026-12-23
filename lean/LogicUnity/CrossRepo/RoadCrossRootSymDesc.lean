import LogicUnity.CrossRepo.RoadCrossRootSymWrite
import LogicUnity.CrossRepo.RoadCrossRootIncInner
import LogicUnity.CrossRepo.BOPathProductEpsilon

/-!
# CROSS-ROOT: descriptions of epsilon bases, closed under every closing rule

`low f` stands for the rank `ε_ f`, `tail w s` for `ε_ (w + s)` with `s` a sum of digits
below the seed. Words in the epsilon step, words in an inscribed step of two sources, and
the smallest interior pointers of both kinds send a described base to a described base.

* `Desc`, `Desc.rank`, `Desc.Ok`, `Reads`.
* `idxD_ok`: the index of a described base in a section, up to one.
* `Reads.eps`, `Reads.epsInner`, `Reads.close`, `Reads.inner`: the four rules.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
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

variable {U : Pat} {u v w up uq : Expr} {s I : Cnf} {f : NONote} {i : ℕ} {z a b : O}

inductive Desc
  | low (f : NONote)
  | tail (w : Expr) (s : Cnf)

noncomputable def Desc.rank : Desc → O
  | .low f => ε_ f.repr
  | .tail w s => ε_ (w.val εF + cnfVal εF s)

def Desc.Ok : Desc → Prop
  | .low _ => True
  | .tail w s => (w.WF εF ∧ Clean εF w ∧ Fine 0 w) ∧ AllNone s ∧ cnfSorted εF s

/-- `U` is a nonempty block of the rank that the good description `D` stands for. -/
structure Reads (U : Pat) (D : Desc) : Prop where
  block : Block U D.rank
  ok : D.Ok
  len : 0 < U.length

theorem core_fixed : εF coreBound = coreBound := core_epsilon

theorem expr_fixed (w : Expr) : ε_ (w.val εF) = w.val εF :=
  fixed_val epsilon_jump w core_fixed

theorem Desc.rank_eps (D : Desc) : (ω:O)^D.rank = D.rank := by
  cases D <;> exact eps_range _

theorem tail_nil (w : Expr) : (Desc.tail w []).rank = w.val εF := by
  change ε_ (w.val εF + 0) = _
  rw [add_zero,expr_fixed]

theorem reads_expr (hU : Block U (w.val εF)) (l : 0 < U.length)
    (ok : w.WF εF ∧ Clean εF w ∧ Fine 0 w) : Reads U (.tail w []) :=
  ⟨by rw [tail_nil]; exact hU,⟨ok,.nil,trivial,trivial⟩,l⟩

theorem reads_described (k : describe (epsStep 5) (stem ++ U) = some w) :
    Reads U (.tail w []) := by
  obtain ⟨hU,_,lU⟩ := base_of_described k
  obtain ⟨_,_,cl,wf⟩ := describe_in epsilon_jump k
  exact reads_expr hU lU ⟨wf,cl,fine_of_printable _ (described_printable epsilon_jump k)⟩

/-! ## Digits -/

theorem fineSum_of {c : Cnf} (a : Digs (Fine i) c)
    (b : ∀ e, (none,e) ∈ c → 0 < e.repr) : FineSum i c := by
  induction c with
  | nil => trivial
  | cons hd t ih =>
    obtain ⟨o,e⟩ := hd
    have at' : Digs (Fine i) t := fun o' e' m => a o' e' (List.mem_cons_of_mem _ m)
    have bt : ∀ e, (none,e) ∈ t → 0 < e.repr := fun e' m => b e' (List.mem_cons_of_mem _ m)
    cases o with
    | none => exact ⟨b e List.mem_cons_self,ih at' bt⟩
    | some w => exact ⟨a _ e List.mem_cons_self w rfl,ih at' bt⟩

theorem digs_of_fine : ∀ c : Cnf, FineSum i c → Digs (Fine i) c
  | [], _ => fun _ _ m => absurd m List.not_mem_nil
  | (none,_)::t, h => by
    intro o' e' m w' ow
    rcases List.mem_cons.mp m with eq|m
    · obtain ⟨rfl,_⟩ := Prod.mk.inj eq
      cases ow
    · exact digs_of_fine t h.2 o' e' m w' ow
  | (some w,e)::t, h => by
    intro o' e' m w' ow
    rcases List.mem_cons.mp m with eq|m
    · obtain ⟨rfl,_⟩ := Prod.mk.inj eq
      obtain rfl := Option.some.inj ow
      exact h.1
    · exact digs_of_fine t h.2 o' e' m w' ow

theorem none_pos_of_fine : ∀ c : Cnf, FineSum i c → ∀ e, (none,e) ∈ c → 0 < e.repr
  | [], _, _, m => absurd m List.not_mem_nil
  | (none,_)::t, h, e, m => by
    rcases List.mem_cons.mp m with eq|m
    · obtain ⟨_,rfl⟩ := Prod.mk.inj eq
      exact h.1
    · exact none_pos_of_fine t h.2 e m
  | (some _,_)::t, h, e, m => by
    rcases List.mem_cons.mp m with eq|m
    · cases (Prod.mk.inj eq).1
    · exact none_pos_of_fine t h.2 e m

theorem delta_fine (e : SegE (Option Src)) : FineSum 0 (deltaCnf e) := by
  refine fineSum_of ((incCnf_digs (Q:=Fine 0)
    (fun x => fine_of_printable _ (Lw_print x)) e).mulOne) ?_
  intro e' m
  obtain ⟨o,e₀,hd⟩ := delta_form e
  rw [hd] at m
  obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
  rw [NONote.repr_add,nOne_repr]
  exact lt_of_lt_of_le zero_lt_one le_add_self

theorem fine_add {a b : Cnf} (h : FineSum i a) (k : FineSum i b) : FineSum i (cnfAdd a b) :=
  fineSum_of ((digs_of_fine _ h).add (digs_of_fine _ k)) fun e m =>
    (mem_add m).elim (none_pos_of_fine _ h e) (none_pos_of_fine _ k e)

theorem clean_add {a b : Cnf} (h : CleanSum εF a) (k : CleanSum εF b) :
    CleanSum εF (cnfAdd a b) :=
  ((digs_of_clean _ h).add (digs_of_clean _ k)).clean

theorem one_sorted (f : NONote) : cnfSorted εF [(none,f)] := ⟨trivial,trivial⟩

theorem one_val (f : NONote) : cnfVal εF [(none,f)] = (ω:O)^f.repr := by
  change (ω:O)^f.repr + 0 = _
  rw [add_zero]

theorem add_one_digit (ss : cnfSorted εF s) (f : NONote) :
    cnfSorted εF (cnfAdd s [(none,f)]) ∧
      cnfVal εF (cnfAdd s [(none,f)]) = cnfVal εF s + (ω:O)^f.repr := by
  obtain ⟨x,y⟩ := cnfAdd_spec epsilon_jump ss (one_sorted f)
  exact ⟨x,by rw [y,one_val]⟩

/-! ## The index of a described base -/

/-- The index sum of a described base relative to two sources. -/
def idxD (p q : Src) : Desc → Cnf
  | .low _ => []
  | .tail w _ => idxOf p q w

theorem section_fixed (hb : 0 < b) (c : O) :
    ε_ (sectionAfter εF a b c) = sectionAfter εF a b c := by
  have g := epsilon_jump
  exact base_fix_of_sec a g.normal (g.eps.pos 0) hb
    ((section_tail g.normal g.eps _ _ _).mp ⟨c,rfl⟩).2

/-- A tail below the seed does not change the index. -/
theorem offset_tail (hb : 0 < b) (w : Expr) {σ : O} (l : σ < coreBound) :
    offset (sectionAfter εF a b) (ε_ (w.val εF + σ)) =
      offset (sectionAfter εF a b) (w.val εF) := by
  have g := epsilon_jump
  refine offset_congr fun c => ?_
  have fx := section_fixed (a:=a) hb c
  constructor
  · intro h
    rw [← fx] at h
    have h := (g.normal.strictMono.le_iff_le (a:=sectionAfter εF a b c)).mp h
    refine le_of_not_gt fun lt => ?_
    have pr := isPrincipal_add_omega0_opow (sectionAfter εF a b c)
    rw [show (ω:O)^(sectionAfter εF a b c) = sectionAfter εF a b c from
      g.eps.atLevel g.normal a b _] at pr
    exact (pr lt ((l.trans_le (w.val_ge_coreBound g)).trans lt)).not_ge h
  · intro h
    refine h.trans ?_
    conv_lhs => rw [← expr_fixed w]
    exact g.normal.strictMono.monotone le_self_add

theorem low_lt_core (f : NONote) : ε_ f.repr < coreBound := by
  have h := epsilon_jump.normal.strictMono (nonote_repr_lt_coreBound f)
  exact h.trans_eq core_fixed

theorem idxD_ok {p q : Src} {D : Desc} (lq : q.lv4.isSome = true) (ok : D.Ok) :
    ∃ n, IdxF εF (sectionAfter εF (p.term.rank εF) (q.term.rank εF)) (idxD p q D) D.rank n := by
  have g := epsilon_jump
  obtain ⟨_,wp,ep⟩ := form_data g p.term
  obtain ⟨_,wq,eq⟩ := form_data g q.term
  cases D with
  | low f =>
    refine ⟨0,.nil ?_⟩
    have lt : ε_ f.repr < sectionAfter εF (p.term.rank εF) (q.term.rank εF) 0 := by
      refine (low_lt_core f).trans (lt_of_le_of_lt ?_ (section_gt g.normal g.eps _ _ 0))
      rw [← ep]
      exact Expr.val_ge_coreBound g _
    rw [Desc.rank,offset_zero (section_normal g.normal g.eps _ _) lt]
    exact zero_le
  | tail w s =>
    obtain ⟨⟨wf,cl,pw⟩,hs,ss⟩ := ok
    have r := idx_fine g wp wq w.wt w le_rfl cl wf pw
    rw [ep,eq] at r
    exact ⟨_,r.move (offset_tail (src_pos lq) w (allNone_small g hs ss)) le_rfl⟩

/-! ## The rules -/

/-- `ω^g` as a notation. -/
def powN (g : NONote) : NONote := ⟨ONote.oadd g.1 1 0,ONote.NF.oadd g.2 1 ONote.NFBelow.zero⟩

theorem powN_repr (g : NONote) : (powN g).repr = (ω:O)^g.repr := by
  show ONote.repr (ONote.oadd g.1 1 0) = (ω:O)^ONote.repr g.1
  simp [ONote.repr]

/-- Add `ω^g` to the index of the epsilon number. -/
def Desc.add (g : NONote) : Desc → Desc
  | .low f => .low (f + powN g)
  | .tail w s => .tail w (cnfAdd s [(none,g)])

theorem Desc.add_ok {D : Desc} (g : NONote) (h : D.Ok) : (D.add g).Ok := by
  cases D with
  | low f => trivial
  | tail w s =>
    exact ⟨h.1,h.2.1.add (fun o e m => (Prod.mk.inj (List.mem_singleton.mp m)).1),
      (add_one_digit h.2.2 g).1⟩

theorem Desc.add_rank {D : Desc} (g : NONote) (h : D.Ok) :
    ∃ α, D.rank = ε_ α ∧ (D.add g).rank = ε_ (α + (ω:O)^g.repr) := by
  cases D with
  | low f =>
    exact ⟨f.repr,rfl,by rw [Desc.add,Desc.rank,NONote.repr_add,powN_repr]⟩
  | tail w s =>
    exact ⟨_,rfl,by rw [Desc.add,Desc.rank,(add_one_digit h.2.2 g).2,add_assoc]⟩

/-- **A closing row over a word in the epsilon step.** -/
theorem Reads.eps {D : Desc} (h : Reads U D) (e : SegE Unit) :
    Reads (closeAt U (e.den (fun _ => epsStep) (slot U))) (D.add (wDigit e.ht)) := by
  obtain ⟨α,x,y⟩ := Desc.add_rank (wDigit e.ht) h.ok
  refine ⟨?_,Desc.add_ok _ h.ok,by simp [closeAt]⟩
  have c := (expr_twin epsilon_jump e (x ▸ h.block) (eps_range _) h.len).1
  have o : offset εF (ε_ α) = α + 1 := offset_point epsilon_jump.normal α
  have w : (ω:O) ≤ (ω:O)^(e.ht+1) := by
    rw [pow_succ']
    exact Ordinal.le_mul_left _ (pow_pos omega0_pos _)
  rw [o,add_assoc,Ordinal.one_add_of_omega0_le w,← wDigit_pow] at c
  rw [y]
  exact c

/-- **The smallest interior pointer of the epsilon step.** -/
theorem Reads.epsInner {D : Desc} (h : Reads U D) :
    Reads (closeAt (U ++ [BOGainMultiplication.stub (slot U)]) [nodeRow (slot U) (slot U + 1)])
      (D.add omegaNote) := by
  obtain ⟨α,x,y⟩ := Desc.add_rank omegaNote h.ok
  refine ⟨?_,Desc.add_ok _ h.ok,by simp [closeAt]⟩
  rw [y,omegaNote_repr]
  exact inner_close (x ▸ h.block) h.len

theorem proper_of_val {I J : Cnf} (e : cnfVal εF I = cnfVal εF J) (h : Proper εF 0 up uq I) :
    Proper εF 0 up uq J := by
  have hv : headVal εF 0 up uq J = headVal εF 0 up uq I := by
    change sectionAfter (stage εF 0) _ _ (cnfVal εF J) = sectionAfter (stage εF 0) _ _ _
    rw [e]
  exact ⟨by rw [hv]; exact h.coeff,by rw [hv,← e]; exact h.last⟩

/-- The head `(0, p, q)` with a fine sum, as a description. -/
def headD (p q : Src) (I : Cnf) : Desc := .tail (.move 0 (form p.term) (form q.term) I) []

theorem reads_head {p q : Src} (hU : Block U (headVal εF 0 (form p.term) (form q.term) I))
    (l : 0 < U.length) (pr : Proper εF 0 (form p.term) (form q.term) I) (ss : cnfSorted εF I)
    (cl : CleanSum εF I) (fi : FineSum 0 I) : Reads U (headD p q I) := by
  have g := epsilon_jump
  obtain ⟨cp,wp,_⟩ := form_data g p.term
  obtain ⟨cq,wq,_⟩ := form_data g q.term
  exact reads_expr hU l ⟨⟨wp,wq,ss.1,ss.2⟩,⟨pr,cp,cq,cl,ss⟩,le_rfl,
    fine_of_printable _ (form_printable (Src.legal p)),
    fine_of_printable _ (form_printable (Src.legal q)),fi⟩

/-- From the rank of a closing over the inscribed step to the head with the index sum. -/
theorem head_rank {p q : Src} {D : Desc} (lq : q.lv4.isSome = true) (ok : D.Ok) {δ : O}
    {J : Cnf} (hδ : ω ≤ δ) (vJ : cnfVal εF J = cnfVal εF (idxD p q D) + δ) :
    level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF)) D.rank + δ) =
      headVal εF 0 (form p.term) (form q.term) J := by
  have g := epsilon_jump
  obtain ⟨_,ix⟩ := idxD_ok (p:=p) lq ok
  rw [rank_via_section g.normal g.eps (src_pos lq) _ hδ,absorb_one ix.lo ix.hi hδ]
  rw [← (form_data g p.term).2.2,← (form_data g q.term).2.2,← vJ]
  rfl

/-- **A closing row over a word in the inscribed step of two sources.** -/
theorem Reads.close {p q : Src} {D : Desc} (h : Reads U D) (e : SegE (Option Src))
    (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true) :
    Reads (closeAt U (e.den (advAtoms (gStep p q) LX) (slot U)))
      (headD p q (ansSum (idxD p q D) e)) := by
  have g := epsilon_jump
  have j := linked_level (src_base lp).1 (src_base lq).1 g
  obtain ⟨_,ix⟩ := idxD_ok (p:=p) lq h.ok
  obtain ⟨s1,s2⟩ := ans_spec ix.sorted e
  have r := jump_expr_close j LX_block e h.block D.rank_eps h.len
  rw [head_rank lq h.ok (Ordinal.le_mul_right _ (inc_pos e)) s2] at r
  exact reads_head r (by simp [closeAt]) (proper_gen ix.sorted e) s1
    (clean_add ix.clean ((incCnf_digs (fun i => (Lw_data i).1) e).mulOne).clean)
    (fine_add ix.print (delta_fine e))

/-- **The smallest interior pointer of the inscribed step of two sources.** -/
theorem Reads.inner {p q : Src} {D : Desc} (h : Reads U D)
    (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true) :
    Reads (closeAt (U ++ gStep p q (slot U)) [nodeRow (slot U) (slot (U ++ gStep p q (slot U)))])
      (headD p q (cnfAdd (idxD p q D) [(none,omegaNote)])) := by
  have g := epsilon_jump
  have j := linked_level (src_base lp).1 (src_base lq).1 g
  obtain ⟨_,ix⟩ := idxD_ok (p:=p) lq h.ok
  obtain ⟨s1,s2⟩ := add_one_digit ix.sorted omegaNote
  have pos : 0 < omegaNote.repr := by rw [omegaNote_repr]; exact omega0_pos
  have r := inner_jump j h.block D.rank_eps h.len
  rw [head_rank lq h.ok omega_le_opow (by rw [s2,omegaNote_repr])] at r
  refine reads_head r (by simp [closeAt])
    (proper_of_val (by rw [s2,cnfVal_snoc]) (proper_tail (I:=idxD p q D) omegaNote)) s1
    (clean_add ix.clean trivial) (fine_add ix.print ⟨pos,trivial⟩)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
