import LogicUnity.CrossRepo.RoadCrossRootSymJoint

/-!
# CROSS-ROOT: epsilon numbers described by their index sums

A description is `ε_f` with `f < ε₀`, or `ε_c` with `c` a good sum whose leading digit is a
multiple of an expression. Any good sum can be added to the index (`Desc.add_spec`); the sum
may start with digits of rank at least `C`.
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

variable {U : Pat} {u v w : Expr} {c d I J : Cnf} {f : NONote} {z a b : O}

/-! ## Good sums -/

structure Good (c : Cnf) : Prop where
  sorted : cnfSorted εF c
  clean : CleanSum εF c
  fine : Digs (Fine 0) c

def Pos (c : Cnf) : Prop := ∀ e, (none,e) ∈ c → 0 < e.repr

def Lead (c : Cnf) : Prop := ∃ w f t, c = (some w,f)::t

/-- A well-formed clean expression with fine digits. -/
structure GoodE (w : Expr) : Prop where
  wf : w.WF εF
  clean : Clean εF w
  fine : Fine 0 w

theorem Good.fineSum (h : Good c) (p : Pos c) : FineSum 0 c := fineSum_of h.fine p

theorem Good.add (h : Good c) (k : Good d) : Good (cnfAdd c d) :=
  ⟨(cnfAdd_spec epsilon_jump h.sorted k.sorted).1,clean_add h.clean k.clean,h.fine.add k.fine⟩

theorem Good.val_add (h : Good c) (k : Good d) :
    cnfVal εF (cnfAdd c d) = cnfVal εF c + cnfVal εF d :=
  (cnfAdd_spec epsilon_jump h.sorted k.sorted).2

theorem Pos.add (h : Pos c) (k : Pos d) : Pos (cnfAdd c d) :=
  fun e m => (mem_add m).elim (h e) (k e)

theorem Good.one (f : NONote) : Good [(none,f)] :=
  ⟨⟨trivial,trivial⟩,trivial,fun o e m w ow => by
    obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp m); cases ow⟩

theorem GoodE.digit (h : GoodE w) (f : NONote) : Good [(some w,f)] :=
  ⟨⟨⟨h.wf,trivial⟩,trivial⟩,⟨h.clean,trivial⟩,fun o e m w' ow => by
    obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    obtain rfl := Option.some.inj ow
    exact h.fine⟩

theorem digit_val (w : Expr) : cnfVal εF [(some w,0)] = w.val εF := by
  change (ω:O)^(w.val εF + (0:NONote).repr) + 0 = _
  rw [zero_repr,add_zero,add_zero,Expr.val_eps epsilon_jump]

theorem mem_le {o : Option Expr} {e : NONote} : ∀ {c : Cnf}, (o,e) ∈ c →
    (ω:O)^optExp εF o e ≤ cnfVal εF c
  | [], h => absurd h List.not_mem_nil
  | (o',e')::t, h => by
    rw [cnfVal_cons]
    rcases List.mem_cons.mp h with q|q
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
      exact le_self_add
    · exact (mem_le q).trans le_add_self

theorem some_ge (w : Expr) (e : NONote) : coreBound ≤ (ω:O)^optExp εF (some w) e := by
  refine (w.val_ge_coreBound epsilon_jump).trans ?_
  conv_lhs => rw [← Expr.val_eps epsilon_jump w]
  exact opow_le_opow_right omega0_pos le_self_add

/-- The lead of a sorted sum of value at least `C` is an expression. -/
theorem lead_of_ge (h : cnfSorted εF c) (l : coreBound ≤ cnfVal εF c) : Lead c := by
  rcases c with _|⟨⟨_|w,f⟩,t⟩
  · exact absurd l (not_le.mpr (Expr.val_pos epsilon_jump .seed))
  · exact absurd (none_small h) (not_lt.mpr l)
  · exact ⟨w,f,t,rfl⟩

theorem Lead.ge (h : Lead c) : coreBound ≤ cnfVal εF c := by
  obtain ⟨w,f,t,rfl⟩ := h
  exact (some_ge w f).trans (mem_le List.mem_cons_self)

theorem allNone_of_lt (l : cnfVal εF c < coreBound) : AllNone c := by
  rintro (_|w) e m
  · rfl
  · exact absurd ((some_ge w e).trans (mem_le m)) (not_le.mpr l)

theorem omega_le_sum (p : Pos c) (ne : c ≠ []) : ω ≤ cnfVal εF c := by
  rcases c with _|⟨⟨o,f⟩,t⟩
  · exact absurd rfl ne
  refine le_trans ?_ (mem_le (c:=(o,f)::t) List.mem_cons_self)
  cases o with
  | none =>
    have h := p f List.mem_cons_self
    change ω ≤ (ω:O)^f.repr
    conv_lhs => rw [← opow_one ω]
    exact opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr h)
  | some w =>
    refine le_trans ?_ (some_ge w f)
    have h := nonote_repr_lt_coreBound omegaNote
    rw [omegaNote_repr] at h
    exact h.le

/-! ## Descriptions -/

inductive Desc
  | low (f : NONote)
  | idx (c : Cnf)

noncomputable def Desc.rank : Desc → O
  | .low f => ε_ f.repr
  | .idx c => ε_ (cnfVal εF c)

def Desc.Ok : Desc → Prop
  | .low _ => True
  | .idx c => Good c ∧ Pos c ∧ Lead c

structure Reads (U : Pat) (D : Desc) : Prop where
  block : Block U D.rank
  ok : D.Ok
  len : 0 < U.length

theorem Desc.rank_eps (D : Desc) : (ω:O)^D.rank = D.rank := by
  cases D <;> exact eps_range _

def pureD (w : Expr) : Desc := .idx [(some w,0)]

theorem pos_digit (w : Expr) (f : NONote) : Pos [(some w,f)] := by
  intro e m
  cases (Prod.mk.inj (List.mem_singleton.mp m)).1

theorem pureD_ok (h : GoodE w) : (pureD w).Ok := ⟨h.digit 0,pos_digit w 0,⟨w,0,[],rfl⟩⟩

theorem pureD_rank (w : Expr) : (pureD w).rank = w.val εF := by
  change ε_ (cnfVal εF [(some w,0)]) = _
  rw [digit_val,expr_fixed]

/-- The expression of a pure description. -/
def asExpr : Desc → Option Expr
  | .idx [(some w,f)] => if f.1 = 0 then some w else none
  | _ => none

theorem asExpr_pure (w : Expr) : asExpr (pureD w) = some w := by
  change (if (0:NONote).1 = 0 then some w else none) = _
  exact if_pos rfl

theorem asExpr_some {D : Desc} (h : asExpr D = some w) : D = pureD w := by
  unfold asExpr at h
  split at h
  next w' f =>
    split at h
    next e =>
      obtain rfl := Option.some.inj h
      obtain rfl : f = 0 := Subtype.ext e
      rfl
    next => cases h
  next => cases h

theorem Desc.Ok.expr {D : Desc} (ok : D.Ok) (h : asExpr D = some w) :
    GoodE w ∧ D.rank = w.val εF := by
  obtain rfl := asExpr_some h
  obtain ⟨g,_,_⟩ := ok
  exact ⟨⟨g.sorted.1.1,g.clean.1,g.fine _ _ List.mem_cons_self w rfl⟩,pureD_rank w⟩

/-- The value of a sum of digits below the seed, as a notation. -/
def noteOf : Cnf → NONote
  | [] => 0
  | (_,e)::t => powN e + noteOf t

theorem noteOf_repr : ∀ c : Cnf, AllNone c → (noteOf c).repr = cnfVal εF c
  | [], _ => rfl
  | (o,e)::t, h => by
    obtain rfl := h o e List.mem_cons_self
    rw [noteOf,NONote.repr_add,powN_repr,noteOf_repr t h.tail,cnfVal_cons]
    rfl

/-- Add a sum to the index. -/
def Desc.add : Desc → Cnf → Desc
  | .low _, (some w,e)::t => .idx ((some w,e)::t)
  | .low f, d => .low (f + noteOf d)
  | .idx c, d => .idx (cnfAdd c d)

/-- **The index can be increased by any good sum**, small or large. -/
theorem Desc.add_spec {D : Desc} (ok : D.Ok) (g : Good d) (p : Pos d) :
    (D.add d).Ok ∧ ∃ α, D.rank = ε_ α ∧ (D.add d).rank = ε_ (α + cnfVal εF d) := by
  cases D with
  | low f =>
    rcases d with _|⟨⟨_|w,e⟩,t⟩
    · refine ⟨trivial,f.repr,rfl,?_⟩
      change ε_ (f + noteOf []).repr = _
      rw [NONote.repr_add,noteOf_repr [] AllNone.nil]
    · refine ⟨trivial,f.repr,rfl,?_⟩
      change ε_ (f + noteOf ((none,e)::t)).repr = _
      rw [NONote.repr_add,noteOf_repr _ (allNone_of_lt (none_small g.sorted))]
    · have l : Lead ((some w,e)::t) := ⟨w,e,t,rfl⟩
      refine ⟨⟨g,p,l⟩,f.repr,rfl,?_⟩
      have h : f.repr < (ω:O)^(coreBound:O) := by
        rw [core_power]; exact nonote_repr_lt_coreBound f
      rw [Ordinal.add_of_omega0_opow_le h (by rw [core_power]; exact l.ge)]
      rfl
  | idx c =>
    obtain ⟨gc,pc,lc⟩ := ok
    have v := gc.val_add g
    refine ⟨⟨gc.add g,pc.add p,lead_of_ge (gc.add g).sorted ?_⟩,_,rfl,?_⟩
    · rw [v]; exact lc.ge.trans le_self_add
    · change ε_ (cnfVal εF (cnfAdd c d)) = _
      rw [v]

/-! ## The index relative to two expressions -/

def idxD (u v : Expr) : Desc → Cnf
  | .idx ((some w,_)::_) => idxF u v w.wt w
  | _ => []

theorem offset_lead (hb : 0 < b) (ha : coreBound ≤ a) {t : Cnf}
    (ss : cnfSorted εF ((some w,f)::t)) :
    offset (sectionAfter εF a b) (ε_ (cnfVal εF ((some w,f)::t))) =
      offset (sectionAfter εF a b) (w.val εF) := by
  have g := epsilon_jump
  refine offset_congr fun c => ?_
  have fx := section_fixed (a:=a) hb c
  have cs : coreBound ≤ sectionAfter εF a b c := ha.trans (section_gt g.normal g.eps a b c).le
  have es : (ω:O)^(sectionAfter εF a b c) = sectionAfter εF a b c :=
    g.eps.atLevel g.normal a b _
  rw [← le_sum_iff g ss es cs]
  conv_lhs => rw [← fx]
  exact g.normal.strictMono.le_iff_le

theorem idxD_ok {D : Desc} (hu : GoodE u) (hv : GoodE v) (ok : D.Ok) :
    ∃ n, IdxF εF (sectionAfter εF (u.val εF) (v.val εF)) (idxD u v D) D.rank n := by
  have g := epsilon_jump
  cases D with
  | low f =>
    refine ⟨0,.nil ?_⟩
    have lt : ε_ f.repr < sectionAfter εF (u.val εF) (v.val εF) 0 :=
      (low_lt_core f).trans ((u.val_ge_coreBound g).trans_lt (section_gt g.normal g.eps _ _ 0))
    rw [Desc.rank,offset_zero (section_normal g.normal g.eps _ _) lt]
    exact zero_le
  | idx c =>
    obtain ⟨gc,_,w,f,t,rfl⟩ := ok
    have r := idx_fine g hu.wf hv.wf w.wt w le_rfl gc.clean.1 gc.sorted.1.1
      (gc.fine _ _ List.mem_cons_self w rfl)
    exact ⟨_,r.move (offset_lead (v.val_pos g) (u.val_ge_coreBound g) gc.sorted) le_rfl⟩

/-! ## The head with an index sum -/

/-- The head `(0,u,v)` with the sum `J`, or the last letter when the head reaches it. -/
def headE (u v : Expr) (J : Cnf) : Expr :=
  match J with
  | [(some w,f)] => if f.1 = 0 ∧ cmpExpr (.move 0 u v [(some w,f)]) w = .eq then w
      else .move 0 u v [(some w,f)]
  | J => .move 0 u v J

theorem headE_or (u v : Expr) (J : Cnf) : headE u v J = .move 0 u v J ∨
    ∃ w, J = [(some w,0)] ∧ cmpExpr (.move 0 u v J) w = .eq ∧ headE u v J = w := by
  unfold headE
  split
  next w f =>
    split
    next h =>
      obtain rfl : f = 0 := Subtype.ext h.1
      exact .inr ⟨w,rfl,h.2,rfl⟩
    next => exact .inl rfl
  next => exact .inl rfl

/-- A sum that equals an epsilon number is a single letter. -/
theorem single_of_eps {E : O} (gJ : Good J) (es : (ω:O)^E = E) (cs : coreBound ≤ E)
    (h : cnfVal εF J = E) : ∃ w, J = [(some w,0)] := by
  have g := epsilon_jump
  obtain ⟨w,f,t,rfl⟩ := lead_of_ge gJ.sorted (h ▸ cs)
  have hw : E = w.val εF := by
    refine le_antisymm ((le_sum_iff g gJ.sorted es cs).mp h.ge) ?_
    rw [← h]
    exact (le_sum_iff g gJ.sorted (Expr.val_eps g w) (w.val_ge_coreBound g)).mpr le_rfl
  refine ⟨w,?_⟩
  refine (unique_pair g (cnfWt ((some w,f)::t)+1)).2 _ _ (Nat.lt_succ_self _) gJ.clean
    ⟨gJ.clean.1,trivial⟩ gJ.sorted ⟨⟨gJ.sorted.1.1,trivial⟩,trivial⟩ ?_
  rw [h,digit_val,hw]

theorem headE_spec (hu : GoodE u) (hv : GoodE v) (gJ : Good J) (pJ : Pos J) (ne : J ≠ []) :
    GoodE (headE u v J) ∧ (headE u v J).val εF = headVal εF 0 u v J := by
  have g := epsilon_jump
  have wfm : (Expr.move 0 u v J).WF εF := ⟨hu.wf,hv.wf,gJ.sorted.1,gJ.sorted.2⟩
  have h0 : 0 < cnfVal εF J := omega0_pos.trans_le (omega_le_sum pJ ne)
  rcases headE_or u v J with e|⟨w,rfl,hc,e⟩
  swap
  · rw [e]
    have hv' := cmp_eq_val g wfm gJ.sorted.1.1 hc
    exact ⟨⟨gJ.sorted.1.1,gJ.clean.1,gJ.fine _ _ List.mem_cons_self w rfl⟩,hv'.symm⟩
  have fin : Fine 0 (.move 0 u v J) := ⟨le_rfl,hu.fine,hv.fine,gJ.fineSum pJ⟩
  rw [e]
  refine ⟨⟨wfm,⟨⟨?_,?_⟩,hu.clean,hv.clean,gJ.clean,gJ.sorted⟩,fin⟩,rfl⟩
  · have b0 : v.val εF ≤ sectionAfter εF (u.val εF) (v.val εF) 0 :=
      reach_coeff g.normal g.eps ((section_tail g.normal g.eps _ _ _).mp ⟨0,rfl⟩).2
    exact b0.trans_lt ((section_normal g.normal g.eps _ _).strictMono h0)
  · refine lt_of_le_of_ne (le_section g (u.val εF) (v.val εF) _) fun h => ?_
    obtain ⟨w,rfl⟩ := single_of_eps gJ (Expr.val_eps g (.move 0 u v J))
      (Expr.val_ge_coreBound g _) h
    have hw : Expr.val εF (.move 0 u v [(some w,0)]) = w.val εF := by
      rw [← digit_val w]; exact h.symm
    have q := cmpExpr_spec g wfm gJ.sorted.1.1
    have hc : cmpExpr (.move 0 u v [(some w,0)]) w = .eq := by
      cases c : cmpExpr (.move 0 u v [(some w,0)]) w with
      | eq => rfl
      | lt => rw [c] at q; exact absurd hw (ne_of_lt q)
      | gt => rw [c] at q; exact absurd hw (ne_of_gt q)
    have e' : headE u v [(some w,0)] = w := if_pos ⟨rfl,hc⟩
    rw [e'] at e
    have s := congrArg Expr.wt e
    simp only [Expr.wt,cnfWt] at s
    omega

/-- The rank law through the section, for any increment that is at least ω. -/
theorem head_rank {D : Desc} (hu : GoodE u) (hv : GoodE v) (ok : D.Ok) (gd : Good d)
    (pd : Pos d) (nd : d ≠ []) :
    level (u.val εF) εF (v.val εF) (offset (level (u.val εF) εF (v.val εF)) D.rank +
        cnfVal εF d) = (pureD (headE u v (cnfAdd (idxD u v D) d))).rank ∧
      (pureD (headE u v (cnfAdd (idxD u v D) d))).Ok := by
  have g := epsilon_jump
  obtain ⟨_,ix⟩ := idxD_ok hu hv ok
  have gI : Good (idxD u v D) := ⟨ix.sorted,ix.clean,digs_of_fine _ ix.print⟩
  have pI : Pos (idxD u v D) := none_pos_of_fine _ ix.print
  have om := omega_le_sum pd nd
  have vJ := gI.val_add gd
  have ne : cnfAdd (idxD u v D) d ≠ [] := fun h => by
    rw [h] at vJ
    have : (0:O) = _ + _ := vJ
    exact absurd (this ▸ om.trans le_add_self) (not_le.mpr omega0_pos)
  obtain ⟨ge,ve⟩ := headE_spec hu hv (gI.add gd) (pI.add pd) ne
  refine ⟨?_,pureD_ok ge⟩
  rw [pureD_rank,ve,rank_via_section g.normal g.eps (v.val_pos g) _ om,absorb_one ix.lo ix.hi om,
    ← vJ]
  rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
