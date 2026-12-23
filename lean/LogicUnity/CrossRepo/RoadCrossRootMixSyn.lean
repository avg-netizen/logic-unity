import LogicUnity.CrossRepo.RoadCrossRootMixLaw
import LogicUnity.CrossRepo.RoadCrossRootGenRead

/-!
# CROSS-ROOT: closings over words of different steps

`MW`: words over any inscribed steps, with letters, concatenation and closing. `MW.inc D k` is the
sum of the word in the step `k`: a part in the step `k` counts, a part in a smaller step adds
nothing. `MW.spec`: every such word is a `Pass`. `MRow.reads`: a closing or interior row over it
is a block of the computed rank.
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

/-- The key of a step: stage, position and coefficient. -/
abbrev Key := ℕ × Expr × Expr

noncomputable def fn (k : Key) : O → O := level (k.2.1.val εF) (stage εF k.1) (k.2.2.val εF)

def atKey (i : ℕ) (p q : Syn) : Option Key :=
  (p.desc.bind asExpr).bind fun u => (q.desc.bind asExpr).map fun v => (i,u,v)

/-- Words over any steps. A closing carries the largest step of its word. -/
inductive MW
  | at (i : ℕ) (p q : Syn) (e : Wrd)
  | cat (a b : MW)
  | cap (i : ℕ) (p q : Syn) (a : MW)

def MW.den : MW → ℕ → Pat
  | .at i p q e => e.den (stp i p.rows q.rows)
  | .cat a b => two a.den b.den
  | .cap _ _ _ a => capStep a.den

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

def sameK (k k' : Key) : Bool :=
  decide (k'.1 = k.1) && (cmpExpr k'.2.1 k.2.1 == .eq && cmpExpr k'.2.2 k.2.2 == .eq)

/-- What the sum `c` in the step `k'` becomes in the step `k`. -/
def absorb (D : Desc) (k k' : Key) (c : Cnf) : Option Cnf :=
  if sameK k k' = true then some c else
    if lowOK D k.1 k.2.1 k.2.2 k'.1 k'.2.1 k'.2.2 c = true then some [] else none

/-- The sum of a word in the step `k`. -/
def MW.inc (D : Desc) : MW → Key → Option Cnf
  | .at i p q e, k => (atKey i p q).bind fun k' => e.inc.bind (absorb D k k')
  | .cat a b, k => (a.inc D k).bind fun c => (b.inc D k).map fun d => cnfAdd c d
  | .cap i p q a, k => (atKey i p q).bind fun k' => (a.inc D k').bind fun c =>
      if c.isEmpty = true then none else absorb D k k' (cnfMulPow c nOne)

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

structure KGood (k : Key) : Prop where
  pos : GoodE k.2.1
  coef : GoodE k.2.2

theorem expr_unique (gu : GoodE u) (gv : GoodE v) (h : u.val εF = v.val εF) : u = v :=
  (unique_pair epsilon_jump (u.wt+1)).1 u v (Nat.lt_succ_self _) gu.clean gv.clean h

theorem sameK_eq {k k' : Key} (g : KGood k) (g' : KGood k') (h : sameK k k' = true) : k' = k := by
  obtain ⟨i,u,v⟩ := k
  obtain ⟨i',u',v'⟩ := k'
  obtain ⟨a,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp h
  have a : i' = i := of_decide_eq_true a
  have b : u' = u := expr_unique g'.pos g.pos (cmp_eq_val epsilon_jump g'.pos.wf g.pos.wf (eq_of_beq b))
  have c : v' = v := expr_unique g'.coef g.coef
    (cmp_eq_val epsilon_jump g'.coef.wf g.coef.wf (eq_of_beq c))
  rw [a,b,c]

theorem key_jumps {p q : Syn} {k : Key} (h : atKey i p q = some k) :
    KGood k ∧ Jumps (stp i p.rows q.rows) (fn k) := by
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
  have rp := Syn.reads p hp
  have rq := Syn.reads q hq
  obtain ⟨gu,eu⟩ := rp.ok.expr hu
  obtain ⟨gv,ev⟩ := rq.ok.expr hv
  exact ⟨⟨gu,gv⟩,linked_level (eu ▸ rp.block) (ev ▸ rq.block) (support epsilon_jump i)⟩

theorem absorb_spec {k k' : Key} {M : ℕ → Pat} {S : ℕ → Pat} (ok : D.Ok) (g : KGood k) (g' : KGood k')
    (jl : Jumps L (fn k)) (j' : Jumps M (fn k')) (dz : D.rank ≤ z) (ez : (ω:O)^z = z) (gc : Good c)
    (w : ∀ r, z ≤ r → (ω:O)^r = r → Pass (fn k') r S (cnfVal εF c)) (h : absorb D k k' c = some d) :
    Good d ∧ Pass (fn k) z S (cnfVal εF d) := by
  unfold absorb at h
  split at h
  next s =>
    obtain rfl := Option.some.inj h
    obtain rfl := sameK_eq g g' s
    exact ⟨gc,w z le_rfl ez⟩
  split at h
  next t =>
    obtain rfl := Option.some.inj h
    have l := fun x a b => lowOK_spec (p:=x) ok g.pos g.coef g'.pos g'.coef gc t (dz.trans_lt a) b
    exact ⟨.nil,low_pass jl ez j' (fun x a b => (l x a b).1) (fun x a b => (l x a b).2) w⟩
  next => cases h

/-- **Every word is a pass**, with the computed sum, over every ε-base from `D.rank` on. -/
theorem MW.spec (ok : D.Ok) : ∀ (e : MW) {k : Key} {L : ℕ → Pat} {c : Cnf} {z : O},
    KGood k → Jumps L (fn k) → D.rank ≤ z → (ω:O)^z = z → e.inc D k = some c →
      Good c ∧ Pass (fn k) z e.den (cnfVal εF c)
  | .at i p q e, k, L, c, z, g, jl, dz, ez, h => by
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g',j'⟩ := key_jumps hk
    obtain ⟨gc,pc,sp⟩ := Wrd.spec e hc
    exact absorb_spec ok g g' jl j' dz ez gc (fun r _ er => top_pass j' er pc sp) h
  | .cat a b, k, L, c, z, g, jl, dz, ez, h => by
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ga,pa⟩ := MW.spec ok a g jl dz ez hx
    obtain ⟨gb,pb⟩ := MW.spec ok b g jl dz ez hy
    exact ⟨ga.add gb,by rw [ga.val_add gb]; exact pa.two pb⟩
  | .cap i p q a, k, L, c, z, g, jl, dz, ez, h => by
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨g',j'⟩ := key_jumps hk
    have gc := (MW.spec ok a g' j' dz ez hc).1
    have vv := (cnfMulPow_spec gc.sorted nOne).2
    rw [nOne_repr,opow_one] at vv
    refine absorb_spec ok g g' jl j' dz ez (gc.mul _) (fun r zr er => ?_) h
    rw [vv]
    exact (MW.spec ok a g' j' (dz.trans zr) er hc).2.cap j' er (val_pos_ne ne)

/-! ## The steps that occur -/

def MW.atoms : MW → List (ℕ × Syn × Syn)
  | .at i p q _ => [(i,p,q)]
  | .cat a b => a.atoms ++ b.atoms
  | .cap _ _ _ a => a.atoms

/-- A word with a nonzero sum contains the step. -/
theorem MW.occ : ∀ (e : MW) {k : Key} {c : Cnf}, KGood k → e.inc D k = some c → c.isEmpty ≠ true →
    ∃ x ∈ e.atoms, atKey x.1 x.2.1 x.2.2 = some k
  | .at i p q e, k, c, g, h, ne => by
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    unfold absorb at h
    split at h
    next s =>
      obtain rfl := sameK_eq g (key_jumps hk).1 s
      exact ⟨_,List.mem_singleton_self _,hk⟩
    split at h
    · obtain rfl := Option.some.inj h; exact absurd rfl ne
    · cases h
  | .cat a b, k, c, g, h, ne => by
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    by_cases ea : x.isEmpty = true
    · by_cases eb : y.isEmpty = true
      · rw [List.isEmpty_iff] at ea eb
        subst ea eb
        exact absurd rfl ne
      · obtain ⟨t,m,e⟩ := MW.occ b g hy eb
        exact ⟨t,List.mem_append_right _ m,e⟩
    · obtain ⟨t,m,e⟩ := MW.occ a g hx ea
      exact ⟨t,List.mem_append_left _ m,e⟩
  | .cap i p q a, k, c, g, h, ne => by
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne' =>
    have g' := (key_jumps hk).1
    unfold absorb at h
    split at h
    next s =>
      obtain rfl := sameK_eq g g' s
      exact MW.occ a g hc ne'
    split at h
    · obtain rfl := Option.some.inj h; exact absurd rfl ne
    · cases h

theorem MW.occ_rows : ∀ (e : MW) {x : ℕ × Syn × Syn}, x ∈ e.atoms → ∀ j, ∃ A R,
    A ++ stp x.1 x.2.1.rows x.2.2.rows (j+A.length) ++ R = e.den j
  | .at i p q e, x, h, j => by
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨R,h⟩ := den_prefix (stp i p.rows q.rows) j e
    exact ⟨[],R,h⟩
  | .cat a b, x, h, j => by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨A,R,e⟩ := MW.occ_rows a h j
      exact ⟨A,R ++ b.den (j+(a.den j).length),by rw [MW.den,two,← List.append_assoc,e]⟩
    · obtain ⟨A,R,e⟩ := MW.occ_rows b h (j+(a.den j).length)
      refine ⟨a.den j ++ A,R,?_⟩
      rw [MW.den,two,← e,List.length_append,← add_assoc]
      simp only [List.append_assoc]
  | .cap _ _ _ a, x, h, j => by
    obtain ⟨A,R,e⟩ := MW.occ_rows a h j
    exact ⟨A,R ++ [nodeRow j (j+(a.den j).length)],by rw [MW.den,capStep,← List.append_assoc,e]⟩

/-! ## Rows -/

/-- A closing or interior row over a mixed word whose largest step is `(stage,pos,coef)`. -/
structure MRow where
  op : Op
  base : Syn
  stage : ℕ
  pos : Syn
  coef : Syn
  word : MW

def MRow.rows (s : MRow) : Pat := opRows s.op s.base.rows (s.word.den (slot s.base.rows))

/-- The description of a row over a word whose sum in the largest step is `c`. -/
def finM (o : Op) (k : Key) (D : Desc) (c : Cnf) : Option Desc :=
  if o = .opn ∨ c.isEmpty = true then none else finish o k.1 k.2.1 k.2.2 D c

def MRow.desc (s : MRow) : Option Desc := s.base.desc.bind fun D =>
  (atKey s.stage s.pos s.coef).bind fun k => (s.word.inc D k).bind (finM s.op k D)

theorem finM_reads {k : Key} (rU : Reads U D) (g : KGood k) (jl : Jumps L (fn k)) (gc : Good c)
    {W : ℕ → Pat} (pw : Pass (fn k) D.rank W (cnfVal εF c)) (h : finM o k D c = some E) :
    Reads (opRows o U (W (slot U))) E := by
  obtain ⟨gu,gv⟩ := g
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
  obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  have rU := s.base.reads hD
  obtain ⟨g,jl⟩ := key_jumps hk
  obtain ⟨gc,pw⟩ := s.word.spec rU.ok g jl le_rfl D.rank_eps hc
  exact finM_reads rU g jl gc pw h

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
