import LogicUnity.CrossRepo.PolynomialVeblenCap
import Proofs.Dec8.IV6EpsilonTermArithmetic
import Mathlib.SetTheory.Ordinal.Notation

/-! An executable signed diagram through the first shifted
polynomial level. The syntax mirrors the finite-level
implementation, but a level is now a bounded normal Cantor
notation, not a natural number. Arbitrary ordinal values are
never passed to a computational decision procedure. -/
namespace LogicUnity.CrossRepo.EffectivePolynomialVeblen
open Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open LogicUnity.CrossRepo.PolynomialVeblenCap
open scoped Ordinal
private abbrev O := Ordinal.{0}
private abbrev Fixed := {x : O // (ω:O)^x=x}

def noteOne : NONote := NONote.ofNat 1

def noteOmega : NONote := NONote.oadd noteOne 1 0 (by exact ONote.NFBelow.zero)

def noteTop : NONote := NONote.opow noteOmega noteOmega

theorem noteOne_value : noteOne.repr=(1:O) := by
  change (ONote.ofNat 1).repr=1
  simp

theorem noteOmega_value : noteOmega.repr=(ω:O) := by
  change ONote.omega.repr=ω
  simp [ONote.omega]

theorem noteTop_value : noteTop.repr=polyBoundary := by
  rw [noteTop,NONote.repr_opow,noteOmega_value]

abbrev Level := {x : NONote // 0<x ∧ x≤noteTop}

noncomputable def Level.ordinal (x : Level) : O := x.1.repr

theorem Level.positive (x : Level) : 0<x.ordinal := x.2.1

theorem Level.upper (x : Level) : x.ordinal≤polyBoundary := by
  rw [←noteTop_value]
  exact x.2.2

noncomputable def family (n : Level) (i : O) : O := veblen n.ordinal i

theorem family_power (n : Level) (i : O) : (ω:O)^family n i=family n i :=
  epsilon_of_veblen_index n.positive i

theorem family_normal (n : Level) : Order.IsNormal (family n) := isNormal_veblen _

inductive Code : Type
  | zero
  | atom : Level → Code → Code
  | node : Code → ℕ → Code → Code
  deriving DecidableEq, Repr

noncomputable def eval : Code→O
  | .zero=>0
  | .atom n i=>family n (eval i)
  | .node e n r=>(ω:O)^eval e*n+eval r

def Code.IsAtom : Code→Prop
  | .atom ..=>True
  | _=>False

def Code.LevelOK (n : Level) : Code→Prop
  | .atom m _=>m≤n
  | _=>True

def Code.Good : Code→Prop
  | .zero=>True
  | .atom n i=>i.Good ∧ i.LevelOK n
  | .node e n r=>e.Good ∧ r.Good ∧ 0<n ∧ eval r<ω^eval e ∧
      ¬(e.IsAtom ∧ n=1 ∧ r=.zero)

noncomputable def skeleton : Code→EpsTerm Fixed
  | .zero=>.zero
  | .atom n i=>.eps ⟨eval (.atom n i),family_power n (eval i)⟩
  | .node e n r=>.node (skeleton e) n (skeleton r)

private abbrev atomVal (i : Fixed) : O := i.1

theorem skeleton_eval (t : Code) : (skeleton t).val atomVal=eval t := by
  induction t with
  | zero => rfl
  | atom => rfl
  | node e n r he hr => simp [skeleton,EpsTerm.val,eval,he,hr]

theorem skeleton_atom (t : Code) : (skeleton t).IsAtom ↔ t.IsAtom := by cases t <;> rfl

theorem skeleton_zero_iff (t : Code) : skeleton t=.zero ↔ t=.zero := by cases t <;> simp [skeleton]

theorem skeleton_valid {t : Code} (ok : t.Good) : (skeleton t).Valid atomVal := by
  induction t with
  | zero => exact trivial
  | atom => exact trivial
  | node e n r he hr =>
    obtain ⟨oe,orr,n0,low,not⟩ := ok
    refine ⟨he oe,hr orr,n0,?_,?_⟩
    · rwa [skeleton_eval,skeleton_eval]
    rintro ⟨a,b,c⟩
    exact not ⟨(skeleton_atom e).mp a,b,(skeleton_zero_iff r).mp c⟩

theorem epsilon_iff_atom {x : Code} (ok : x.Good) : (ω:O)^eval x=eval x ↔ x.IsAtom := by
  rw [←skeleton_eval x,←skeleton_atom]
  exact (EpsTerm.isAtom_iff_epsilon (f:=atomVal) (fun x=>x.2) _ (skeleton_valid ok)).symm

private theorem levels_lt {m n : Level} : m.ordinal<n.ordinal ↔ m<n := Iff.rfl

private theorem levels_le {m n : Level} : m.ordinal≤n.ordinal ↔ m≤n := Iff.rfl

private theorem level_mono (a : O) : Monotone (fun n : Level=>family n a) :=
  fun _ _ h=>veblen_left_monotone a (levels_le.mpr h)

private theorem level_nonfixed {n : Level} {i : Code} (good : i.Good) (ok : i.LevelOK n) :
    eval i<family n (eval i) := by
  induction i generalizing n with
  | zero =>
    exact veblen_pos
  | atom m j ih =>
    have jLt := ih good.1 good.2
    have step := (family_normal m).strictMono jLt
    exact step.trans_le (level_mono _ ok)
  | node e k r =>
    have no : ¬(ω:O)^eval (.node e k r)=eval (.node e k r) :=
      fun h=>(epsilon_iff_atom good).mp h
    have lt := (right_le_opow (eval (.node e k r)) one_lt_omega0).lt_of_ne (Ne.symm no)
    have le : (ω:O)^eval (.node e k r)≤family n (eval (.node e k r)) := by
      rw [←veblen_zero_apply]
      exact veblen_left_monotone _ (zero_le : (0:O)≤_ )
    exact lt.trans_le le

private theorem levelOK_of_nonfixed {n : Level} {i : Code}
    (strict : eval i<family n (eval i)) : i.LevelOK n := by
  cases i with
  | zero | node => exact trivial
  | atom m j =>
    by_contra! bad
    change ¬m≤n at bad
    have equal := veblen_veblen_of_lt (levels_lt.mpr (lt_of_not_ge bad)) (eval j)
    change family n (eval (.atom m j))=eval (.atom m j) at equal
    exact (lt_irrefl _) (equal ▸ strict)

theorem atom_index_strict {n : Level} {i : Code} (ok : (Code.atom n i).Good) :
    eval i<eval (.atom n i) := level_nonfixed ok.1 ok.2

def less : Code→Code→Bool
  | .zero,.zero=>false
  | .zero,_=>true
  | _,.zero=>false
  | .atom n i,.atom m j=>
      if n=m then less i j else if n<m then less i (.atom m j) else less (.atom n i) j
  | .node e _ _,.atom n i=>less e (.atom n i)
  | .atom n i,.node e c r=>less (.atom n i) e ||
      decide (Code.atom n i=e ∧ (1<c ∨ (1=c ∧ r≠.zero)))
  | .node e n r,.node f m s=>less e f ||
      (decide (e=f) && (decide (n<m) || (decide (n=m) && less r s)))
termination_by a b=>sizeOf a+sizeOf b
decreasing_by all_goals simp_wf; all_goals omega

theorem semantic_lt_and_eq (a b : Code) (ha : a.Good) (hb : b.Good) :
    (less a b=true ↔ eval a<eval b) ∧ (eval a=eval b ↔ a=b) := by
  have sm : StrictMono atomVal := fun _ _ h=>h
  have sem := EpsTerm.compare_valid sm (fun x=>x.2)
    (skeleton a) (skeleton b) (skeleton_valid ha) (skeleton_valid hb)
  rw [skeleton_eval,skeleton_eval] at sem
  have injAtoms (n m : Level) (i j : Code) (p : (Code.atom n i).Good) (q : (Code.atom m j).Good)
      (e : eval (.atom n i)=eval (.atom m j)) : n=m ∧ eval i=eval j := by
    have u := atom_index_strict p
    have v := atom_index_strict q
    change family n (eval i)=family m (eval j) at e
    rcases veblen_eq_veblen_iff.mp e with ⟨lvl,eq⟩|⟨lt,coincide⟩|⟨lt,coincide⟩
    · exact ⟨le_antisymm (levels_le.mp lvl.le) (levels_le.mp lvl.ge),eq⟩
    · exact (lt_irrefl _ ((coincide.trans e.symm) ▸ u)).elim
    exact (lt_irrefl _ ((coincide.symm.trans e) ▸ v)).elim
  have syntaxEq : skeleton a=skeleton b ↔ a=b := by
    constructor
    · cases a <;> cases b <;> intro eq <;> try simp [skeleton] at eq <;> try rfl
      · rename_i n i m j
        have ar : eval (.atom n i)=eval (.atom m j) := eq
        obtain ⟨rfl,ij⟩ := injAtoms n m i j ha hb ar
        exact congrArg (Code.atom n) ((semantic_lt_and_eq i j ha.1 hb.1).2.mp ij)
      rename_i e n r f m s
      obtain ⟨eqE,eqN,eqR⟩ := eq
      have l : eval e=eval f := by rw [←skeleton_eval e,←skeleton_eval f,eqE]
      have h : eval r=eval s := by rw [←skeleton_eval r,←skeleton_eval s,eqR]
      rw [((semantic_lt_and_eq e f ha.1 hb.1).2).mp l,
        ((semantic_lt_and_eq r s ha.2.1 hb.2.1).2).mp h,eqN]
    exact congrArg skeleton
  refine ⟨?_,sem.2.trans syntaxEq⟩
  cases a with
  | zero => rw [sem.1];cases b <;> simp [less,skeleton,EpsTerm.lt]
  | atom n i =>
    cases b with
    | zero => rw [sem.1];simp [less,skeleton,EpsTerm.lt]
    | atom m j =>
      rw [less]
      change _ ↔ family n (eval i)<family m (eval j)
      by_cases eq : n=m
      · subst m
        rw [if_pos rfl,(family_normal n).strictMono.lt_iff_lt]
        exact (semantic_lt_and_eq i j ha.1 hb.1).1
      rw [if_neg eq]
      by_cases lt : n<m
      · rw [if_pos lt,(semantic_lt_and_eq i (.atom m j) ha.1 hb).1]
        simp only [veblen_lt_veblen_iff,levels_lt,family,eval]
        have h₁ := levels_lt.mpr lt
        simp [lt,lt.asymm,h₁.ne]
      rw [if_neg lt,(semantic_lt_and_eq (.atom n i) j ha hb.1).1]
      have h₁ := levels_lt.mpr (lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm eq))
      simp only [family,eval,veblen_lt_veblen_iff]
      simp [h₁,h₁.ne',h₁.asymm]
    | node e c r =>
      have ih := semantic_lt_and_eq (.atom n i) e ha hb.1
      have cb := EpsTerm.compare_valid sm (fun x=>x.2)
        (skeleton (.atom n i)) (skeleton e) (skeleton_valid ha) (skeleton_valid hb.1)
      rw [skeleton_eval,skeleton_eval] at cb
      have eEq := ih.2.symm.trans cb.2
      have eLt := ih.1.trans cb.1
      rw [sem.1]
      simp only [less,Bool.or_eq_true,decide_eq_true_eq,eEq,eLt,skeleton,EpsTerm.lt]
      simp only [ne_eq,skeleton_zero_iff]
  | node e c r =>
    cases b with
    | zero => rw [sem.1];simp [less,skeleton,EpsTerm.lt]
    | atom n i =>
      have ih := semantic_lt_and_eq e (.atom n i) ha.1 hb
      have cb := EpsTerm.compare_valid sm (fun x=>x.2)
        (skeleton e) (skeleton (.atom n i)) (skeleton_valid ha.1) (skeleton_valid hb)
      rw [skeleton_eval,skeleton_eval] at cb
      rw [sem.1]
      simpa only [less,skeleton,EpsTerm.lt] using ih.1.trans cb.1
    | node f m s =>
      have ihE := semantic_lt_and_eq e f ha.1 hb.1
      have ihR := semantic_lt_and_eq r s ha.2.1 hb.2.1
      have ce := EpsTerm.compare_valid sm (fun x=>x.2)
        (skeleton e) (skeleton f) (skeleton_valid ha.1) (skeleton_valid hb.1)
      have cr := EpsTerm.compare_valid sm (fun x=>x.2)
        (skeleton r) (skeleton s) (skeleton_valid ha.2.1) (skeleton_valid hb.2.1)
      rw [skeleton_eval,skeleton_eval] at ce cr
      have eEq := ihE.2.symm.trans ce.2
      have eLt := ihE.1.trans ce.1
      have rLt := ihR.1.trans cr.1
      rw [sem.1]
      simp only [less,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,eEq,eLt,rLt,skeleton,EpsTerm.lt,and_or_left]
termination_by sizeOf a+sizeOf b
decreasing_by all_goals (subst_vars; simp_wf; try omega)

def power : Code→Code
  | .atom n i=>.atom n i
  | t=>.node t 1 .zero

theorem power_spec {t : Code} (ok : t.Good) : (power t).Good ∧ eval (power t)=ω^eval t := by
  cases t with
  | atom n i => exact ⟨ok,(family_power _ _).symm⟩
  | zero => simp [power,Code.Good,Code.IsAtom,eval]
  | node e n r =>
    exact ⟨⟨ok,trivial,Nat.one_pos,opow_pos _ omega0_pos,by simp [Code.IsAtom]⟩,by simp [power,eval]⟩

def Code.isAtom : Code→Bool
  | .atom ..=>true
  | _=>false

theorem isAtom_iff (t : Code) : t.isAtom=true ↔ t.IsAtom := by
  cases t <;> simp [Code.isAtom,Code.IsAtom]

def Code.levelOK (n : Level) : Code→Bool
  | .atom m _=>decide (m≤n)
  | _=>true

theorem levelOK_iff (n : Level) (i : Code) : i.levelOK n=true ↔ i.LevelOK n := by
  cases i <;> simp [Code.levelOK,Code.LevelOK]

def valid : Code→Bool
  | .zero=>true
  | .atom n i=>valid i && i.levelOK n
  | .node e n r=>valid e && valid r && decide (0<n) && less r (power e) &&
    !(e.isAtom && decide (n=1 ∧ r=.zero))

theorem valid_iff (t : Code) : valid t=true ↔ t.Good := by
  induction t with
  | zero => simp [valid,Code.Good]
  | atom n i ih => simp only [valid,Bool.and_eq_true,ih,levelOK_iff,Code.Good]
  | node e n r he hr =>
    have a : (e.isAtom && decide (n=1 ∧ r=.zero))=true ↔ e.IsAtom ∧ n=1 ∧ r=.zero := by
      simp only [Bool.and_eq_true,isAtom_iff,decide_eq_true_eq]
    have no : (e.isAtom && decide (n=1 ∧ r=.zero))=false ↔ ¬(e.IsAtom ∧ n=1 ∧ r=.zero) :=
      Bool.eq_false_iff.trans a.not
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',no,he,hr,Code.Good]
    constructor
    · rintro ⟨⟨⟨⟨eOk,rOk⟩,n0⟩,lo⟩,nom⟩
      have edge := (semantic_lt_and_eq r _ rOk (power_spec eOk).1).1.mp lo
      rw [(power_spec eOk).2] at edge
      exact ⟨eOk,rOk,n0,edge,nom⟩
    rintro ⟨eOk,rOk,n0,edge,nom⟩
    have cmp := (semantic_lt_and_eq r _ rOk (power_spec eOk).1).1.mpr ((power_spec eOk).2.symm ▸ edge)
    exact ⟨⟨⟨⟨eOk,rOk⟩,n0⟩,cmp⟩,nom⟩

def makeNode (e : Code) (n : ℕ) (r : Code) : Code :=
  if e.isAtom && decide (n=1 ∧ r=.zero) then e else .node e n r

theorem makeNode_spec {e r : Code} {n : ℕ} (he : e.Good) (hr : r.Good)
    (n0 : 0<n) (bound : eval r<ω^eval e) :
    (makeNode e n r).Good ∧ eval (makeNode e n r)=ω^eval e*n+eval r := by
  unfold makeNode
  split
  next yes =>
    simp only [Bool.and_eq_true,isAtom_iff,decide_eq_true_eq] at yes
    obtain ⟨ae,rfl,rfl⟩ := yes
    cases e with
    | zero => exact False.elim ae
    | node e n r => exact False.elim ae
    | atom n i => exact ⟨he,by simp [eval,family_power]⟩
  next no =>
    refine ⟨⟨he,hr,n0,bound,?_⟩,rfl⟩
    intro yes
    exact no (by simp only [Bool.and_eq_true,isAtom_iff,decide_eq_true_eq];exact yes)

noncomputable def segmentTop : O := veblen (polyBoundary+1) 0

theorem family_fixed_top (n : Level) : family n segmentTop=segmentTop := by
  apply veblen_veblen_of_lt
  exact n.upper.trans_lt (lt_add_of_pos_right _ zero_lt_one)

theorem top_power_fixed : (ω:O)^segmentTop=segmentTop := by
  rw [←veblen_zero_apply]
  exact veblen_veblen_of_lt (zero_le.trans_lt (lt_add_of_pos_right _ zero_lt_one)) 0

theorem eval_below_top {t : Code} (ok : t.Good) : eval t<segmentTop := by
  have fixed := top_power_fixed
  have pos : 0<segmentTop := epsilon_pos fixed
  have closed : IsPrincipal (·+·) segmentTop := fixed ▸ isPrincipal_add_omega0_opow segmentTop
  have mulNatLt {x : O} (xlt : x<segmentTop) (n : ℕ) : x*n<segmentTop := by
    induction n with
    | zero => simpa only [Nat.cast_zero,mul_zero] using pos
    | succ n ih =>
      rw [Nat.cast_succ,mul_add,mul_one]
      exact closed ih xlt
  induction t with
  | zero => exact pos
  | atom n i ih => exact family_fixed_top n ▸ (family_normal n).strictMono (ih ok.1)
  | node e n r ihE ihR =>
    have b : (ω:O)^eval e<segmentTop := fixed ▸ (isNormal_opow one_lt_omega0).strictMono (ihE ok.1)
    exact closed (mulNatLt b n) (ihR ok.2.1)

theorem note_covers_polynomial (x : O) (le : x≤polyBoundary) :
    ∃ n : NONote,n.repr=x := by
  rcases le.eq_or_lt with rfl|small
  · exact ⟨noteTop,noteTop_value⟩
  clear le
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases zero : x=0
    · exact ⟨0,zero.symm⟩
    let e := log ω x
    let r := x%ω^e
    have low : e<ω := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp
      ((opow_log_le_self _ zero).trans_lt small)
    obtain ⟨d,eq⟩ := lt_omega0.mp low
    obtain ⟨n,N⟩ := lt_omega0.mp (div_opow_log_lt x one_lt_omega0)
    have pos : 0<n := by
      have p := div_opow_log_pos ω zero
      rw [N] at p
      exact_mod_cast p
    have rx := mod_opow_log_lt_self ω zero
    obtain ⟨t,T⟩ := ih r rx (rx.trans small)
    let c := NONote.ofNat d
    have C : c.repr=e := by
      change (ONote.ofNat d).repr=e
      rw [ONote.repr_ofNat,eq]
    have B : NONote.below t c := by
      apply ONote.NF.below_of_lt'
      · change t.repr<ω^c.repr
        rw [T,C]
        exact Ordinal.mod_lt _ (opow_ne_zero _ omega0_ne_zero)
      exact t.2
    refine ⟨NONote.oadd c ⟨n,pos⟩ t B,?_⟩
    change (ω:O)^c.repr*(n:O)+t.repr=x
    rw [C,T,←N]
    exact Ordinal.div_add_mod _ _

private theorem polynomial_index_of_fixed {x : O} (small : x<segmentTop) (fp : (ω:O)^x=x) :
    ∃ n : Level, ∃ j : O, j<x ∧ family n j=x := by
  let k := invVeblen₁ x
  have nonzero : 0<k := by
    by_contra! h
    have e : k=0 := le_antisymm h zero_le
    have neq := lt_veblen_invVeblen₁ x
    change x<veblen k x at neq
    rw [e,veblen_zero_apply,fp] at neq
    exact (lt_irrefl _) neq
  have fin : k≤polyBoundary := by
    by_contra! hi
    have le : polyBoundary+1≤k := by rwa [←Order.succ_eq_add_one,Order.succ_le_iff]
    obtain ⟨i,e⟩ := (mem_range_veblen_iff_le_invVeblen₁ (x:=x)).mpr le
    rw [fp] at e
    exact small.not_ge (e ▸ (isNormal_veblen (polyBoundary+1)).monotone (show (0:O) ≤ i from zero_le))
  obtain ⟨n,N⟩ := note_covers_polynomial k fin
  have np : 0<n := by change (0:O)<n.repr; rwa [N]
  have nTop : n≤noteTop := by change n.repr≤noteTop.repr; rwa [N,noteTop_value]
  refine ⟨⟨n,np,nTop⟩,invVeblen₂ x,?_,?_⟩
  · have lo := invVeblen₂_lt x
    rwa [fp] at lo
  · change veblen n.repr (invVeblen₂ x)=x
    rw [N]
    exact (veblen_invVeblen₁_invVeblen₂ x).trans fp

theorem represent_below_top (x : O) (small : x<segmentTop) :
    ∃ t : Code,t.Good ∧ eval t=x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases zero : x=0
    · subst x
      exact ⟨.zero,trivial,rfl⟩
    by_cases fp : (ω:O)^x=x
    · obtain ⟨n,j,lo,eq⟩ := polynomial_index_of_fixed small fp
      obtain ⟨t,ok,e⟩ := ih j lo (lo.trans small)
      have grow : eval t<family n (eval t) := by rwa [e,eq]
      exact ⟨.atom n t,⟨ok,levelOK_of_nonfixed grow⟩,by rw [eval,e,eq]⟩
    let u := log ω x
    let r := x%ω^u
    have uLt : u<x := by
      apply lt_of_le_of_ne (log_le_self _ _)
      intro e
      exact fp (le_antisymm
        ((congrArg (fun z : O=>(ω:O)^z) e).symm.le.trans (opow_log_le_self _ zero))
        (right_le_opow x one_lt_omega0))
    have rLt : r<x := mod_opow_log_lt_self _ zero
    obtain ⟨cu,hu,eu⟩ := ih u uLt (uLt.trans small)
    obtain ⟨cr,hr,er⟩ := ih r rLt (rLt.trans small)
    obtain ⟨n,en⟩ := lt_omega0.mp (div_opow_log_lt x one_lt_omega0)
    have n0 : 0<n := by
      have hold : (0:O)<x/ω^u := div_opow_log_pos _ zero
      rw [en] at hold
      exact_mod_cast hold
    have low : eval cr<ω^eval cu := by
      rw [eu,er]
      exact Ordinal.mod_lt _ (opow_ne_zero _ omega0_ne_zero)
    obtain ⟨ok,e⟩ := makeNode_spec hu hr n0 low
    refine ⟨_,ok,?_⟩
    rw [e,eu,er,←en]
    exact Ordinal.div_add_mod _ _

def Code.head : Code→Code
  | .node e _ _=>e
  | t=>t

def Code.coeff : Code→ℕ
  | .node _ n _=>n
  | _=>1

def Code.tail : Code→Code
  | .node _ _ r=>r
  | _=>.zero

def Code.weight : Code→ℕ
  | .zero=>0
  | .atom ..=>1
  | .node e _ r=>e.weight+r.weight+1

theorem tail_weight_lt {t : Code} (ne : t≠.zero) : t.tail.weight<t.weight := by
  cases t <;> simp_all [Code.tail,Code.weight]

structure View (t : Code) : Prop where
  head_ok : t.head.Good
  tail_ok : t.tail.Good
  coeff_pos : 0<t.coeff
  tail_lt : eval t.tail<ω^eval t.head
  shape : eval t=ω^eval t.head*t.coeff+eval t.tail

theorem view {t : Code} (ok : t.Good) (ne : t≠.zero) : View t := by
  cases t with
  | zero => exact (ne rfl).elim
  | atom n a =>
    refine ⟨ok,trivial,Nat.one_pos,opow_pos _ omega0_pos,?_⟩
    simp [eval,Code.head,Code.coeff,Code.tail,family_power]
  | node e n r => exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,rfl⟩

theorem View.pow_le {t : Code} (v : View t) : ω^eval t.head≤eval t :=
  v.shape ▸ omega_term_ge_head _ v.coeff_pos _

theorem View.lt_pow {t : Code} (v : View t) {e : O} (h : eval t.head<e) :
    eval t<ω^e := by
  rw [v.shape]
  exact (omega_term_lt_next_head _ _ v.tail_lt).trans_le
    ((Ordinal.isNormal_opow one_lt_omega0).monotone (Order.succ_le_of_lt h))

def plus (x y : Code) : Code :=
  if _ : x=.zero then y else
    if y=.zero then x else if less x.head y.head then y else
      if x.head=y.head then makeNode y.head (x.coeff+y.coeff) y.tail
      else makeNode x.head x.coeff (plus x.tail y)
termination_by x.weight
decreasing_by exact tail_weight_lt (by assumption)

theorem plus_spec (x y : Code) (hx : x.Good) (hy : y.Good) :
    (plus x y).Good ∧ eval (plus x y)=eval x+eval y := by
  rw [plus]
  split
  next x0 =>
    subst x
    exact ⟨hy,by simp [eval]⟩
  next x0 =>
    split
    next y0 =>
      subst y
      exact ⟨hx,by simp [eval]⟩
    next y0 =>
      have X := view hx x0
      have Y := view hy y0
      split
      next lt =>
        have so := X.lt_pow ((semantic_lt_and_eq _ _ X.head_ok Y.head_ok).1.mp lt)
        exact ⟨hy,((isPrincipal_add_omega0_opow _ : IsPrincipal (·+·) _).add_eq_right_of_le so Y.pow_le).symm⟩
      next no =>
        split
        next same =>
          have r := makeNode_spec (n:=x.coeff+y.coeff) Y.head_ok Y.tail_ok
            (by have := X.coeff_pos;omega) Y.tail_lt
          refine ⟨r.1,?_⟩
          have h : eval x.head=eval y.head := congrArg eval same
          have absorb : eval x.tail+eval y=eval y :=
            (isPrincipal_add_omega0_opow _ : IsPrincipal (·+·) _).add_eq_right_of_le
              (h ▸ X.tail_lt) Y.pow_le
          rw [r.2,X.shape,add_assoc,absorb,Y.shape,h,←add_assoc,Nat.cast_add,mul_add]
        next ne =>
          have yx : eval y.head<eval x.head := by
            by_contra! notLt
            rcases notLt.eq_or_lt with e|lt
            · exact ne ((semantic_lt_and_eq _ _ X.head_ok Y.head_ok).2.mp e)
            exact no ((semantic_lt_and_eq _ _ X.head_ok Y.head_ok).1.mpr lt)
          have small := Y.lt_pow yx
          obtain ⟨vr,er⟩ := plus_spec x.tail y X.tail_ok hy
          have below : eval (plus x.tail y)<ω^eval x.head := by
            rw [er]
            exact (isPrincipal_add_omega0_opow _ : IsPrincipal (·+·) _ ) X.tail_lt small
          obtain ⟨v,e⟩ := makeNode_spec X.head_ok vr X.coeff_pos below
          refine ⟨v,?_⟩
          rw [e,er,X.shape,add_assoc]
termination_by x.weight
decreasing_by exact tail_weight_lt (by assumption)

theorem eval_pos {t : Code} (h : t.Good) (nonzero : t≠.zero) : 0<eval t := by
  have h := (semantic_lt_and_eq t .zero h trivial).2
  exact pos_of_ne_zero (fun e=>nonzero (h.mp e))

def finalExponent : Code→Code
  | .zero=>.zero
  | .atom n i=>.atom n i
  | .node e _ r=>if r=.zero then e else finalExponent r

theorem finalExponent_good {t : Code} (ok : t.Good) : (finalExponent t).Good := by
  induction t with
  | zero => exact trivial
  | atom n i => exact ok
  | node e n r _ ih =>
    rw [finalExponent]
    split
    · exact ok.1
    exact ih ok.2.1

theorem skeleton_finalExponent (t : Code) : skeleton (finalExponent t)=(skeleton t).trailingCode := by
  induction t with
  | zero => rfl
  | atom n i => rfl
  | node e n r _ ih =>
    by_cases z : r=.zero <;> simp [finalExponent,skeleton,EpsTerm.trailingCode,skeleton_zero_iff,z,ih]

theorem finalExponent_eval {t : Code} (ok : t.Good) (pos : 0<eval t) :
    eval (finalExponent t)=trailingPower (eval t) := by
  rw [←skeleton_eval (finalExponent t),skeleton_finalExponent,
    (EpsTerm.trailingCode_spec (fun x : Fixed=>x.2) (skeleton t) (skeleton_valid ok)
      (by rwa [skeleton_eval])).2,skeleton_eval]

/-- Convert a bare Cantor coefficient to the common syntax. -/
def liftNote : ONote→Code
  | .zero=>.zero
  | .oadd e n r=>.node (liftNote e) n.val (liftNote r)

theorem liftNote_eval (n : ONote) : eval (liftNote n)=n.repr := by
  induction n with
  | zero => rfl
  | oadd e n r he hr => simp only [liftNote,eval,he,hr,ONote.repr]

theorem liftNote_good (n : ONote) (ok : n.NF) : (liftNote n).Good := by
  induction n with
  | zero => exact trivial
  | oadd e n r he hr =>
    refine ⟨he ok.fst,hr ok.snd,n.2,?_,?_⟩
    · rw [liftNote_eval,liftNote_eval]
      exact ok.snd'.repr_lt
    · intro bad
      cases e <;> exact bad.1

/-- Multiplication by a Cantor note, starting at an epsilon
anchor. Each exponent is shifted by the anchor itself. -/
def scaled (a : Code) : ONote→Code
  | .zero=>.zero
  | .oadd e n r=>makeNode (plus a (liftNote e)) n.val (scaled a r)

theorem scaled_spec {a : Code} (aok : a.Good) (eps : (ω:O)^eval a=eval a)
    (n : ONote) (ok : n.NF) : (scaled a n).Good ∧ eval (scaled a n)=eval a*n.repr := by
  induction n with
  | zero => exact ⟨trivial,by simp [scaled,eval]⟩
  | oadd e n r _ ihr =>
    obtain ⟨hk,eq⟩ := plus_spec a _ aok (liftNote_good e ok.fst)
    obtain ⟨rk,req⟩ := ihr ok.snd
    have es : (ω:O)^eval (plus a (liftNote e))=eval a*ω^e.repr := by
      rw [eq,liftNote_eval,opow_add,eps]
    have bound : eval (scaled a r)<(ω:O)^eval (plus a (liftNote e)) := by
      rw [req,es]
      exact (isNormal_mul_right (epsilon_pos eps)).strictMono ok.snd'.repr_lt
    obtain ⟨good,val⟩ := makeNode_spec hk rk n.2 bound
    refine ⟨good,?_⟩
    change eval (makeNode (plus a (liftNote e)) n.val (scaled a r))=eval a*(ONote.oadd e n r).repr
    exact val.trans (by rw [es,req,ONote.repr,mul_add,mul_assoc]; rfl)

def coefficient (n : Level) : NONote := if n.1<noteOmega then n.1+noteOne else n.1

theorem coefficient_value (n : Level) : (coefficient n).repr=multiplier n.ordinal := by
  have eq : n.1<noteOmega ↔ n.ordinal<ω := by
    change n.ordinal<noteOmega.repr ↔ n.ordinal<ω
    rw [noteOmega_value]
  by_cases q : n.1<noteOmega
  · rw [coefficient,if_pos q,multiplier,if_pos (eq.mp q),NONote.repr_add,noteOne_value]
    rfl
  rw [coefficient,if_neg q,multiplier,if_neg (eq.not.mp q)]
  rfl

def extraSite (n : Level) : Code := if n.1=noteTop then .node .zero 1 .zero else .zero

private theorem extraSite_good (n : Level) : (extraSite n).Good := by
  unfold extraSite
  split
  · simp [Code.Good,Code.IsAtom,eval]
  · trivial

theorem extraSite_value (n : Level) : eval (extraSite n)=finalSite n.ordinal := by
  have eq : n.1=noteTop ↔ n.ordinal=polyBoundary := by
    rw [←noteTop_value]
    exact ⟨fun h=>congrArg NONote.repr h,fun h=>Subtype.ext (ONote.repr_inj.mp h)⟩
  by_cases q : n.1=noteTop
  · simp [extraSite,finalSite,q,eq.mp q,eval]
  simp [extraSite,finalSite,q,eq.not.mp q,eval]

def cap : Code→Code
  | .zero=>.zero
  | .atom n i=>plus (plus (scaled (.atom n i) (coefficient n).1) (extraSite n)) (finalExponent i)
  | .node e n r=>if n=1 ∧ r=.zero ∧ e≠.zero then plus (.node e n r) (finalExponent e) else .node e n r

theorem cap_valid {t : Code} (ok : t.Good) : (cap t).Good := by
  cases t with
  | zero => exact trivial
  | atom n i =>
    have start := (scaled_spec ok (family_power n (eval i)) _ (coefficient n).2).1
    have fringe := (plus_spec _ _ start (extraSite_good n)).1
    exact (plus_spec _ _ fringe (finalExponent_good ok.1)).1
  | node e n r =>
    rw [cap]
    split
    · exact (plus_spec _ _ ok (finalExponent_good ok.1)).1
    exact ok

theorem cap_for_index {n : Level} {i : Code} (ok : (Code.atom n i).Good) :
    eval (cap (.atom n i))=capValue n.ordinal (eval i) := by
  have start := scaled_spec ok (family_power n (eval i)) _ (coefficient n).2
  have fringe := plus_spec _ _ start.1 (extraSite_good n)
  have out := plus_spec _ _ fringe.1 (finalExponent_good ok.1)
  rw [cap,out.2,fringe.2,start.2,extraSite_value]
  change eval (.atom n i)*(coefficient n).repr+finalSite n.ordinal+eval (finalExponent i)=capValue n.ordinal (eval i)
  rw [coefficient_value,eval,capValue]
  by_cases z : i=.zero
  · subst i
    simp [finalExponent,eval,family]
  rw [if_neg (eval_pos ok.1 z).ne',finalExponent_eval ok.1 (eval_pos ok.1 z)]
  rfl

theorem cap_non_atom {t : Code} (ok : t.Good) (non : ¬t.IsAtom) :
    eval (cap t)=nonEpsilonCap (eval t) := by
  cases t with
  | atom n i => exact (non trivial).elim
  | zero =>
    change 0=nonEpsilonCap 0
    unfold nonEpsilonCap
    rw [dif_neg (fun ⟨u,_,e⟩=>(opow_ne_zero u omega0_ne_zero) e.symm)]
  | node e n r =>
    have sk := EpsTerm.node_cap_spec (fun x : Fixed=>x.2)
      (e:=skeleton e) (r:=skeleton r) (n:=n) (skeleton_valid ok)
    have decodes : ((skeleton e).node n (skeleton r)).val atomVal=eval (.node e n r) :=
      skeleton_eval (.node e n r)
    rw [decodes] at sk
    rw [cap]
    by_cases h : n=1 ∧ r=.zero ∧ e≠.zero
    · have cond : n=1 ∧ skeleton r=.zero ∧ skeleton e≠.zero :=
        ⟨h.1,(skeleton_zero_iff r).mpr h.2.1,(skeleton_zero_iff e).not.mpr h.2.2⟩
      rw [if_pos cond] at sk
      rw [if_pos h,(plus_spec _ _ ok (finalExponent_good ok.1)).2,sk,
        ←skeleton_finalExponent,skeleton_eval]
    have cond : ¬(n=1 ∧ skeleton r=.zero ∧ skeleton e≠.zero) := fun ⟨n1,r0,en⟩=>
      h ⟨n1,(skeleton_zero_iff r).mp r0,(skeleton_zero_iff e).not.mp en⟩
    rw [if_neg cond] at sk
    rw [if_neg h,sk]

def leCode (x y : Code) : Bool := !less y x
def rowOne (x y : Code) : Bool := leCode x y && leCode y (cap x)
def addBit (x y z : Code) : Bool := decide (plus x y=z)

theorem leCode_eval {x y : Code} (hx : x.Good) (hy : y.Good) :
    leCode x y=true ↔ eval x≤eval y := by
  constructor
  · intro okay
    unfold leCode at okay
    apply le_of_not_gt
    intro gt
    simp [(semantic_lt_and_eq _ _ hy hx).1.mpr gt] at okay
  intro h
  unfold leCode
  cases e : less y x with
  | false => simp
  | true => exact (h.not_gt ((semantic_lt_and_eq _ _ hy hx).1.mp e)).elim

theorem addBit_spec {x y z : Code} (hx : x.Good) (hy : y.Good) (hz : z.Good) :
    addBit x y z=true ↔ eval x+eval y=eval z := by
  rw [addBit,decide_eq_true_eq,←(plus_spec _ _ hx hy).2]
  exact (semantic_lt_and_eq _ _ (plus_spec _ _ hx hy).1 hz).2.symm

theorem rowOne_spec {R : Rows} (hR : presents (·≤1) true R)
    {x y : Code} (hx : x.Good) (hy : y.Good) :
    rowOne x y=true ↔ R 1 (eval x) (eval y) := by
  rw [rowOne,Bool.and_eq_true,leCode_eval hx hy,leCode_eval hy (cap_valid hx)]
  cases x with
  | atom n i =>
    rw [cap_for_index hx]
    exact (exact_row hR n.positive n.upper (atom_index_strict hx) (eval y)).symm
  | zero =>
    rw [cap_non_atom hx (by simp [Code.IsAtom])]
    exact (rowOne_iff_nonEpsilonCap hR (fun h=>(epsilon_iff_atom hx).mp h)).symm
  | node e n r =>
    rw [cap_non_atom hx (by simp [Code.IsAtom])]
    exact (rowOne_iff_nonEpsilonCap hR (fun h=>(epsilon_iff_atom hx).mp h)).symm

/-- Finite windows keep their order and exact interpretation.
This is a semantic coverage theorem, not an oracle for naming
a noncomputably presented ordinal. Executable tests take codes. -/
theorem represent_window (xs : List O) (small : ∀ x∈xs,x<segmentTop) :
    ∃ cs : List Code, List.Forall₂ (fun c x=>c.Good ∧ eval c=x) cs xs := by
  induction xs with
  | nil => exact ⟨[],.nil⟩
  | cons x xs ih =>
    obtain ⟨a,ok,e⟩ := represent_below_top x (small x (by simp))
    obtain ⟨cs,rest⟩ := ih (fun y m=>small y (List.mem_cons_of_mem _ m))
    exact ⟨a::cs,.cons ⟨ok,e⟩ rest⟩

structure SignedBits where
  increasing : List (List Bool)
  adding : List (List (List Bool))
  firstRow : List (List Bool)
  deriving Repr, DecidableEq

/-- Test exactly the chosen finite window, including negative
facts. No enumeration of lower ordinal approximations occurs. -/
def signedWindow (cs : List Code) : Option SignedBits :=
  if cs.all valid then
    some ⟨cs.map (fun x=>cs.map (less x)),
      cs.map (fun x=>cs.map (fun y=>cs.map (addBit x y))),
      cs.map (fun x=>cs.map (rowOne x))⟩
  else none

private theorem getD_map_at {α β : Type} {xs : List α} {i : ℕ}
    (h : i < xs.length) (f : α→β) (z : β) :
    (xs.map f).getD i z=f xs[i] := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using h),List.getElem_map]

theorem signedWindow_order {cs : List Code} {b : SignedBits} (result : signedWindow cs=some b)
    {i j : ℕ} (hi : i < cs.length) (hj : j<cs.length) :
    (b.increasing.getD i [] |>.getD j false)=true ↔ eval cs[i]<eval cs[j] :=
  by
    unfold signedWindow at result
    split at result
    next validAll =>
      obtain rfl := Option.some.inj result
      have all := List.all_eq_true.mp validAll
      have x := (valid_iff cs[i]).mp (all _ (List.getElem_mem hi))
      have y := (valid_iff cs[j]).mp (all _ (List.getElem_mem hj))
      change (((cs.map (fun x=>cs.map (less x))).getD i []).getD j false)=true ↔ _
      rw [getD_map_at hi,getD_map_at hj]
      exact (semantic_lt_and_eq _ _ x y).1
    next => contradiction

theorem signedWindow_first {R : Rows} (hR : presents (·≤1) true R)
    {cs : List Code} {b : SignedBits} (result : signedWindow cs=some b)
    {i j : ℕ} (hi : i < cs.length) (hj : j<cs.length) :
    (b.firstRow.getD i [] |>.getD j false)=true ↔ R 1 (eval cs[i]) (eval cs[j]) := by
  unfold signedWindow at result
  split at result
  next validAll =>
    obtain rfl := Option.some.inj result
    have all := List.all_eq_true.mp validAll
    have x := (valid_iff cs[i]).mp (all _ (List.getElem_mem hi))
    have y := (valid_iff cs[j]).mp (all _ (List.getElem_mem hj))
    change (((cs.map (fun x=>cs.map (rowOne x))).getD i []).getD j false)=true ↔ _
    rw [getD_map_at hi,getD_map_at hj]
    exact rowOne_spec hR x y
  next => contradiction

theorem signedWindow_add {cs : List Code} {b : SignedBits} (result : signedWindow cs=some b)
    {i j k : ℕ} (hi : i < cs.length) (hj : j<cs.length) (hk : k<cs.length) :
    (b.adding.getD i [] |>.getD j [] |>.getD k false)=true ↔
      eval cs[i]+eval cs[j]=eval cs[k] := by
  unfold signedWindow at result
  split at result
  next validAll =>
    obtain rfl := Option.some.inj result
    have all := List.all_eq_true.mp validAll
    have x := (valid_iff cs[i]).mp (all _ (List.getElem_mem hi))
    have y := (valid_iff cs[j]).mp (all _ (List.getElem_mem hj))
    have z := (valid_iff cs[k]).mp (all _ (List.getElem_mem hk))
    change ((((cs.map (fun x=>cs.map (fun y=>cs.map (addBit x y)))).getD i []).getD j []).getD k false)=true ↔ _
    rw [getD_map_at hi,getD_map_at hj,getD_map_at hk]
    exact addBit_spec x y z
  next => contradiction

#print axioms semantic_lt_and_eq
#print axioms valid_iff
#print axioms represent_below_top
#print axioms addBit_spec
#print axioms rowOne_spec
end LogicUnity.CrossRepo.EffectivePolynomialVeblen
