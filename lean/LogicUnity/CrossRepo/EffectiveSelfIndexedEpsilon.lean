import LogicUnity.CrossRepo.EffectiveTransfiniteEpsilon

/-! Self-indexed epsilon normal terms are not bounded to any fixed
syntactic nesting depth. Their natural exact boundary is the least
fixed point of the epsilon enumerator, the second Veblen function
at zero. The skeleton is used only for semantic correctness. -/
namespace LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon
open Ordinal Proofs.Dec8 Proofs.N61 OriginalProblems.Patterns
open scoped Ordinal

private abbrev O := Ordinal.{0}

inductive Code : Type
  | zero
  | eps : Code → Code
  | node : Code → ℕ → Code → Code
  deriving DecidableEq, Repr

noncomputable def eval : Code→O
  | .zero=>0
  | .eps i=>ε_ (eval i)
  | .node e n r=>(ω : O)^eval e*n+eval r

noncomputable def skeleton : Code→EpsTerm O
  | .zero=>.zero
  | .eps i=>.eps (eval i)
  | .node e n r=>.node (skeleton e) n (skeleton r)

theorem skeleton_eval (t : Code) : (skeleton t).val (fun i=>ε_ i)=eval t := by
  induction t with
  | zero => rfl
  | eps i => rfl
  | node e n r ihE ihR => simp [skeleton,EpsTerm.val,eval,ihE,ihR]

def Code.IsAtom : Code→Prop
  | .eps _=>True
  | _=>False

theorem skeleton_atom (t : Code) : (skeleton t).IsAtom ↔ t.IsAtom := by cases t <;> rfl

theorem skeleton_zero_iff (t : Code) : skeleton t=.zero ↔ t=.zero := by
  cases t <;> simp [skeleton]

def Code.Good : Code→Prop
  | .zero=>True
  | .eps i=>Good i
  | .node e n r=>Good e ∧ Good r ∧ 0<n ∧ eval r<ω^eval e ∧ ¬(e.IsAtom ∧ n=1 ∧ r=.zero)

theorem skeleton_valid {t : Code} (valid : t.Good) : (skeleton t).Valid (fun i=>ε_ i) := by
  induction t with
  | zero => exact trivial
  | eps i => exact trivial
  | node e n r ihE ihR =>
    obtain ⟨he,hr,n0,low,not⟩ := valid
    refine ⟨ihE he,ihR hr,n0,?_,?_⟩
    · rwa [skeleton_eval,skeleton_eval]
    rintro ⟨a,eN,eR⟩
    exact not ⟨(skeleton_atom e).mp a,eN,(skeleton_zero_iff r).mp eR⟩

def less : Code→Code→Bool
  | .zero,.zero=>false
  | .zero,_=>true
  | _,.zero=>false
  | .eps i,.eps j=>less i j
  | .node e _ _,.eps i=>less e (.eps i)
  | .eps i,.node e n r=>less (.eps i) e ||
      decide (Code.eps i=e ∧ (1<n ∨ (1=n ∧ r≠.zero)))
  | .node e n r,.node f m s=>less e f ||
      (decide (e=f) && (decide (n<m) || (decide (n=m) && less r s)))
termination_by a b=>sizeOf a+sizeOf b
decreasing_by all_goals simp_wf; all_goals omega

theorem semantic_lt_and_eq (a b : Code) (ha : a.Good) (hb : b.Good) :
    (less a b=true ↔ eval a<eval b) ∧ (eval a=eval b ↔ a=b) := by
  have sem := EpsTerm.compare_valid (isNormal_veblen 1).strictMono
    omega0_opow_epsilon (skeleton a) (skeleton b) (skeleton_valid ha) (skeleton_valid hb)
  rw [skeleton_eval,skeleton_eval] at sem
  have syntax_a_b : skeleton a=skeleton b ↔ a=b := by
    constructor
    · cases a <;> cases b <;> intro eq <;> try simp [skeleton] at eq <;> try rfl
      · rename_i a b
        have h := ((semantic_lt_and_eq a b ha hb).2).mp eq
        exact congrArg Code.eps h
      rename_i a n r b m s
      obtain ⟨e,eqN,f⟩ := eq
      have left : eval a=eval b := by
        rw [←skeleton_eval a,←skeleton_eval b,e]
      have right : eval r=eval s := by
        rw [←skeleton_eval r,←skeleton_eval s,f]
      rw [((semantic_lt_and_eq a b ha.1 hb.1).2).mp left,
        ((semantic_lt_and_eq r s ha.2.1 hb.2.1).2).mp right,eqN]
    exact congrArg skeleton
  refine ⟨?_,sem.2.trans syntax_a_b⟩
  rw [sem.1]
  cases a with
  | zero => cases b <;> simp [less,skeleton,EpsTerm.lt]
  | eps i =>
    cases b with
    | zero => simp [less,skeleton,EpsTerm.lt]
    | eps j =>
      simp only [less,skeleton,EpsTerm.lt]
      exact (semantic_lt_and_eq i j ha hb).1
    | node e n r =>
      have ih := semantic_lt_and_eq (.eps i) e ha hb.1
      have c := EpsTerm.compare_valid (isNormal_veblen 1).strictMono omega0_opow_epsilon
        (skeleton (.eps i)) (skeleton e) (skeleton_valid ha) (skeleton_valid hb.1)
      rw [skeleton_eval,skeleton_eval] at c
      have eEq := ih.2.symm.trans c.2
      have eLt := ih.1.trans c.1
      simp only [less,Bool.or_eq_true,decide_eq_true_eq,eEq,eLt,skeleton,EpsTerm.lt]
      simp only [ne_eq,skeleton_zero_iff]
  | node e n r =>
    cases b with
    | zero => simp [less,skeleton,EpsTerm.lt]
    | eps i =>
      have ih := semantic_lt_and_eq e (.eps i) ha.1 hb
      have c := EpsTerm.compare_valid (isNormal_veblen 1).strictMono omega0_opow_epsilon
        (skeleton e) (skeleton (.eps i)) (skeleton_valid ha.1) (skeleton_valid hb)
      rw [skeleton_eval,skeleton_eval] at c
      simpa only [less,skeleton,EpsTerm.lt] using ih.1.trans c.1
    | node e' n' r' =>
      have ihE := semantic_lt_and_eq e e' ha.1 hb.1
      have ihR := semantic_lt_and_eq r r' ha.2.1 hb.2.1
      have ce := EpsTerm.compare_valid (isNormal_veblen 1).strictMono omega0_opow_epsilon
        (skeleton e) (skeleton e') (skeleton_valid ha.1) (skeleton_valid hb.1)
      have cr := EpsTerm.compare_valid (isNormal_veblen 1).strictMono omega0_opow_epsilon
        (skeleton r) (skeleton r') (skeleton_valid ha.2.1) (skeleton_valid hb.2.1)
      rw [skeleton_eval,skeleton_eval] at ce cr
      have eEq := ihE.2.symm.trans ce.2
      have eLt := ihE.1.trans ce.1
      have rLt := ihR.1.trans cr.1
      simp only [less,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,eEq,eLt,rLt,skeleton,EpsTerm.lt,and_or_left]
termination_by sizeOf a+sizeOf b
decreasing_by all_goals (subst_vars; simp_wf; omega)

def power : Code→Code
  | .eps i=>.eps i
  | t=>.node t 1 .zero

theorem power_spec {t : Code} (ok : t.Good) : (power t).Good ∧ eval (power t)=ω^eval t := by
  cases t with
  | eps i => exact ⟨ok,(omega0_opow_epsilon _).symm⟩
  | zero => simp [power,Code.Good,Code.IsAtom,eval]
  | node e n r =>
    exact ⟨⟨ok,trivial,Nat.one_pos,opow_pos _ omega0_pos,by simp [Code.IsAtom]⟩,by simp [power,eval]⟩

def Code.isAtom : Code→Bool
  | .eps _=>true
  | _=>false

theorem isAtom_iff (t : Code) : t.isAtom=true ↔ t.IsAtom := by
  cases t <;> simp [Code.isAtom,Code.IsAtom]

def valid : Code→Bool
  | .zero=>true
  | .eps i=>valid i
  | .node e n r=>valid e && valid r && decide (0<n) && less r (power e) &&
    !(e.isAtom && decide (n=1 ∧ r=.zero))

theorem valid_iff (t : Code) : valid t=true ↔ t.Good := by
  induction t with
  | zero => simp [valid,Code.Good]
  | eps i ih => exact ih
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
    | eps i => exact ⟨he,by simp [eval,omega0_opow_epsilon]⟩
  next no =>
    refine ⟨⟨he,hr,n0,bound,?_⟩,rfl⟩
    intro yes
    exact no (by simp only [Bool.and_eq_true,isAtom_iff,decide_eq_true_eq];exact yes)

noncomputable def segmentTop : O := veblen 2 0

theorem top_epsilon_fixed : ε_ segmentTop=segmentTop :=
  veblen_veblen_of_lt (o₁:=1) (o₂:=2) (by simp) 0

theorem top_power_fixed : ω^segmentTop=segmentTop := by
  have h := veblen_veblen_of_lt (o₁:=0) (o₂:=2) (by simp) (0 : O)
  rwa [veblen_zero_apply] at h

theorem strict_epsilon_below_top {i : O} (before : i<segmentTop) : i<ε_ i := by
  have weak : i≤ε_ i := right_le_veblen 1 i
  by_contra! stop
  have e : ε_ i=i := le_antisymm stop weak
  have fix : ω^i=i := by
    calc
      ω^i=ω^(ε_ i) := congrArg (fun a : O=>ω^a) e.symm
      _=ε_ i := omega0_opow_epsilon i
      _=i := e
  have inRange : i∈Set.range (veblen (2:O)) := by
    apply (mem_range_veblen (by simp : (2:O)≠0)).mpr
    intro b hb
    have lo : b<ω := hb.trans (by exact_mod_cast natCast_lt_omega0 2)
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp lo
    have h : n<2 := by exact_mod_cast hb
    obtain rfl|rfl : n=0 ∨ n=1 := by omega
    · simpa [veblen_zero] using fix
    · simpa only [Nat.cast_one] using e
  obtain ⟨n,rfl⟩ := inRange
  exact before.not_ge ((isNormal_veblen 2).monotone (zero_le : (0 : O)≤n))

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
  | eps i ih =>
    exact top_epsilon_fixed ▸ (isNormal_veblen 1).strictMono (ih ok)
  | node e n r ihE ihR =>
    have b : ω^eval e<segmentTop := fixed ▸ (isNormal_opow one_lt_omega0).strictMono (ihE ok.1)
    exact closed (mulNatLt b n) (ihR ok.2.1)

theorem represent_below_top (x : O) (small : x<segmentTop) :
    ∃ t : Code,t.Good ∧ eval t=x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases zero : x=0
    · subst x
      exact ⟨.zero,trivial,rfl⟩
    by_cases fp : ω^x=x
    · obtain ⟨k,h⟩ := epsilon_in_range fp
      have b : k<segmentTop := ((right_le_veblen 1 k).trans_lt (h.symm ▸ small))
      have before : k<x := h ▸ strict_epsilon_below_top b
      obtain ⟨t,ok,e⟩ := ih k before b
      exact ⟨.eps t,ok,by rw [eval,e];exact h⟩
    let u := log ω x
    let r := x%ω^u
    have uLt : u<x := by
      apply lt_of_le_of_ne (log_le_self _ _)
      intro e
      exact fp (le_antisymm
        ((congrArg (fun z : O=>ω^z) e).symm.le.trans (opow_log_le_self _ zero))
        (right_le_opow x one_lt_omega0))
    have rLt : r<x := mod_opow_log_lt_self _ zero
    obtain ⟨cu,hu,eu⟩ := ih u uLt (uLt.trans small)
    obtain ⟨cr,hr,er⟩ := ih r rLt (rLt.trans small)
    obtain ⟨n,en⟩ := Ordinal.lt_omega0.mp (div_opow_log_lt x one_lt_omega0)
    have n0 : 0<n := by
      have hold : (0 : O)<x/ω^u := div_opow_log_pos _ zero
      rw [en] at hold
      exact_mod_cast hold
    have low : eval cr<ω^eval cu := by
      rw [eu,er]
      exact Ordinal.mod_lt _ (opow_ne_zero _ omega0_ne_zero)
    obtain ⟨ok,e⟩ := makeNode_spec hu hr n0 low
    refine ⟨_,ok,?_⟩
    rw [e,eu,er,←en]
    exact Ordinal.div_add_mod _ _

#print axioms semantic_lt_and_eq
#print axioms valid_iff
end LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon
