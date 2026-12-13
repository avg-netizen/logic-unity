import LogicUnity.CrossRepo.EffectiveIndexedCaps

/-! The effective epsilon-Cantor arithmetic depends only on an
ordered, decidable alphabet. Semantic atom values are used in
proofs, never by the term checker, comparison or addition. -/
namespace LogicUnity.CrossRepo.EpsilonAlphabet
open Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open scoped Ordinal

private abbrev O := Ordinal.{0}
abbrev Term (ι : Type) := EpsTerm ι
variable {ι : Type} [LinearOrder ι] {atomVal : ι→O}
variable (mono_atoms : StrictMono atomVal) (eps_atoms : ∀ i,(ω : O)^atomVal i=atomVal i)
local notation "ev" => EpsTerm.val atomVal

def less : Term ι → Term ι → Bool
  | .zero,.zero => false
  | .zero,_ => true
  | _,.zero => false
  | .eps a,.eps b => decide (a<b)
  | .node e _ _,.eps a => less e (.eps a)
  | .eps a,.node e n r => less (.eps a) e ||
      decide (EpsTerm.eps a=e ∧ (1<n ∨ (1=n ∧ r≠.zero)))
  | .node e m r,.node f n s => less e f ||
      (decide (e=f) && (decide (m<n) || (decide (m=n) && less r s)))
termination_by a b => sizeOf a+sizeOf b
decreasing_by all_goals simp_wf; all_goals omega

theorem less_iff (t s : Term ι) : less t s=true ↔ t.lt s := by
  fun_induction less t s <;> simp_all [EpsTerm.lt]

include mono_atoms eps_atoms in
theorem less_eval {t s : Term ι} (ht : t.Valid atomVal) (hs : s.Valid atomVal) :
    less t s=true ↔ ev t<ev s :=
  (less_iff t s).trans (EpsTerm.compare_valid mono_atoms eps_atoms t s ht hs).1.symm

def power : Term ι → Term ι
  | .eps a => .eps a
  | t => .node t 1 .zero

include eps_atoms in
omit [LinearOrder ι] in
theorem power_spec {t : Term ι} (h : t.Valid atomVal) :
    (power t).Valid atomVal ∧ ev (power t)=(ω : O)^ev t := by
  cases t with
  | eps a => exact ⟨trivial,(eps_atoms a).symm⟩
  | zero => simp [power,EpsTerm.Valid,EpsTerm.IsAtom,EpsTerm.val]
  | node e n r =>
    refine ⟨⟨h,trivial,Nat.one_pos,opow_pos _ omega0_pos,by simp [EpsTerm.IsAtom]⟩,?_⟩
    simp [power,EpsTerm.val]

def atom : Term ι → Bool
  | .eps _ => true
  | _ => false

omit [LinearOrder ι] in
theorem atom_iff (t : Term ι) : atom t=true ↔ t.IsAtom := by
  cases t <;> simp [atom,EpsTerm.IsAtom]

def valid : Term ι → Bool
  | .zero => true
  | .eps _ => true
  | .node e n r => valid e && valid r && decide (0<n) && less r (power e) &&
      !(atom e && decide (n=1 ∧ r=.zero))

include mono_atoms eps_atoms in
theorem valid_iff (t : Term ι) : valid t=true ↔ t.Valid atomVal := by
  induction t with
  | zero => simp [valid,EpsTerm.Valid]
  | eps a => simp [valid,EpsTerm.Valid]
  | node e n r ihE ihR =>
    have eq : (atom e && decide (n=1 ∧ r=.zero))=true ↔ e.IsAtom ∧ n=1 ∧ r=.zero := by
      simp only [Bool.and_eq_true,atom_iff,decide_eq_true_eq]
    have neg : (atom e && decide (n=1 ∧ r=.zero))=false ↔ ¬(e.IsAtom ∧ n=1 ∧ r=.zero) :=
      Bool.eq_false_iff.trans eq.not
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',neg,ihE,ihR,EpsTerm.Valid]
    constructor
    · rintro ⟨⟨⟨⟨he,hr⟩,hn⟩,lo⟩,notAtom⟩
      have cap := (less_eval mono_atoms eps_atoms hr (power_spec eps_atoms he).1).mp lo
      rw [(power_spec eps_atoms he).2] at cap
      exact ⟨he,hr,hn,cap,notAtom⟩
    rintro ⟨he,hr,hn,lo,notAtom⟩
    have k : less r (power e)=true := (less_eval mono_atoms eps_atoms hr (power_spec eps_atoms he).1).mpr
      ((power_spec eps_atoms he).2.symm ▸ lo)
    exact ⟨⟨⟨⟨he,hr⟩,hn⟩,k⟩,notAtom⟩

def makeNode (e : Term ι) (n : ℕ) (r : Term ι) : Term ι :=
  if atom e && decide (n=1 ∧ r=.zero) then e else .node e n r

include eps_atoms in
theorem makeNode_spec {e r : Term ι} {n : ℕ} (he : e.Valid atomVal) (hr : r.Valid atomVal)
    (n0 : 0<n) (bound : ev r<(ω : O)^ev e) :
    (makeNode e n r).Valid atomVal ∧ ev (makeNode e n r)=(ω : O)^ev e*n+ev r := by
  unfold makeNode
  split
  next yes =>
    simp only [Bool.and_eq_true,atom_iff,decide_eq_true_eq] at yes
    obtain ⟨ae,rfl,rfl⟩ := yes
    have fixed := (EpsTerm.isAtom_iff_epsilon eps_atoms e he).mp ae
    exact ⟨he,by simpa only [Nat.cast_one,mul_one,show ev .zero=0 from rfl,add_zero] using fixed.symm⟩
  next no =>
    refine ⟨⟨he,hr,n0,bound,?_⟩,rfl⟩
    intro yes
    exact no (by simp only [Bool.and_eq_true,atom_iff,decide_eq_true_eq];exact yes)

def plus (x y : Term ι) : Term ι :=
  if _ : x=.zero then y else
    if y=.zero then x else if less x.head y.head then y else
      if x.head=y.head then makeNode y.head (x.coeff+y.coeff) y.tail
      else makeNode x.head x.coeff (plus x.tail y)
termination_by x.weight
decreasing_by exact EpsTerm.tail_weight_lt (by assumption)

include mono_atoms eps_atoms in
theorem plus_spec (x y : Term ι) (hx : x.Valid atomVal) (hy : y.Valid atomVal) :
    (plus x y).Valid atomVal ∧ ev (plus x y)=ev x+ev y := by
  rw [plus]
  split
  next x0 =>
    subst x
    exact ⟨hy,by simp [EpsTerm.val]⟩
  next x0 =>
    split
    next y0 =>
      subst y
      exact ⟨hx,by simp [EpsTerm.val]⟩
    next y0 =>
      have X := EpsTerm.view eps_atoms hx x0
      have Y := EpsTerm.view eps_atoms hy y0
      split
      next lt =>
        have so := X.lt_pow ((less_eval mono_atoms eps_atoms X.head_ok Y.head_ok).mp lt)
        exact ⟨hy,((isPrincipal_add_omega0_opow _ : IsPrincipal (·+·) _).add_eq_right_of_le so Y.pow_le).symm⟩
      next no =>
        split
        next same =>
          have r := makeNode_spec eps_atoms (n:=x.coeff+y.coeff) Y.head_ok Y.tail_ok
            (by have := X.coeff_pos;omega) Y.tail_lt
          refine ⟨r.1,?_⟩
          have h : x.head.val atomVal=y.head.val atomVal := congrArg (fun t : EpsTerm ι=>t.val atomVal) same
          have absorb : x.tail.val atomVal+y.val atomVal=y.val atomVal :=
            (isPrincipal_add_omega0_opow _ : IsPrincipal (·+·) _).add_eq_right_of_le
              (h ▸ X.tail_lt) Y.pow_le
          rw [r.2]
          change (ω : O)^y.head.val atomVal*(x.coeff+y.coeff : ℕ)+y.tail.val atomVal=
            x.val atomVal+y.val atomVal
          rw [X.shape,add_assoc,absorb,Y.shape,h,←add_assoc,Nat.cast_add,mul_add]
        next ne =>
          have yx : ev y.head<ev x.head := by
            by_contra! notLt
            rcases notLt.eq_or_lt with e|lt
            · exact ne ((EpsTerm.compare_valid mono_atoms eps_atoms _ _ X.head_ok Y.head_ok).2.mp e)
            exact no ((less_eval mono_atoms eps_atoms X.head_ok Y.head_ok).mpr lt)
          have small := Y.lt_pow yx
          obtain ⟨vr,er⟩ := plus_spec x.tail y X.tail_ok hy
          have below : ev (plus x.tail y)<ω^ev x.head := by
            rw [er]
            exact (isPrincipal_add_omega0_opow _ : IsPrincipal (·+·) _ ) X.tail_lt small
          obtain ⟨v,e⟩ := makeNode_spec eps_atoms X.head_ok vr X.coeff_pos below
          refine ⟨v,?_⟩
          rw [e,er]
          rw [X.shape,add_assoc]
termination_by x.weight
decreasing_by exact EpsTerm.tail_weight_lt (by assumption)

def finalExponent : Term ι → Term ι
  | .zero => .zero
  | .eps i => .eps i
  | .node e _ r => if r=.zero then e else finalExponent r

theorem finalExponent_eq (t : Term ι) : finalExponent t=t.trailingCode := by
  induction t with
  | zero => rfl
  | eps i => rfl
  | node e n r _ ih => simp [finalExponent,EpsTerm.trailingCode,ih]


def leCode (x y : Term ι) : Bool := !less y x
def addBit (x y z : Term ι) : Bool := decide (plus x y=z)

include mono_atoms eps_atoms in
theorem leCode_eval {x y : Term ι} (hx : x.Valid atomVal) (hy : y.Valid atomVal) :
    leCode x y=true ↔ ev x≤ev y := by
  constructor
  · intro okay
    unfold leCode at okay
    apply le_of_not_gt
    intro gt
    simp [(less_eval mono_atoms eps_atoms hy hx).mpr gt] at okay
  intro h
  unfold leCode
  cases e : less y x with
  | false => simp
  | true => exact (h.not_gt ((less_eval mono_atoms eps_atoms hy hx).mp e)).elim

include mono_atoms eps_atoms in
theorem addBit_eval {x y z : Term ι} (hx : x.Valid atomVal) (hy : y.Valid atomVal) (hz : z.Valid atomVal) :
    addBit x y z=true ↔ ev x+ev y=ev z := by
  rw [addBit,decide_eq_true_eq,←(plus_spec mono_atoms eps_atoms _ _ hx hy).2]
  exact (EpsTerm.compare_valid mono_atoms eps_atoms _ _ (plus_spec mono_atoms eps_atoms _ _ hx hy).1 hz).2.symm

include eps_atoms in
theorem represent_from_atoms (top : O) (x : O) (small : x<top)
    (atoms : ∀ y<top,(ω : O)^y=y → ∃ a,atomVal a=y) :
    ∃ t : Term ι,t.Valid atomVal ∧ ev t=x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases zero : x=0
    · subst x
      exact ⟨.zero,trivial,rfl⟩
    by_cases fixed : ω^x=x
    · obtain ⟨n,h⟩ := atoms x small fixed
      exact ⟨.eps n,trivial,h⟩
    let u := log ω x
    let r := x % ω^u
    have lessU : u<x := by
      apply lt_of_le_of_ne (log_le_self _ _)
      intro e
      exact fixed (le_antisymm
        ((congrArg (fun z : O=>ω^z) e).symm.le.trans (opow_log_le_self _ zero))
        (right_le_opow x one_lt_omega0))
    have lessR : r<x := mod_opow_log_lt_self _ zero
    obtain ⟨cu,hcu,eu⟩ := ih u lessU (lessU.trans small)
    obtain ⟨cr,hcr,er⟩ := ih r lessR (lessR.trans small)
    obtain ⟨n,en⟩ := Ordinal.lt_omega0.mp (div_opow_log_lt x one_lt_omega0)
    have pos : 0<n := by
      have h : (0 : O)<x/ω^u := div_opow_log_pos _ zero
      rw [en] at h
      exact_mod_cast h
    have below : ev cr<ω^ev cu := by
      rw [eu,er]
      exact Ordinal.mod_lt _ (opow_ne_zero _ omega0_ne_zero)
    obtain ⟨ok,e⟩ := makeNode_spec eps_atoms hcu hcr pos below
    refine ⟨_,ok,?_⟩
    rw [e,eu,er,←en]
    exact Ordinal.div_add_mod _ _

omit [LinearOrder ι] in
theorem eval_below_fixed {top : O} (fixed : ω^top=top)
    (atomBelow : ∀ a,atomVal a<top) {t : Term ι} (ok : t.Valid atomVal) : ev t<top := by
  have positive : 0<top := epsilon_pos fixed
  have closed : IsPrincipal (·+·) top := fixed ▸ isPrincipal_add_omega0_opow top
  have mulNatLt {x : O} (xlt : x<top) (n : ℕ) : x*n<top := by
    induction n with
    | zero => simpa only [Nat.cast_zero,mul_zero] using positive
    | succ n ih =>
      rw [Nat.cast_succ,mul_add,mul_one]
      exact closed ih xlt
  induction t with
  | zero => exact positive
  | eps k => exact atomBelow k
  | node e n r ihE ihR =>
    have ex : ω^ev e<top := fixed ▸ (isNormal_opow one_lt_omega0).strictMono (ihE ok.1)
    exact closed (mulNatLt ex n) (ihR ok.2.1)

#print axioms plus_spec
#print axioms represent_from_atoms
end LogicUnity.CrossRepo.EpsilonAlphabet
