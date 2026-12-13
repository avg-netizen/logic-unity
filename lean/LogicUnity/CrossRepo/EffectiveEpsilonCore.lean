import Proofs.Dec8.IV6EpsilonTermArithmetic
import Proofs.N61.AdditiveEpsilonInitial

/-! An executable, faithful arithmetic and first-row supplier on
the entire initial segment below epsilon_omega. The imported
ordinal theorems justify the code; they are not runtime oracles. -/
namespace LogicUnity.CrossRepo.EffectiveEpsilonCore
open Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open scoped Ordinal

deriving instance DecidableEq for EpsTerm

abbrev Code := EpsTerm ℕ
private abbrev O := Ordinal.{0}

noncomputable def atomVal (n : ℕ) : O := ε_ (n : O)
noncomputable abbrev eval (t : Code) : O := t.val atomVal

theorem mono_atoms : StrictMono atomVal := by
  intro n m h
  exact (isNormal_veblen 1).strictMono (by exact_mod_cast h)

theorem eps_atoms (n : ℕ) : (ω : O)^atomVal n=atomVal n := omega0_opow_epsilon (n : O)

def less : Code → Code → Bool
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

theorem less_iff (t s : Code) : less t s=true ↔ t.lt s := by
  fun_induction less t s <;> simp_all [EpsTerm.lt]

theorem less_eval {t s : Code} (ht : t.Valid atomVal) (hs : s.Valid atomVal) :
    less t s=true ↔ eval t<eval s :=
  (less_iff t s).trans (EpsTerm.compare_valid mono_atoms eps_atoms t s ht hs).1.symm

def power : Code → Code
  | .eps a => .eps a
  | t => .node t 1 .zero

theorem power_spec {t : Code} (h : t.Valid atomVal) :
    (power t).Valid atomVal ∧ eval (power t)=(ω : O)^eval t := by
  cases t with
  | eps a => exact ⟨trivial,(eps_atoms a).symm⟩
  | zero => simp [power,EpsTerm.Valid,EpsTerm.IsAtom,eval,EpsTerm.val]
  | node e n r =>
    refine ⟨⟨h,trivial,Nat.one_pos,opow_pos _ omega0_pos,by simp [EpsTerm.IsAtom]⟩,?_⟩
    simp [power,eval,EpsTerm.val]

def atom : Code → Bool
  | .eps _ => true
  | _ => false

theorem atom_iff (t : Code) : atom t=true ↔ t.IsAtom := by
  cases t <;> simp [atom,EpsTerm.IsAtom]

def valid : Code → Bool
  | .zero => true
  | .eps _ => true
  | .node e n r => valid e && valid r && decide (0<n) && less r (power e) &&
      !(atom e && decide (n=1 ∧ r=.zero))

theorem valid_iff (t : Code) : valid t=true ↔ t.Valid atomVal := by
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
      have cap := (less_eval hr (power_spec he).1).mp lo
      rw [(power_spec he).2] at cap
      exact ⟨he,hr,hn,cap,notAtom⟩
    rintro ⟨he,hr,hn,lo,notAtom⟩
    have k : less r (power e)=true := (less_eval hr (power_spec he).1).mpr
      ((power_spec he).2.symm ▸ lo)
    exact ⟨⟨⟨⟨he,hr⟩,hn⟩,k⟩,notAtom⟩

def makeNode (e : Code) (n : ℕ) (r : Code) : Code :=
  if atom e && decide (n=1 ∧ r=.zero) then e else .node e n r

theorem makeNode_spec {e r : Code} {n : ℕ} (he : e.Valid atomVal) (hr : r.Valid atomVal)
    (n0 : 0<n) (bound : eval r<(ω : O)^eval e) :
    (makeNode e n r).Valid atomVal ∧ eval (makeNode e n r)=(ω : O)^eval e*n+eval r := by
  unfold makeNode
  split
  next yes =>
    simp only [Bool.and_eq_true,atom_iff,decide_eq_true_eq] at yes
    obtain ⟨ae,rfl,rfl⟩ := yes
    have fixed := (EpsTerm.isAtom_iff_epsilon eps_atoms e he).mp ae
    exact ⟨he,by simpa only [Nat.cast_one,mul_one,show eval .zero=0 from rfl,add_zero] using fixed.symm⟩
  next no =>
    refine ⟨⟨he,hr,n0,bound,?_⟩,rfl⟩
    intro yes
    exact no (by simp only [Bool.and_eq_true,atom_iff,decide_eq_true_eq];exact yes)

def plus (x y : Code) : Code :=
  if _ : x=.zero then y else
    if y=.zero then x else if less x.head y.head then y else
      if x.head=y.head then makeNode y.head (x.coeff+y.coeff) y.tail
      else makeNode x.head x.coeff (plus x.tail y)
termination_by x.weight
decreasing_by exact EpsTerm.tail_weight_lt (by assumption)

theorem plus_spec (x y : Code) (hx : x.Valid atomVal) (hy : y.Valid atomVal) :
    (plus x y).Valid atomVal ∧ eval (plus x y)=eval x+eval y := by
  rw [plus]
  split
  next x0 =>
    subst x
    exact ⟨hy,by simp [eval,EpsTerm.val]⟩
  next x0 =>
    split
    next y0 =>
      subst y
      exact ⟨hx,by simp [eval,EpsTerm.val]⟩
    next y0 =>
      have X := EpsTerm.view eps_atoms hx x0
      have Y := EpsTerm.view eps_atoms hy y0
      split
      next lt =>
        have so := X.lt_pow ((less_eval X.head_ok Y.head_ok).mp lt)
        exact ⟨hy,((isPrincipal_add_omega0_opow _ : IsPrincipal (·+·) _).add_eq_right_of_le so Y.pow_le).symm⟩
      next no =>
        split
        next same =>
          have r := makeNode_spec (n:=x.coeff+y.coeff) Y.head_ok Y.tail_ok
            (by have := X.coeff_pos;omega) Y.tail_lt
          refine ⟨r.1,?_⟩
          have h : x.head.val atomVal=y.head.val atomVal := congrArg eval same
          have absorb : x.tail.val atomVal+y.val atomVal=y.val atomVal :=
            (isPrincipal_add_omega0_opow _ : IsPrincipal (·+·) _).add_eq_right_of_le
              (h ▸ X.tail_lt) Y.pow_le
          rw [r.2]
          change (ω : O)^y.head.val atomVal*(x.coeff+y.coeff : ℕ)+y.tail.val atomVal=
            x.val atomVal+y.val atomVal
          rw [X.shape,add_assoc,absorb,Y.shape,h,←add_assoc,Nat.cast_add,mul_add]
        next ne =>
          have yx : eval y.head<eval x.head := by
            by_contra! notLt
            rcases notLt.eq_or_lt with e|lt
            · exact ne ((EpsTerm.compare_valid mono_atoms eps_atoms _ _ X.head_ok Y.head_ok).2.mp e)
            exact no ((less_eval X.head_ok Y.head_ok).mpr lt)
          have small := Y.lt_pow yx
          obtain ⟨vr,er⟩ := plus_spec x.tail y X.tail_ok hy
          have below : eval (plus x.tail y)<ω^eval x.head := by
            rw [er]
            exact (isPrincipal_add_omega0_opow _ : IsPrincipal (·+·) _ ) X.tail_lt small
          obtain ⟨v,e⟩ := makeNode_spec X.head_ok vr X.coeff_pos below
          refine ⟨v,?_⟩
          rw [e,er]
          change _=x.val atomVal+y.val atomVal
          rw [X.shape,add_assoc]
termination_by x.weight
decreasing_by exact EpsTerm.tail_weight_lt (by assumption)

noncomputable def segmentTop : O := ε_ (ω : O)

theorem eval_below_top {t : Code} (ok : t.Valid atomVal) : eval t<segmentTop := by
  have fixed : ω^segmentTop=segmentTop := omega0_opow_epsilon ω
  have positive : 0<segmentTop := epsilon_pos fixed
  have closed : IsPrincipal (·+·) segmentTop := fixed ▸ isPrincipal_add_omega0_opow segmentTop
  have mulNatLt {x : O} (xlt : x<segmentTop) (n : ℕ) : x*n<segmentTop := by
    induction n with
    | zero => simpa only [Nat.cast_zero,mul_zero] using positive
    | succ n ih =>
      rw [Nat.cast_succ,mul_add,mul_one]
      exact closed ih xlt
  induction t with
  | zero => exact positive
  | eps k =>
    exact (isNormal_veblen 1).strictMono (natCast_lt_omega0 k)
  | node e n r ihE ihR =>
    have ex : ω^eval e<segmentTop := fixed ▸ (isNormal_opow one_lt_omega0).strictMono (ihE ok.1)
    exact closed (mulNatLt ex n) (ihR ok.2.1)

/-- This is coverage of the entire initial segment, not a finite
check of a selected set of codes. -/
theorem represent_below_top (x : O) (small : x<segmentTop) :
    ∃ t : Code, t.Valid atomVal ∧ eval t=x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases zero : x=0
    · subst x
      exact ⟨.zero,trivial,rfl⟩
    by_cases fixed : ω^x=x
    · obtain ⟨k,hk⟩ := epsilon_in_range fixed
      have below : k<(ω : O) := (isNormal_veblen 1).strictMono.lt_iff_lt.mp (hk.symm ▸ small)
      obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp below
      exact ⟨.eps n,trivial,hk⟩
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
    have below : eval cr<ω^eval cu := by
      rw [eu,er]
      exact Ordinal.mod_lt _ (opow_ne_zero _ omega0_ne_zero)
    obtain ⟨ok,e⟩ := makeNode_spec hcu hcr pos below
    refine ⟨_,ok,?_⟩
    rw [e,eu,er,←en]
    exact Ordinal.div_add_mod _ _

def finalExponent : Code → Code
  | .zero => .zero
  | .eps i => .eps i
  | .node e _ r => if r=.zero then e else finalExponent r

theorem finalExponent_eq (t : Code) : finalExponent t=t.trailingCode := by
  induction t with
  | zero => rfl
  | eps i => rfl
  | node e n r _ ih => simp [finalExponent,EpsTerm.trailingCode,ih]

def cap : Code → Code
  | .eps a => plus (.eps a) (.eps a)
  | .zero => .zero
  | .node e n r =>
    if n=1 ∧ r=.zero ∧ e≠.zero then plus (.node e n r) (finalExponent e) else .node e n r

theorem cap_valid {t : Code} (ok : t.Valid atomVal) : (cap t).Valid atomVal := by
  cases t with
  | zero => exact trivial
  | eps i => exact (plus_spec _ _ ok ok).1
  | node e n r =>
    rw [cap]
    split
    next epos =>
      have tailCert := EpsTerm.trailingCode_spec eps_atoms e ok.1
        (EpsTerm.val_pos_of_ne_zero eps_atoms ok.1 epos.2.2)
      exact (plus_spec _ _ ok ((finalExponent_eq e).symm ▸ tailCert.1)).1
    exact ok

theorem cap_non_atom {t : Code} (ok : t.Valid atomVal) (non : ¬t.IsAtom) :
    eval (cap t)=nonEpsilonCap (eval t) := by
  cases t with
  | eps i => exact (non trivial).elim
  | zero =>
    change 0=nonEpsilonCap 0
    unfold nonEpsilonCap
    rw [dif_neg (fun ⟨u,_,e⟩=>(opow_ne_zero u omega0_ne_zero) e.symm)]
  | node e n r =>
    change eval (cap (EpsTerm.node e n r)) = nonEpsilonCap ((EpsTerm.node e n r).val atomVal)
    rw [EpsTerm.node_cap_spec eps_atoms ok,cap]
    split
    next h =>
      have tailCert := EpsTerm.trailingCode_spec eps_atoms e ok.1
        (EpsTerm.val_pos_of_ne_zero eps_atoms ok.1 h.2.2)
      rw [(plus_spec _ _ ok ((finalExponent_eq e).symm ▸ tailCert.1)).2,finalExponent_eq]
    rfl

def leCode (x y : Code) : Bool := !less y x
def rowOne (x y : Code) : Bool := leCode x y && leCode y (cap x)
def addBit (x y z : Code) : Bool := decide (plus x y=z)

theorem leCode_eval {x y : Code} (hx : x.Valid atomVal) (hy : y.Valid atomVal) :
    leCode x y=true ↔ eval x≤eval y := by
  constructor
  · intro okay
    unfold leCode at okay
    apply le_of_not_gt
    intro gt
    simp [(less_eval hy hx).mpr gt] at okay
  intro h
  unfold leCode
  cases e : less y x with
  | false => simp
  | true => exact (h.not_gt ((less_eval hy hx).mp e)).elim

theorem rowOne_spec {R : Rows} (hR : presents (·≤1) true R)
    {x y : Code} (hx : x.Valid atomVal) (hy : y.Valid atomVal) :
    rowOne x y=true ↔ R 1 (eval x) (eval y) := by
  rw [rowOne,Bool.and_eq_true,leCode_eval hx hy,leCode_eval hy (cap_valid hx)]
  cases x with
  | eps n =>
    let a := atomVal n
    have reach : R 1 a (a+a) := (rowOne_double_iff hR (epsilon_pos (eps_atoms n))).mpr (eps_atoms n)
    have capEq : eval (cap (.eps n))=a+a := (plus_spec _ _ hx hx).2
    rw [capEq]
    change a≤eval y ∧ eval y≤a+a ↔ R 1 a (eval y)
    constructor
    · exact fun h=>rowOne_between hR le_rfl h.1 h.2 reach
    intro h
    refine ⟨presented_row_le hR le_rfl h,?_⟩
    by_contra! over
    exact (not_epsilon_cofinal_below_firstEpsilonLimit (epsilon_pos (eps_atoms n)) (eval_below_top hx))
      (rowOne_beyond_double_gives_epsilon_cofinal hR (epsilon_pos (eps_atoms n)) over h)
  | zero =>
    rw [cap_non_atom hx (by simp [EpsTerm.IsAtom])]
    exact (rowOne_iff_nonEpsilonCap hR
      (fun h=>(show ¬(.zero : Code).IsAtom from by simp [EpsTerm.IsAtom])
        ((EpsTerm.isAtom_iff_epsilon eps_atoms _ hx).mpr h))).symm
  | node e n r =>
    rw [cap_non_atom hx (by simp [EpsTerm.IsAtom])]
    exact (rowOne_iff_nonEpsilonCap hR
      (fun h=>(show ¬(EpsTerm.node e n r : Code).IsAtom from by simp [EpsTerm.IsAtom])
        ((EpsTerm.isAtom_iff_epsilon eps_atoms _ hx).mpr h))).symm

theorem addBit_spec {x y z : Code} (hx : x.Valid atomVal) (hy : y.Valid atomVal) (hz : z.Valid atomVal) :
    addBit x y z=true ↔ eval x+eval y=eval z := by
  rw [addBit,decide_eq_true_eq,←(plus_spec _ _ hx hy).2]
  exact (EpsTerm.compare_valid mono_atoms eps_atoms _ _ (plus_spec _ _ hx hy).1 hz).2.symm

/-- The growth knob is an expression budget, not a bound on the
ordinal alphabet. Every valid code appears at some finite stage. -/
def syntaxPool : ℕ → List Code
  | 0=>[.zero]
  | n+1=> let P := syntaxPool n
    P++[.eps n]++P.flatMap (fun e=>(List.range (n+1)).flatMap
      (fun k=>P.map (fun r=>.node e (k+1) r)))

def window (n : ℕ) : List Code := (syntaxPool n).filter valid

theorem mem_window {n : ℕ} {t : Code} :
    t∈window n ↔ t∈syntaxPool n ∧ t.Valid atomVal := by rw [window,List.mem_filter,valid_iff]

theorem syntax_mono {n m : ℕ} (h : n≤m) : syntaxPool n⊆syntaxPool m := by
  induction m generalizing n with
  | zero =>
    have e : n=0 := by omega
    subst n
    exact fun _ e=>e
  | succ m ih =>
    rcases h.eq_or_lt with rfl|lt
    · exact fun _ e=>e
    intro t mt
    rw [syntaxPool]
    exact List.mem_append_left _ (List.mem_append_left _ (ih (by omega) mt))

theorem eventual_code (t : Code) (h : t.Valid atomVal) : ∃ n,t∈window n := by
  have enumerate : ∃ n,t∈syntaxPool n := by
    induction t with
    | zero => exact ⟨0,by simp [syntaxPool]⟩
    | eps a => exact ⟨a+1,by rw [syntaxPool];exact List.mem_append_left _ (List.mem_append_right _ (by simp))⟩
    | node e k r ihE ihR =>
      obtain ⟨i,mi⟩ := ihE h.1
      obtain ⟨j,mj⟩ := ihR h.2.1
      let n := max i (max j k)
      have ei : e∈syntaxPool n := syntax_mono (by unfold n;omega) mi
      have ri : r∈syntaxPool n := syntax_mono (by unfold n;omega) mj
      have kpos := h.2.2.1
      refine ⟨n+1,?_⟩
      rw [syntaxPool]
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      have kn : k≤n := by unfold n;omega
      refine ⟨e,ei,List.mem_flatMap.mpr ⟨k-1,List.mem_range.mpr (by omega),?_⟩⟩
      exact List.mem_map.mpr ⟨r,ri,congrArg (fun c=>EpsTerm.node e c r) (by omega)⟩
  obtain ⟨n,m⟩ := enumerate
  exact ⟨n,mem_window.mpr ⟨m,h⟩⟩

theorem window_covers (a : O) (small : a<segmentTop) :
    ∃ t n, (∀ m≥n,t∈window m) ∧ eval t=a := by
  obtain ⟨t,ok,e⟩ := represent_below_top a small
  obtain ⟨n,mt⟩ := eventual_code t ok
  exact ⟨t,n,fun m mn=>mem_window.mpr ⟨syntax_mono mn (mem_window.mp mt).1,ok⟩,e⟩

/-- Every finite signed additive diagram in the segment is supplied
by a finite window, and all its positive and negative answers are
permanent and correct in every later window. -/
theorem eventual_signed_diagram {R : Rows} (hR : presents (·≤1) true R)
    {k : ℕ} (a : Fin k→O) (inside : ∀ i,a i<segmentTop) :
    ∃ (n : ℕ) (t : Fin k→Code),
      (∀ m≥n,∀ i,t i∈window m) ∧ (∀ i,eval (t i)=a i) ∧
      (∀ i j,leCode (t i) (t j)=true ↔ a i≤a j) ∧
      (∀ i j,rowOne (t i) (t j)=true ↔ R 1 (a i) (a j)) ∧
      (∀ i j l,addBit (t i) (t j) (t l)=true ↔ a i+a j=a l) := by
  choose t width giv eq using fun i=>window_covers (a i) (inside i)
  let n := Finset.univ.sup width
  have all (m : ℕ) (h : n≤m) (i : Fin k) : t i∈window m :=
    giv i m ((Finset.le_sup (Finset.mem_univ i)).trans h)
  have ok (i : Fin k) : (t i).Valid atomVal := (mem_window.mp (all n le_rfl i)).2
  refine ⟨n,t,all,eq,?_,?_,?_⟩
  · intro i j
    exact (leCode_eval (ok i) (ok j)).trans (by rw [eq,eq])
  · intro i j
    exact (rowOne_spec hR (ok i) (ok j)).trans (by rw [eq,eq])
  intro i j l
  exact (addBit_spec (ok i) (ok j) (ok l)).trans (by rw [eq,eq,eq])

#print axioms eventual_signed_diagram
#print axioms rowOne_spec
#print axioms addBit_spec
#print axioms window_covers
#print axioms represent_below_top
#print axioms cap_non_atom
#print axioms plus_spec
#print axioms less_eval
#print axioms valid_iff
end LogicUnity.CrossRepo.EffectiveEpsilonCore
