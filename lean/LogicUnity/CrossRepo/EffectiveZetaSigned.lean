import LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon

/-! Signed additive diagrams throughout the least epsilon fixed-point
segment. Indices can themselves contain epsilon indices at arbitrary
finite depth. The first-row decision is exact at transfinite atoms
and ordinary Cantor terms. -/
namespace LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon
open Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open scoped Ordinal
private abbrev O := Ordinal.{0}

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
  | .eps _=>1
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
  | eps a =>
    refine ⟨ok,trivial,Nat.one_pos,opow_pos _ omega0_pos,?_⟩
    simp [eval,Code.head,Code.coeff,Code.tail,omega0_opow_epsilon]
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
  | .eps i=>.eps i
  | .node e _ r=>if r=.zero then e else finalExponent r

theorem finalExponent_good {t : Code} (ok : t.Good) : (finalExponent t).Good := by
  induction t with
  | zero => exact trivial
  | eps i => exact ok
  | node e n r _ ih =>
    rw [finalExponent]
    split
    · exact ok.1
    exact ih ok.2.1

theorem skeleton_finalExponent (t : Code) : skeleton (finalExponent t)=(skeleton t).trailingCode := by
  induction t with
  | zero => rfl
  | eps i => rfl
  | node e n r _ ih =>
    by_cases z : r=.zero <;> simp [finalExponent,skeleton,EpsTerm.trailingCode,skeleton_zero_iff,z,ih]

theorem finalExponent_eval {t : Code} (ok : t.Good) (pos : 0<eval t) :
    eval (finalExponent t)=trailingPower (eval t) := by
  rw [←skeleton_eval (finalExponent t),skeleton_finalExponent,
    (EpsTerm.trailingCode_spec omega0_opow_epsilon (skeleton t) (skeleton_valid ok)
      (by rwa [skeleton_eval])).2,skeleton_eval]

def cap : Code→Code
  | .zero=>.zero
  | .eps i=>plus (plus (.eps i) (.eps i)) (finalExponent i)
  | .node e n r=>if n=1 ∧ r=.zero ∧ e≠.zero then plus (.node e n r) (finalExponent e) else .node e n r

theorem cap_valid {t : Code} (ok : t.Good) : (cap t).Good := by
  cases t with
  | zero => exact trivial
  | eps i => exact (plus_spec _ _ (plus_spec _ _ ok ok).1 (finalExponent_good (t:=i) ok)).1
  | node e n r =>
    rw [cap]
    split
    · exact (plus_spec _ _ ok (finalExponent_good ok.1)).1
    exact ok

theorem cap_for_index {i : Code} (ok : i.Good) :
    eval (cap (.eps i))=EffectiveIndexedCaps.indexedCap (eval i) := by
  have a : (Code.eps i).Good := ok
  have twice := plus_spec (.eps i) (.eps i) a a
  rw [cap,(plus_spec _ _ twice.1 (finalExponent_good ok)).2,twice.2,
    EffectiveIndexedCaps.indexedCap]
  by_cases z : i=.zero
  · subst i
    change ε_ (0:O)+ε_ (0:O)+0=_
    simp [eval]
  have nonzero : eval i≠0 := (eval_pos ok z).ne'
  rw [if_neg nonzero,finalExponent_eval ok (eval_pos ok z)]
  rfl

theorem epsilon_iff_atom {t : Code} (ok : t.Good) : ω^eval t=eval t ↔ t.IsAtom := by
  rw [←skeleton_eval t,←skeleton_atom]
  exact (EpsTerm.isAtom_iff_epsilon omega0_opow_epsilon _ (skeleton_valid ok)).symm

theorem cap_non_atom {t : Code} (ok : t.Good) (non : ¬t.IsAtom) :
    eval (cap t)=nonEpsilonCap (eval t) := by
  cases t with
  | eps i => exact (non trivial).elim
  | zero =>
    change 0=nonEpsilonCap 0
    unfold nonEpsilonCap
    rw [dif_neg (fun ⟨u,_,e⟩=>(opow_ne_zero u omega0_ne_zero) e.symm)]
  | node e n r =>
    have sk := EpsTerm.node_cap_spec omega0_opow_epsilon
      (e:=skeleton e) (r:=skeleton r) (n:=n) (skeleton_valid ok)
    have decodes : ((skeleton e).node n (skeleton r)).val (fun i=>ε_ i)=eval (.node e n r) :=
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
  | eps i =>
    rw [cap_for_index (i:=i) hx]
    apply (EffectiveIndexedCaps.exact_epsilon_index_cap hR (eval i) (eval y) ?_ ?_).symm
    · have level : (2:O)≤PureCut := (show (2:O)≤ω by exact (natCast_lt_omega0 2).le).trans
        (right_le_opow _ one_lt_omega0)
      have top : segmentTop≤veblen PureCut 0 := veblen_left_monotone _ level
      exact ((eval_below_top hx).trans_le top).le
    intro nonzero
    exact (trailingPower_le (pos_of_ne_zero nonzero)).trans_lt (strict_epsilon_below_top (eval_below_top hx))
  | zero =>
    rw [cap_non_atom hx (by simp [Code.IsAtom])]
    exact (rowOne_iff_nonEpsilonCap hR (fun h=>(epsilon_iff_atom hx).mp h)).symm
  | node e n r =>
    rw [cap_non_atom hx (by simp [Code.IsAtom])]
    exact (rowOne_iff_nonEpsilonCap hR (fun h=>(epsilon_iff_atom hx).mp h)).symm

def syntaxPool : ℕ → List Code
  | 0=>[.zero]
  | n+1=> let P := syntaxPool n
    P++P.map Code.eps++P.flatMap (fun e=>(List.range (n+1)).flatMap
      (fun k=>P.map (fun r=>.node e (k+1) r)))

def window (n : ℕ) : List Code := (syntaxPool n).filter valid

theorem mem_window {n : ℕ} {t : Code} :
    t∈window n ↔ t∈syntaxPool n ∧ t.Good := by
  rw [window,List.mem_filter,valid_iff]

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

theorem eventual_code (t : Code) (h : t.Good) : ∃ n,t∈window n := by
  have enumerate : ∃ n,t∈syntaxPool n := by
    induction t with
    | zero => exact ⟨0,by simp [syntaxPool]⟩
    | eps a ih =>
      obtain ⟨n,m⟩ := ih h
      refine ⟨n+1,?_⟩
      rw [syntaxPool]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))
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
      exact List.mem_map.mpr ⟨r,ri,congrArg (fun c=>Code.node e c r) (by omega)⟩
  obtain ⟨n,m⟩ := enumerate
  exact ⟨n,mem_window.mpr ⟨m,h⟩⟩

theorem window_covers (a : O) (small : a<segmentTop) :
    ∃ t n, (∀ m≥n,t∈window m) ∧ eval t=a := by
  obtain ⟨t,ok,e⟩ := represent_below_top a small
  obtain ⟨n,mt⟩ := eventual_code t ok
  exact ⟨t,n,fun m mn=>mem_window.mpr ⟨syntax_mono mn (mem_window.mp mt).1,ok⟩,e⟩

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
  have ok (i : Fin k) : (t i).Good := (mem_window.mp (all n le_rfl i)).2
  refine ⟨n,t,all,eq,?_,?_,?_⟩
  · intro i j
    exact (leCode_eval (ok i) (ok j)).trans (by rw [eq,eq])
  · intro i j
    exact (rowOne_spec hR (ok i) (ok j)).trans (by rw [eq,eq])
  intro i j l
  exact (addBit_spec (ok i) (ok j) (ok l)).trans (by rw [eq,eq,eq])

/-- Exact window membership can be checked without generating the
ambient list of all terms. Only the supplied syntax is traversed. -/
def birth : Code→ℕ
  | .zero=>0
  | .eps i=>birth i+1
  | .node e n r=>max n (max (birth e+1) (birth r+1))

theorem mem_syntaxPool_exact {n : ℕ} {t : Code} (ok : t.Good) :
    t∈syntaxPool n ↔ birth t≤n := by
  induction n generalizing t with
  | zero =>
    cases t with
    | zero => simp [syntaxPool,birth]
    | eps i => simp [syntaxPool,birth]
    | node e k r =>
      have hp := ok.2.2.1
      simp [syntaxPool,birth,hp.ne']
  | succ n ih =>
    cases t with
    | zero => exact iff_of_true (syntax_mono (Nat.zero_le _) (by simp [syntaxPool])) (by simp [birth])
    | eps i =>
      have arg : i.Good := ok
      simp only [syntaxPool,List.mem_append,List.mem_map,List.mem_flatMap,Code.eps.injEq,
        birth]
      have no : ¬(∃ e∈syntaxPool n,∃ k∈List.range (n+1),∃ r∈syntaxPool n,Code.node e (k+1) r=Code.eps i) := by
        rintro ⟨e,_,k,_,r,_,eq⟩
        contradiction
      rw [or_iff_left no]
      constructor
      · rintro (early|⟨j,m,rfl⟩)
        · have h := (ih ok).mp early
          simp only [birth] at h
          omega
        exact Nat.add_le_add_right ((ih arg).mp m) 1
      intro enough
      exact .inr ⟨i,(ih arg).mpr (by omega),rfl⟩
    | node e k r =>
      have he := ok.1
      have hr := ok.2.1
      have kp := ok.2.2.1
      simp only [syntaxPool,List.mem_append,List.mem_map,List.mem_flatMap,Code.node.injEq,
        List.mem_range,birth]
      have no : ¬(∃ i∈syntaxPool n,Code.eps i=.node e k r) := by
        rintro ⟨i,_,eq⟩
        contradiction
      rw [or_iff_left no,ih ok]
      simp only [birth]
      constructor
      · rintro (early|⟨u,mu,j,hj,w,mw,es,ks,rs⟩)
        · omega
        subst u k w
        have a := (ih he).mp mu
        have b := (ih hr).mp mw
        omega
      intro enough
      exact .inr ⟨e,(ih he).mpr (by omega),k-1,by omega,r,(ih hr).mpr (by omega),
        rfl,by omega,rfl⟩

def inWindow (n : ℕ) (t : Code) : Bool := valid t && decide (birth t≤n)

theorem inWindow_spec {n : ℕ} {t : Code} : inWindow n t=true ↔ t∈window n := by
  rw [inWindow,Bool.and_eq_true,decide_eq_true_eq,valid_iff,mem_window]
  constructor
  · exact fun ⟨h,b⟩=>⟨(mem_syntaxPool_exact h).mpr b,h⟩
  exact fun ⟨m,h⟩=>⟨h,(mem_syntaxPool_exact h).mp m⟩

def chartBirth (chart : List Code) : ℕ := (chart.map birth).foldr max 0

theorem chartBirth_exact {chart : List Code} {n : ℕ} (good : ∀ t∈chart,t.Good) :
    chartBirth chart≤n ↔ ∀ t∈chart,inWindow n t=true := by
  induction chart with
  | nil => simp [chartBirth]
  | cons t ts ih =>
    have ok := good t (by simp)
    have rest : ∀ u∈ts,u.Good := fun u m=>good _ (List.mem_cons_of_mem _ m)
    rw [show chartBirth (t::ts)=max (birth t) (chartBirth ts) from rfl,max_le_iff,ih rest]
    constructor
    · intro h u mu
      rcases List.mem_cons.mp mu with rfl|either
      · exact inWindow_spec.mpr (mem_window.mpr ⟨(mem_syntaxPool_exact ok).mpr h.1,ok⟩)
      exact h.2 _ either
    intro g
    refine ⟨?_,fun u m=>g u (List.mem_cons_of_mem _ m)⟩
    exact (mem_syntaxPool_exact ok).mp (mem_window.mp (inWindow_spec.mp (g t (by simp)))).1

#print axioms rowOne_spec
end LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon
