import LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder
import LogicUnity.CrossRepo.UnitForestNormalization
import LogicUnity.CrossRepo.UnitForestNumericCalls

namespace LogicUnity.CrossRepo.UnitForestSyntacticDescent

open LogicUnity.TrackA
open EffectiveSelfIndexedEpsilon
open EffectiveSelfIndexedEpsilonOrder
open UnitForestNormalization (normalizeU evaluateJ predecessorIndex)

local notation "one" => EffectiveSelfIndexedEpsilonOrder.oneCode
local notation "next" => EffectiveSelfIndexedEpsilonOrder.nextEpsilonIndex
local notation:50 a " ≺ " b => less a b = true
local notation:50 a " ≼ " b => EffectiveSelfIndexedEpsilonOrder.le a b = true

local notation "ok" => valid

theorem next_eq : ∀ a, UnitForestNormalization.nextEpsilonIndex a = next a
  | .zero => rfl
  | .eps _ => rfl
  | .node e _ _ => next_eq e

theorem j_unfold (l a : Code) :
    evaluateJ l a = if l = .zero then plus a (power a)
      else if l = one then .eps (next a)
      else .eps (plus (next a) (power (predecessorIndex l))) := by
  rw [evaluateJ,next_eq]
  rfl

theorem one_nz : one ≠ .zero := by decide

theorem zero_lt {a : Code} (h : a ≠ .zero) : .zero ≺ a := zero_lt_of_ne_zero h

theorem a_lt_a_succ {a : Code} (h : ok a=true) : a ≺ plus a one := by
  have e := plus_lt_right a .zero one h rfl oneCode_valid (zero_lt one_nz)
  simpa only [plus_zero_right] using e

theorem power_lt {a b : Code} (h : a ≺ b) : power a ≺ power b := by
  rwa [less_power_power]

theorem head_power (a : Code) : (power a).head = a := by cases a <;> rfl

theorem power_coeff (a : Code) : (power a).coeff = 1 := by cases a <;> rfl

theorem power_tail (a : Code) : (power a).tail = .zero := by cases a <;> rfl

theorem norm_M (u : U) : normalizeU u.M = normalizeU u := by
  induction u with
  | nil => rfl
  | child i k _ ih => change plus (normalizeU i) (power (normalizeU k.M)) = _; rw [ih]; rfl
  | unit i l _ ih =>
    cases l with
    | nil => simp [U.M,normalizeU,evaluateJ]
    | child a b =>
      change evaluateJ (normalizeU (U.M (.child a b))) (normalizeU i) = _
      rw [ih]; rfl
    | unit a b =>
      change evaluateJ (normalizeU (U.M (.unit a b))) (normalizeU i) = _
      rw [ih]; rfl

theorem norm_leaf_lt (u : U) (h : ok (normalizeU u)=true) :
    normalizeU u ≺ normalizeU (.child u .nil) :=
  a_lt_a_succ h

/-- Unique predecessor under left addition by one; this is still zero at one. -/
def pred1 (l : Code) : Code := if l = one then .zero else predecessorIndex l

theorem finite_form {n r : _} (h : ok (.node .zero n r)=true) : r = .zero := by
  have p := (valid_node_iff.mp h).2.2.2.1
  change r ≺ one at p
  by_contra hn
  have e := le_oneCode_of_ne_zero (valid_node_iff.mp h).2.1 hn
  have z := less_of_lt_of_le p e
  rw [less_irrefl] at z
  contradiction

theorem pred_spec {l : Code} (hl : ok l=true) (hn : l ≠ .zero) :
    ok (pred1 l)=true ∧ plus one (pred1 l)=l := by
  by_cases is : l=one
  · subst l; simp [pred1,plus_zero_right,valid]
  simp only [pred1,is,if_false]
  cases l with
  | zero => exact (hn rfl).elim
  | eps i =>
    refine ⟨hl,?_⟩
    rw [show predecessorIndex (.eps i) = .eps i from rfl,plus_unfold one_nz (by simp)]
    simp [EffectiveSelfIndexedEpsilonOrder.oneCode,Code.head,less]
  | node e n r =>
    cases e with
    | zero =>
      have hr := finite_form hl
      subst r
      have np := (valid_node_iff.mp hl).2.2.1
      have nt : n ≠ 1 := by intro h; subst n; exact is rfl
      have n2 : 2 ≤ n := by omega
      change ok (.node .zero (n-1) .zero) = true ∧
        plus one (.node .zero (n-1) .zero) = .node .zero n .zero
      refine ⟨valid_node_iff.mpr ⟨rfl,rfl,by omega,zero_lt (power_ne_zero _),by simp [Code.isAtom]⟩,?_⟩
      rw [plus_unfold one_nz (by simp)]
      change (if less .zero .zero then _ else if (Code.zero = .zero) then _ else _) = _
      simp [less,makeNode,show 1+(n-1)=n by omega,EffectiveSelfIndexedEpsilonOrder.oneCode,Code.coeff,Code.tail,Code.head,Code.isAtom]
    | eps i =>
      refine ⟨hl,?_⟩
      rw [show predecessorIndex (.node (.eps i) n r) = .node (.eps i) n r from rfl,
        plus_unfold one_nz (by simp)]
      simp [EffectiveSelfIndexedEpsilonOrder.oneCode,Code.head,less]
    | node f k s =>
      refine ⟨hl,?_⟩
      rw [show predecessorIndex (.node (.node f k s) n r) = .node (.node f k s) n r from rfl,
        plus_unfold one_nz (by simp)]
      simp [EffectiveSelfIndexedEpsilonOrder.oneCode,Code.head,less]

theorem pred_lt {a b : Code} (ha : ok a=true) (hb : ok b=true)
    (an : a≠.zero) (bn : b≠.zero) (h : a ≺ b) : pred1 a ≺ pred1 b := by
  have aa := pred_spec ha an
  have bb := pred_spec hb bn
  apply (plus_lt_right_iff oneCode_valid aa.1 bb.1).1
  rwa [aa.2,bb.2]

theorem pred_succ {a : Code} (ha : ok a=true) (an : a≠.zero) :
    pred1 (plus a one) = plus (pred1 a) one := by
  have p := pred_spec ha an
  have t := pred_spec (plus_valid a one ha oneCode_valid) (plus_ne_zero (.inr one_nz))
  have v := plus_valid (pred1 a) one p.1 oneCode_valid
  have eq : plus one (pred1 (plus a one)) = plus one (plus (pred1 a) one) := by
    rw [t.2,←plus_assoc one _ _ oneCode_valid p.1 oneCode_valid,p.2]
  rcases less_trichotomy (pred1 (plus a one)) (plus (pred1 a) one) t.1 v with h|h|h
  · have e := plus_lt_right one _ _ oneCode_valid t.1 v h
    rw [eq,less_irrefl] at e
    contradiction
  · exact h
  · have e := plus_lt_right one _ _ oneCode_valid v t.1 h
    rw [←eq,less_irrefl] at e
    contradiction

theorem prev_eq {l : Code} (h : l ≠ one) : pred1 l = predecessorIndex l := by simp [pred1,h]

theorem j_valid {l a : Code} (hl : ok l=true) (ha : ok a=true) :
    ok (evaluateJ l a)=true := by
  rw [j_unfold]
  split
  · exact plus_valid _ _ ha (power_valid ha)
  split
  · exact nextEpsilonIndex_valid a ha
  · rename_i hn h1
    exact plus_valid _ _ (nextEpsilonIndex_valid a ha)
      (power_valid (prev_eq h1 ▸ (pred_spec hl hn).1))

theorem norm_valid : ∀ u : U, ok (normalizeU u)=true
  | .nil => rfl
  | .child i k => plus_valid _ _ (norm_valid i) (power_valid (norm_valid k))
  | .unit i l => j_valid (norm_valid l) (norm_valid i)

def lastExp (a : Code) : Code :=
  if _a0 : a=.zero then .zero
  else if a.tail=.zero then a.head else lastExp a.tail
termination_by a.weight
decreasing_by exact tail_weight_lt _a0

theorem lastExp_eq {a b : Code} (an : a≠.zero) (bn : b≠.zero)
    (h : a.head=b.head) (t : a.tail=b.tail) : lastExp a=lastExp b := by
  conv_lhs => rw [lastExp]
  conv_rhs => rw [lastExp]
  simp [an,bn,h,t]

theorem last_power (e : Code) : lastExp (power e)=e := by
  rw [lastExp]
  simp [power_ne_zero,power_tail,head_power]

theorem last_le_head (a : Code) (va : ok a=true) : lastExp a ≼ a.head := by
  by_cases az : a=.zero
  · subst a; rw [lastExp]; simp [Code.head,le]
  by_cases tn : a.tail=.zero
  · rw [lastExp]; simp [az,tn,le]
  have h : a.tail.head ≺ a.head := (lt_power_iff (tail_valid va) tn _).1 (tail_lt_power_head va az)
  have ih := last_le_head a.tail (tail_valid va)
  rw [lastExp]
  simp only [az,if_false,tn]
  exact le_of_less (less_of_le_of_lt ih h)
termination_by a.weight
decreasing_by exact tail_weight_lt az

theorem last_plus {y : Code} (yn : y≠.zero) (x : Code) :
    lastExp (plus x y) = lastExp y := by
  by_cases xn : x=.zero
  · subst x; rw [plus_zero_left]
  rw [plus_unfold xn yn]
  split
  · rfl
  split
  · exact lastExp_eq (makeNode_ne_zero _ _ _) yn (makeNode_head _ _ _) (makeNode_tail _ _ _)
  · have tn : plus x.tail y ≠ .zero := plus_ne_zero (.inr yn)
    rw [lastExp]
    simp only [makeNode_ne_zero, makeNode_tail, tn, if_false]
    exact last_plus yn x.tail
termination_by x.weight
decreasing_by exact tail_weight_lt xn

theorem plus_below (t : Code) (ht : ok t=true) {x y : Code}
    (hx : ok x=true) (hy : ok y=true) (yn : y≠.zero)
    (xt : x ≺ t) (yl : y.head ≺ lastExp t) :
    plus x y ≺ t := by
  have tn := ne_zero_of_less xt
  have yh : y.head ≺ t.head := less_of_lt_of_le yl (last_le_head t ht)
  by_cases xn : x=.zero
  · subst x
    rw [plus_zero_left]
    exact (less_iff_head_coeff_tail hy ht yn tn).2 (.inl yh)
  have hv := plus_valid x y hx hy
  have hn := plus_ne_zero (.inl xn : x ≠ .zero ∨ y ≠ .zero)
  apply (less_iff_head_coeff_tail hv ht hn tn).2
  rcases (less_iff_head_coeff_tail hx ht xn tn).1 xt with h|⟨hh,h⟩
  · rw [plus_head_eq xn yn]
    split
    · exact .inl yh
    · exact .inl h
  · have yx : y.head ≺ x.head := hh.symm ▸ yh
    have xy : less x.head y.head = false := less_asymm _ _ yx
    have neq : x.head≠y.head := by
      intro e
      rw [e,less_irrefl] at yx
      contradiction
    rw [plus_unfold xn yn,xy]
    simp only [Bool.false_eq_true,if_false,neq,makeNode_head,makeNode_coeff,makeNode_tail]
    refine .inr ⟨hh,?_⟩
    rcases h with hc|⟨hc,hl⟩
    · exact .inl hc
    · have ttn := ne_zero_of_less hl
      have yl' : y.head ≺ lastExp t.tail := by
        unfold lastExp at yl
        simpa only [tn,dif_neg,ttn,if_false, dite_false] using yl
      exact .inr ⟨hc,plus_below t.tail (tail_valid ht) (tail_valid hx) hy yn hl yl'⟩
termination_by t.weight
decreasing_by exact tail_weight_lt tn

theorem no_succ_to {t x : Code} (ht : ok t=true) (hx : ok x=true)
    (h : .zero ≺ lastExp t) (xt : x ≺ t) : plus x one ≺ t :=
  plus_below t ht hx oneCode_valid one_nz xt h

theorem next_zero_or_succ : ∀ a : Code,
    next a = .zero ∨ ∃ i, ok a=true → ok i=true ∧ next a = plus i one
  | .zero => .inl rfl
  | .eps i => .inr ⟨i,fun h=>⟨h,rfl⟩⟩
  | .node e n r => by
    rcases next_zero_or_succ e with h|⟨i,h⟩
    · exact .inl h
    · exact .inr ⟨i,fun hz=>h (valid_node_iff.mp hz).1⟩

theorem next_lt_of_limit {a t : Code} (ha : ok a=true) (ht : ok t=true)
    (lim : .zero ≺ lastExp t) (h : a ≺ .eps t) : next a ≺ t := by
  have le := (less_eps_iff_nextEpsilonIndex a t ha ht).1 h
  rcases (le_iff _ _).1 le with hlt|he
  · exact hlt
  · rcases next_zero_or_succ a with hz|⟨i,hi⟩
    · have tn : t ≠ .zero := by
        intro h0
        rw [h0,lastExp] at lim
        simp [less] at lim
      rw [hz]
      exact zero_lt tn
    · obtain ⟨hv,er⟩ := hi ha
      have ie : i ≺ t := by rw [←he,er]; exact a_lt_a_succ hv
      have lt := no_succ_to ht hv lim ie
      rw [←er,he,less_irrefl] at lt
      contradiction

theorem left_lt_add_power {a e : Code} (ha : ok a=true) (he : ok e=true) :
    a ≺ plus a (power e) := by
  have h := plus_lt_right a .zero (power e) ha rfl (power_valid he) (zero_lt (power_ne_zero e))
  simpa only [plus_zero_right] using h

theorem j0_preserves {a t : Code} (ha : ok a=true) (ht : ok t=true) (h : a ≺ .eps t) :
    plus a (power a) ≺ .eps t := by
  have e : lastExp (.eps t) = .eps t := by
    rw [lastExp]
    simp [Code.tail,Code.head]
  apply plus_below (.eps t) ht ha (power_valid ha) (power_ne_zero a) h
  rwa [e,head_power]

theorem j_zero_lt_first {a : Code} (ha : ok a=true) :
    evaluateJ .zero a ≺ .eps (next a) := by
  have vt := nextEpsilonIndex_valid a ha
  have h := (less_eps_iff_nextEpsilonIndex a _ ha vt).2 (le_refl _)
  rw [j_unfold,if_pos rfl]
  exact j0_preserves ha vt h

theorem j_strict_index {a l k : Code} (ha : ok a=true) (hl : ok l=true)
    (hk : ok k=true) (lt : l ≺ k) : evaluateJ l a ≺ evaluateJ k a := by
  have kn := ne_zero_of_less lt
  by_cases lz : l=.zero
  · subst l
    have h := j_zero_lt_first ha
    rw [j_unfold k a,if_neg kn]
    split
    · exact h
    · rename_i k1
      have vp := prev_eq k1 ▸ (pred_spec hk kn).1
      have lt' := left_lt_add_power (nextEpsilonIndex_valid a ha) vp
      exact less_trans _ _ _ h (by simpa only [less] using lt')
  by_cases l1 : l=one
  · subst l
    have k1 : k≠one := by intro e; rw [e,less_irrefl] at lt; contradiction
    rw [j_unfold one a,j_unfold k a,if_neg one_nz,if_neg kn,if_pos rfl,if_neg k1,less]
    exact left_lt_add_power (nextEpsilonIndex_valid a ha) (prev_eq k1 ▸ (pred_spec hk kn).1)
  have k1 : k≠one := by
    intro e
    rw [e] at lt
    have h := less_of_lt_of_le lt (le_oneCode_of_ne_zero hl lz)
    rw [less_irrefl] at h
    contradiction
  have h := pred_lt hl hk lz kn lt
  rw [prev_eq l1,prev_eq k1] at h
  have vp := prev_eq l1 ▸ (pred_spec hl lz).1
  have vq := prev_eq k1 ▸ (pred_spec hk kn).1
  rw [j_unfold l a,j_unfold k a,if_neg lz,if_neg kn,if_neg l1,if_neg k1,less]
  exact plus_lt_right _ _ _ (nextEpsilonIndex_valid a ha) (power_valid vp) (power_valid vq) (power_lt h)

theorem j_iter_lt {a l : Code} (ha : ok a=true) (hl : ok l=true) (n : ℕ) :
    (evaluateJ l)^[n] a ≺ evaluateJ (plus l one) a := by
  by_cases lz : l=.zero
  · subst l
    rw [plus_zero_left,j_unfold one a,if_neg one_nz,if_pos rfl]
    have va := nextEpsilonIndex_valid a ha
    have start := (less_eps_iff_nextEpsilonIndex a _ ha va).2 (le_refl _)
    have carry : ∀ n, ok ((evaluateJ .zero)^[n] a)=true ∧
        (evaluateJ .zero)^[n] a ≺ .eps (next a) := by
      intro n
      induction n with
      | zero => exact ⟨ha,start⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨j_valid rfl ih.1,?_⟩
        rw [j_unfold .zero _,if_pos rfl]
        exact j0_preserves ih.1 va ih.2
    exact (carry n).2
  let d := pred1 l
  let e := plus d one
  have vd : ok d=true := (pred_spec hl lz).1
  have ve : ok e=true := plus_valid _ _ vd oneCode_valid
  have p := pred_succ hl lz
  have sz : plus l one ≠ .zero := plus_ne_zero (.inr one_nz)
  have s1 : plus l one ≠ one := by
    intro eq
    have h := a_lt_a_succ hl
    rw [eq] at h
    have h' := less_of_lt_of_le h (le_oneCode_of_ne_zero hl lz)
    rw [less_irrefl] at h'
    contradiction
  have ep : predecessorIndex (plus l one)=e := (prev_eq s1).symm.trans p
  rw [j_unfold (plus l one) a,if_neg sz,if_neg s1,ep]
  let t := plus (next a) (power e)
  have vt : ok t=true := plus_valid _ _ (nextEpsilonIndex_valid a ha) (power_valid ve)
  have tail : lastExp t = e := (last_plus (power_ne_zero e) _).trans (last_power e)
  have ez : .zero ≺ lastExp t := by
    rw [tail]
    exact zero_lt (plus_ne_zero (.inr one_nz))
  have start : a ≺ .eps t := (less_eps_iff_nextEpsilonIndex a t ha vt).2
    (le_of_less (left_lt_add_power (nextEpsilonIndex_valid a ha) ve))
  have derive (y : Code) (hy : ok y=true) (h : y ≺ .eps t) : evaluateJ l y ≺ .eps t := by
    have lo := next_lt_of_limit hy vt ez h
    rw [j_unfold,if_neg lz]
    split
    · simpa only [less] using lo
    · rename_i l1
      have vp : ok (predecessorIndex l)=true := prev_eq l1 ▸ (show ok (pred1 l)=true from vd)
      have hpow : (power (predecessorIndex l)).head ≺ lastExp t := by
        rw [head_power,tail,←prev_eq l1]
        exact a_lt_a_succ vd
      simpa only [less] using plus_below t vt (nextEpsilonIndex_valid y hy)
        (power_valid vp) (power_ne_zero _) lo hpow
  have carry : ∀ n, ok ((evaluateJ l)^[n] a)=true ∧ (evaluateJ l)^[n] a ≺ .eps t := by
    intro n
    induction n with
    | zero => exact ⟨ha,start⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨j_valid hl ih.1,derive _ ih.1 ih.2⟩
  exact (carry n).2

theorem rep_norm_lt (i c : U) (n : ℕ) :
    normalizeU (U.rep n i c) ≺
      normalizeU (.child i (.child c .nil)) := by
  let a := normalizeU i
  let d := normalizeU c
  let e := plus d one
  let t := plus a (power e)
  have ve : ok e = true := plus_valid _ _ (norm_valid c) oneCode_valid
  have vt : ok t = true := plus_valid _ _ (norm_valid i) (power_valid ve)
  have last : lastExp t = e := (last_plus (power_ne_zero e) _).trans (last_power e)
  change normalizeU (U.rep n i c) ≺ t
  induction n with
  | zero => exact left_lt_add_power (norm_valid i) ve
  | succ n ih =>
    change plus (normalizeU (U.rep n i c)) (power d) ≺ t
    refine plus_below t vt (norm_valid _) (power_valid (norm_valid c)) (power_ne_zero _) ih ?_
    rw [head_power,last]
    exact a_lt_a_succ (norm_valid c)

theorem repUnit_norm (i l : U) : ∀ n,
    normalizeU (U.repUnit n i l) = (evaluateJ (normalizeU l))^[n] (normalizeU i)
  | 0 => rfl
  | n+1 => by
    change evaluateJ (normalizeU l) (normalizeU (U.repUnit n i l)) = _
    rw [repUnit_norm i l n,Function.iterate_succ_apply']

theorem norm_E_lt (u : U) (m : ℕ) (h : u.Lim) :
    normalizeU (u.E m) ≺ normalizeU u := by
  induction u with
  | nil => exact h.elim
  | child i k _ ih =>
    rcases U.leaf_or_lim h.1 h.2 with ⟨c,rfl⟩|lim
    · exact rep_norm_lt i c (2^m)
    · rw [U.E_child_of_lim m i lim]
      exact plus_lt_right _ _ _ (norm_valid i) (power_valid (norm_valid (k.E m)))
        (power_valid (norm_valid k)) (power_lt (ih lim))
  | unit i l _ ih =>
    rcases U.leaf_or_lim h.1 h.2 with ⟨c,rfl⟩|lim
    · change normalizeU (U.repUnit (2^m) i c) ≺
        evaluateJ (plus (normalizeU c) one) (normalizeU i)
      rw [repUnit_norm]
      exact j_iter_lt (norm_valid i) (norm_valid c) (2^m)
    · rw [U.E_unit_of_lim m i lim]
      exact j_strict_index (norm_valid i) (norm_valid (l.E m)) (norm_valid l) (ih lim)

/-- The order part of a literal unit call is syntactic: no denotation
or well-order property is used. Counter-decrease is separately numeric. -/
theorem literal_descent {u v : U} {j : ℕ}
    (h : UnitForestNumericCalls.unitCall u j = some v) :
    (normalizeU v ≺ normalizeU u) ∨
      (normalizeU v = normalizeU u ∧ v.steps < u.steps) := by
  by_cases hs : u.steps = 0
  · have limitCase (hu : u.Lim)
        (e : UnitForestNumericCalls.unitCall u j = some (u.E (j+1))) :
        normalizeU v ≺ normalizeU u := by
      have eq := Option.some.inj (h.symm.trans e)
      exact eq.symm ▸ norm_E_lt u (j+1) hu
    cases u with
    | nil => simp [UnitForestNumericCalls.unitCall,U.steps] at h
    | child i k =>
      cases k with
      | nil =>
        obtain ⟨_,eq⟩ : j = 0 ∧ i = v := by
          simpa [UnitForestNumericCalls.unitCall,U.steps] using h
        subst v
        exact Or.inl (norm_leaf_lt i (norm_valid _))
      | child a b => exact Or.inl (limitCase ⟨by simp,hs⟩ (by simp [UnitForestNumericCalls.unitCall,hs]))
      | unit a b => exact Or.inl (limitCase ⟨by simp,hs⟩ (by simp [UnitForestNumericCalls.unitCall,hs]))
    | unit i l =>
      have hn : l ≠ .nil := by rintro rfl; simp [U.steps] at hs
      exact Or.inl (limitCase ⟨hn,(U.steps_unit_of_ne hn).symm.trans hs⟩
        (by simp [UnitForestNumericCalls.unitCall,hs]))
  · obtain ⟨_,eq⟩ : j = 0 ∧ u.M = v := by
      simpa [UnitForestNumericCalls.unitCall,hs] using h
    subst v
    exact Or.inr ⟨norm_M u,by have := U.steps_M u hs; omega⟩

end LogicUnity.CrossRepo.UnitForestSyntacticDescent
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticDescent.plus_below
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticDescent.j_iter_lt
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticDescent.norm_valid
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticDescent.norm_M
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticDescent.norm_E_lt
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticDescent.literal_descent
