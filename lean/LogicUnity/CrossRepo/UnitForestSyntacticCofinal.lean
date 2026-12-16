import LogicUnity.CrossRepo.UnitForestCompressedPrimitive

namespace LogicUnity.CrossRepo.UnitForestSyntacticCofinal

open LogicUnity.TrackA EffectiveSelfIndexedEpsilon EffectiveSelfIndexedEpsilonOrder
open UnitForestSyntacticDescent UnitForestSyntacticReifier
open UnitForestNormalization (normalizeU evaluateJ predecessorIndex)

local notation "one" => EffectiveSelfIndexedEpsilonOrder.oneCode
local notation "next" => EffectiveSelfIndexedEpsilonOrder.nextEpsilonIndex
local notation "ok" => valid
local notation:50 a:51 " ≺ " b:51 => less a b = true
local notation:50 a:51 " ≼ " b:51 => EffectiveSelfIndexedEpsilonOrder.le a b = true

def cost : Code → ℕ
  | .zero => 0
  | .eps i => cost i+1
  | .node e n r => cost e+n+cost r+1

theorem cost_head (a : Code) : cost a.head ≤ cost a := by
  cases a <;> simp [Code.head,cost]
  all_goals omega
theorem cost_tail (a : Code) : cost a.tail ≤ cost a := by
  cases a <;> simp [Code.tail,cost]
  all_goals omega
theorem cost_pos {a : Code} (h : a≠.zero) : 0<cost a := by
  cases a <;> simp_all [cost]
theorem coeff_cost {a : Code} (hn : a≠.zero) : a.coeff ≤ cost a := by
  cases a <;> simp_all [Code.coeff,cost]
  all_goals omega
theorem cost_mk (e r : Code) (n : ℕ) : cost (makeNode e n r) ≤ cost e+n+cost r+1 := by
  unfold makeNode
  split
  · omega
  · simp only [cost]
    omega
theorem cost_parts {a : Code} (hn : a≠.zero) :
    cost a.head+a.coeff+cost a.tail+1 ≤ cost a+2 := by
  cases a <;> simp_all [Code.head,Code.coeff,Code.tail,cost]

theorem cost_plus (a b : Code) : cost (plus a b) ≤ cost a+cost b+2 := by
  by_cases az : a=.zero
  · subst a; rw [plus_zero_left]; simp [cost]
  by_cases bz : b=.zero
  · subst b; rw [plus_zero_right]; simp [cost]
  rw [plus_unfold az bz]
  split
  · omega
  split
  · rename_i _ h
    have k := cost_mk b.head b.tail (a.coeff+b.coeff)
    have m := cost_parts bz
    have n := coeff_cost az
    omega
  · have k := cost_mk a.head (plus a.tail b) a.coeff
    cases a with
    | zero => exact (az rfl).elim
    | eps i =>
      simp only [Code.head,Code.tail,Code.coeff,plus_zero_left] at k ⊢
      omega
    | node e n r =>
      have q := cost_plus r b
      simp only [Code.head,Code.tail,Code.coeff,cost] at k ⊢
      omega
termination_by a.weight
decreasing_by simp [Code.weight]

theorem cost_next (x : Code) : cost (next x) ≤ cost x+3 := by
  induction x with
  | zero => simp [nextEpsilonIndex,cost]
  | eps i =>
    have h := cost_plus i one
    change cost (plus i one) ≤ cost i+1+3
    have c : cost one=2 := rfl
    rw [c] at h
    omega
  | node e n r ih _ => change cost (next e) ≤ cost e+n+cost r+1+3; omega

theorem cost_succ (x : Code) : cost (plus x one) ≤ cost x+4 := by
  have h := cost_plus x one
  change _ ≤ cost x+4 at *
  exact h

theorem le_zero_left {a : Code} : .zero ≼ a := by
  by_cases az : a=.zero
  · subst a; exact le_refl _
  · exact le_of_less (zero_lt az)

theorem le_add_right {x y : Code} (hx : ok x=true) (hy : ok y=true) : y ≼ plus x y := by
  have h := plus_le_left .zero x y rfl hx hy le_zero_left
  rwa [plus_zero_left] at h

theorem lt_plus_nonzero {x y : Code} (hx : ok x=true) (hy : ok y=true) (yn : y≠.zero) :
    x ≺ plus x y := by
  have h := plus_lt_right x .zero y hx rfl hy (zero_lt yn)
  rwa [plus_zero_right] at h

theorem lt_head {x y : Code} (hx : ok x=true) (hy : ok y=true)
    (xn : x≠.zero) (yn : y≠.zero) (h : x.head ≺ y.head) : x ≺ y :=
  (less_iff_head_coeff_tail hx hy xn yn).2 (.inl h)

theorem lt_leaf_iff {x e : Code} (hx : ok x=true) (xn : x≠.zero) :
    x ≺ power e ↔ x.head ≺ e := lt_power_iff hx xn e

theorem plus_keeps_head {x y : Code} (xn : x≠.zero) (yn : y≠.zero) (h : y.head ≺ x.head) :
    plus x y = makeNode x.head x.coeff (plus x.tail y) := by
  have xy := less_asymm _ _ h
  have e : x.head≠y.head := by intro e; rw [e,less_irrefl] at h; contradiction
  rw [plus_unfold xn yn,xy]
  simp [e]

/-- Select a single suffix challenge below the attached power. Every
strictly larger replacement still below that power beats the input. -/
theorem cut (a x e : Code) (ha : ok a=true) (hx : ok x=true) (he : ok e=true)
    (lt : x ≺ plus a (power e)) :
    ∃ c, ok c=true ∧ c ≺ power e ∧ cost c ≤ cost x ∧
      ∀ y, ok y=true → y ≺ power e → c ≺ y → x ≺ plus a y := by
  have hb := power_valid he
  have pn := power_ne_zero e
  have hs := head_power e
  have easy (h : x ≼ a) :
      ∃ c, ok c=true ∧ c ≺ power e ∧ cost c ≤ cost x ∧
        ∀ y, ok y=true → y ≺ power e → c ≺ y → x ≺ plus a y :=
    ⟨.zero,rfl,zero_lt pn,by simp [cost], fun y hy _ hy0=>
      less_of_le_of_lt h (lt_plus_nonzero ha hy (ne_zero_of_less hy0))⟩
  by_cases az : a=.zero
  · subst a
    rw [plus_zero_left] at lt
    exact ⟨x,hx,lt,le_rfl,fun y _ _ xy=>by rwa [plus_zero_left]⟩
  by_cases xz : x=.zero
  · subst x
    exact easy le_zero_left

  have va := plus_valid a (power e) ha hb
  have na := plus_ne_zero (.inl az : a≠.zero ∨ power e≠.zero)
  have lower (hc : x.head ≺ a.head) :
      ∃ c, ok c=true ∧ c ≺ power e ∧ cost c ≤ cost x ∧
        ∀ y, ok y=true → y ≺ power e → c ≺ y → x ≺ plus a y :=
    easy (le_of_less (lt_head hx ha xz az hc))
  have coeff_lower (hh : x.head=a.head) (hn : x.coeff<a.coeff) :
      ∃ c, ok c=true ∧ c ≺ power e ∧ cost c ≤ cost x ∧
        ∀ y, ok y=true → y ≺ power e → c ≺ y → x ≺ plus a y :=
    easy (le_of_less ((less_iff_head_coeff_tail hx ha xz az).2 (.inr ⟨hh,.inl hn⟩)))
  have same (hh : x.head=a.head) (hc : x.coeff=a.coeff) {y : Code} (hy : ok y=true)
      (yn : y≠.zero) (yh : y.head ≺ a.head)
      (xt : x.tail ≺ plus a.tail y) : x ≺ plus a y := by
    have h := (less_iff_head_coeff_tail hx (plus_valid a y ha hy) xz
      (plus_ne_zero (.inl az : a≠.zero ∨ y≠.zero))).2
    rw [plus_keeps_head az yn yh,makeNode_head,makeNode_coeff,makeNode_tail] at h
    rw [plus_keeps_head az yn yh]
    exact h (.inr ⟨hh,.inr ⟨hc,xt⟩⟩)
  rcases less_trichotomy a.head e (head_valid ha) he with al|ae|ea
  · rw [plus_unfold az pn,hs,if_pos al] at lt
    exact ⟨x,hx,lt,le_rfl,fun y hy _ xy=> less_of_lt_of_le xy (le_add_right ha hy)⟩
  · have F : plus a (power e) = makeNode e (a.coeff+1) .zero := by
      rw [plus_unfold az pn,hs,ae,less_irrefl,power_coeff,power_tail]
      simp
    have shape := (less_iff_head_coeff_tail hx va xz na).1 lt
    rw [F,makeNode_head,makeNode_coeff,makeNode_tail] at shape
    rcases shape with h|⟨hh,h|⟨hc,ht⟩⟩
    · exact lower (ae.symm ▸ h)
    · have hh' : x.head=a.head := hh.trans ae.symm
      by_cases hc : x.coeff<a.coeff
      · exact coeff_lower hh' hc
      · have hc' : x.coeff=a.coeff := by omega
        have c : x.tail ≺ power e := by simpa only [hh] using tail_lt_power_head hx xz
        refine ⟨x.tail,tail_valid hx,c,cost_tail x,?_⟩
        intro y hy yp xy
        have yn := ne_zero_of_less xy
        have yh := (lt_leaf_iff hy yn).1 yp
        exact same hh' hc' hy yn (ae.symm ▸ yh)
          (less_of_lt_of_le xy (le_add_right (tail_valid ha) hy))
    · rw [less_zero_right] at ht
      contradiction
  · have F : plus a (power e) = makeNode a.head a.coeff (plus a.tail (power e)) :=
      plus_keeps_head az pn (hs.symm ▸ ea)
    have shape := (less_iff_head_coeff_tail hx va xz na).1 lt
    rw [F,makeNode_head,makeNode_coeff,makeNode_tail] at shape
    rcases shape with h|⟨hh,h|⟨hc,ht⟩⟩
    · exact lower h
    · exact coeff_lower hh h
    · obtain ⟨c,vc,ce,costc,owns⟩ := cut a.tail x.tail e (tail_valid ha) (tail_valid hx) he ht
      refine ⟨c,vc,ce,costc.trans (cost_tail x),?_⟩
      intro y hy yp xy
      have yn := ne_zero_of_less xy
      exact same hh hc hy yn (less_trans _ _ _ ((lt_leaf_iff hy yn).1 yp) ea) (owns y hy yp xy)
termination_by a.weight
decreasing_by exact tail_weight_lt az

theorem block_properties {e : Code} (n : ℕ) (hn : 0<n) :
    block e n ≠ .zero ∧ (block e n).head=e ∧ (block e n).coeff=n ∧ (block e n).tail=.zero := by
  rw [block,if_neg hn.ne',makeNode_head,makeNode_coeff,makeNode_tail]
  exact ⟨makeNode_ne_zero _ _ _,rfl,rfl,rfl⟩

theorem bounded_cut {a x e : Code} (ha : ok a=true) (hx : ok x=true) (he : ok e=true)
    (lt : x ≺ plus a (power (plus e one))) (n : ℕ) (hn : cost x<n) :
    x ≺ plus a (block e n) := by
  have ep := plus_valid _ _ he oneCode_valid
  obtain ⟨c,hc,cl,cs,own⟩ := cut a x (plus e one) ha hx ep lt
  have gp := block_properties (e:=e) n (by omega)
  have p := block_valid he n
  have xy : block e n ≺ power (plus e one) := (lt_leaf_iff p gp.1).2 (gp.2.1.symm ▸ a_lt_a_succ he)
  apply own _ p xy
  by_cases z : c=.zero
  · exact z.symm ▸ zero_lt gp.1
  have hd : c.head ≼ e := by
    have r := (lt_leaf_iff hc z).1 cl
    rcases less_trichotomy c.head e (head_valid hc) he with h|h|h
    · exact le_of_less h
    · rw [h]; exact le_refl _
    · have hr := (lt_iff_le_plus_one e c.head he (head_valid hc)).1 h
      have bad := less_of_lt_of_le r hr
      rw [less_irrefl] at bad
      contradiction
  apply (less_iff_head_coeff_tail hc p z gp.1).2
  rw [gp.2.1,gp.2.2.1]
  rcases (le_iff _ _).1 hd with h|h
  · exact .inl h
  · exact .inr ⟨h,.inl ((coeff_cost z).trans_lt (cs.trans_lt hn))⟩

theorem one_plus_bound (a : Code) (ha : ok a=true) : plus one a ≼ plus a one := by
  cases a with
  | zero => rw [plus_zero_left,plus_zero_right]; exact le_refl _
  | eps i =>
    have hn : Code.eps i ≠ .zero := by simp
    rw [plus_unfold one_nz hn]
    change (if less .zero (.eps i) then .eps i else _) ≼ _
    rw [if_pos (zero_lt hn)]
    exact le_of_less (a_lt_a_succ ha)
  | node e n r =>
    by_cases ez : e=.zero
    · subst e
      have rz := finite_form ha
      subst r
      have eq : plus one (.node .zero n .zero) = plus (.node .zero n .zero) one := by
        rw [plus_unfold one_nz (by simp),plus_unfold (by simp) one_nz]
        simp [oneCode,Code.head,Code.tail,Code.coeff,less,Nat.add_comm]
      rw [eq]
      exact le_refl _
    · have ht : .zero ≺ (Code.node e n r).head := zero_lt ez
      rw [plus_unfold one_nz (by simp),show (EffectiveSelfIndexedEpsilonOrder.oneCode).head=.zero from rfl,if_pos ht]
      exact le_of_less (a_lt_a_succ ha)

theorem nonfinite_one_left {a : Code} (h : .zero ≺ a.head) : plus one a = a := by
  have an : a≠.zero := by intro e; subst a; simp [Code.head,less] at h
  rw [plus_unfold one_nz an,show (EffectiveSelfIndexedEpsilonOrder.oneCode).head=.zero from rfl,if_pos h]

theorem last_eps (a : Code) : lastExp (.eps a) = .eps a := by
  rw [lastExp]
  simp [Code.head,Code.tail]

theorem last_one : lastExp one = .zero := by
  rw [lastExp]
  simp [oneCode,Code.head,Code.tail]

theorem norm_nonzero {u : U} (h : u≠.nil) : normalizeU u≠.zero := by
  cases u with
  | nil => exact (h rfl).elim
  | child i k => exact plus_ne_zero (.inr (power_ne_zero _))
  | unit i l =>
    change evaluateJ (normalizeU l) (normalizeU i) ≠ .zero
    rw [j_unfold]
    split
    · exact plus_ne_zero (.inr (power_ne_zero _))
    · split <;> simp

theorem norm_limit {u : U} (h : u.Lim) : .zero ≺ lastExp (normalizeU u) := by
  cases u with
  | nil => exact h.elim
  | child i k =>
    change .zero ≺ lastExp (plus (normalizeU i) (power (normalizeU k)))
    rw [last_plus (power_ne_zero _) _,last_power]
    exact zero_lt (norm_nonzero h.1)
  | unit i l =>
    change .zero ≺ lastExp (evaluateJ (normalizeU l) (normalizeU i))
    rw [j_unfold,if_neg (norm_nonzero h.1)]
    split <;> rw [last_eps] <;> exact zero_lt (by simp)

theorem pred_of_limit {a : Code} (ha : ok a=true) (h : .zero ≺ lastExp a) :
    pred1 a = a := by
  have hh := less_of_lt_of_le h (last_le_head a ha)
  have an : a≠.zero := by intro e; subst a; simp [Code.head,less] at hh
  have a1 : a≠one := by intro e; rw [e,last_one,less] at h; contradiction
  rw [prev_eq a1]
  cases a with
  | zero => exact (an rfl).elim
  | eps i => rfl
  | node e n r =>
    cases e with
    | zero => simp [Code.head,less] at hh
    | eps i => rfl
    | node f k s => rfl

theorem le_iff_before_succ {x y : Code} (hx : ok x=true) (hy : ok y=true) :
    x ≺ plus y one ↔ x ≼ y := by
  constructor
  · intro h
    rcases less_trichotomy x y hx hy with l|e|g
    · exact le_of_less l
    · rw [e]; exact le_refl _
    · have a := (lt_iff_le_plus_one y x hy hx).1 g
      have b := less_of_lt_of_le h a
      rw [less_irrefl] at b
      contradiction
  · intro h
    exact less_of_le_of_lt h (a_lt_a_succ hy)

theorem j_value_rises {l a : Code} (hl : ok l=true) (ha : ok a=true) :
    a ≺ evaluateJ l a := by
  rw [j_unfold]
  split
  · exact left_lt_add_power ha ha
  split
  · exact (less_eps_iff_nextEpsilonIndex a _ ha (nextEpsilonIndex_valid a ha)).2 (le_refl _)
  · rename_i hn h1
    have vn := nextEpsilonIndex_valid a ha
    have ve := prev_eq h1 ▸ (pred_spec hl hn).1
    have vt := plus_valid _ _ vn (power_valid ve)
    exact (less_eps_iff_nextEpsilonIndex a _ ha vt).2 (le_of_less (left_lt_add_power vn ve))

theorem j_iter_valid {l b : Code} (hl : ok l=true) (hb : ok b=true) :
    ∀ n, ok ((evaluateJ l)^[n] b)=true
  | 0 => hb
  | n+1 => by rw [Function.iterate_succ_apply']; exact j_valid hl (j_iter_valid hl hb n)

theorem j_iter_mono {l b : Code} (hl : ok l=true) (hb : ok b=true) {i j : ℕ} (h : i≤j) :
    (evaluateJ l)^[i] b ≼ (evaluateJ l)^[j] b := by
  induction h with
  | refl => exact le_refl _
  | @step j _ ih =>
    apply le_trans ih
    rw [Function.iterate_succ_apply']
    exact le_of_less (j_value_rises hl (j_iter_valid hl hb j))

theorem tower_cofinal (b : Code) (hb : ok b=true) (a : Code) (ha : ok a=true)
    (h : a ≺ .eps (next b)) : a ≺ (evaluateJ .zero)^[cost a+2] b := by
  induction a with
  | zero =>
    have r := j_value_rises (l:=.zero) rfl hb
    have g := j_iter_mono (l:=.zero) rfl hb (i:=1) (j:=2) (by omega)
    exact less_of_lt_of_le (less_of_le_of_lt le_zero_left r) g
  | eps i ih =>
    have h' : Code.eps i ≼ b := by
      apply (not_less_iff_le hb ha).1
      apply Bool.eq_false_iff.mpr
      intro nh
      have bound := (less_eps_iff_nextEpsilonIndex b i hb ha).1 nh
      have bad := less_of_lt_of_le (show i ≺ next b from by simpa only [less] using h) bound
      rw [less_irrefl] at bad
      contradiction
    have up := j_value_rises (l:=.zero) rfl hb
    have g := j_iter_mono (l:=.zero) rfl hb (i:=1) (j:=cost (.eps i)+2) (by omega)
    exact less_of_lt_of_le (less_of_le_of_lt h' up) g
  | node e n r ihE ihR =>
    have hlt := head_lt_node ha
    have he := (valid_node_iff.mp ha).1
    have ev := ihE he (less_trans _ _ _ hlt h)
    let k := cost e+2
    let w := (evaluateJ .zero)^[k] b
    have vw : ok w=true := j_iter_valid rfl hb k
    have p : Code.node e n r ≺ power w :=
      (lt_leaf_iff ha (by simp)).2 ev
    have wbig : (Code.node e n r) ≺ (evaluateJ .zero)^[k+1] b := by
      rw [Function.iterate_succ_apply']
      change (Code.node e n r) ≺ evaluateJ .zero w
      rw [j_unfold,if_pos rfl]
      exact less_of_lt_of_le p (le_add_right vw (power_valid vw))
    exact less_of_lt_of_le wbig (j_iter_mono rfl hb (by simp [k,cost]; omega))
theorem j_succ_target {l b : Code} (hl : ok l=true) (ln : l≠.zero) :
    evaluateJ (plus l one) b = .eps (plus (next b) (power (plus (pred1 l) one))) := by
  have s0 : plus l one≠.zero := plus_ne_zero (.inr one_nz)
  have s1 : plus l one≠one := by
    intro eq
    have z := a_lt_a_succ hl
    rw [eq] at z
    have b := less_of_lt_of_le z (le_oneCode_of_ne_zero hl ln)
    rw [less_irrefl] at b
    contradiction
  rw [j_unfold,if_neg s0,if_neg s1,←prev_eq s1,pred_succ hl ln]

theorem iter_one (b : Code) (hb : ok b=true) (n : ℕ) :
    (evaluateJ one)^[n+1] b = .eps (plus (next b) (block .zero n)) := by
  induction n with
  | zero =>
    rw [Function.iterate_one,j_unfold,if_neg one_nz,if_pos rfl]
    simp [block,plus_zero_right]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,j_unfold,if_neg one_nz,if_pos rfl]
    change Code.eps (plus (plus (next b) (block .zero n)) one) = _
    rw [←show power .zero=one from rfl,plus_assoc _ _ _
      (nextEpsilonIndex_valid b hb) (block_valid rfl n) (power_valid rfl),block_succ]

theorem iter_high {l b : Code} (hl : ok l=true) (hb : ok b=true)
    (ln : l≠.zero) (l1 : l≠one) (n : ℕ) :
    (evaluateJ l)^[n+1] b = .eps (plus (next b) (block (pred1 l) (n+1))) := by
  let d := pred1 l
  have hd : ok d=true := (pred_spec hl ln).1
  have d0 : d≠.zero := by
    intro e
    have p := (pred_spec hl ln).2
    change plus one d = l at p
    rw [e,plus_zero_right] at p
    exact l1 p.symm
  have oneL : plus one (power d) = power d :=
    nonfinite_one_left (by rw [head_power]; exact zero_lt d0)
  induction n with
  | zero =>
    rw [Function.iterate_one,j_unfold,if_neg ln,if_neg l1,←prev_eq l1]
    simp [block,make_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,j_unfold,if_neg ln,if_neg l1,←prev_eq l1]
    let t := plus (next b) (block d (n+1))
    change Code.eps (plus (plus t one) (power d)) =
      .eps (plus (next b) (block d (n+1+1)))
    have v := nextEpsilonIndex_valid b hb
    have tv := plus_valid _ _ v (block_valid hd (n+1))
    rw [plus_assoc _ _ _ tv oneCode_valid (power_valid hd),oneL]
    rw [plus_assoc _ _ _ v (block_valid hd (n+1)) (power_valid hd),block_succ]

theorem iter_bounded {l b a : Code} (hl : ok l=true) (hb : ok b=true) (ha : ok a=true)
    (lt : a ≺ evaluateJ (plus l one) b) (m : ℕ) (hm : cost a+4≤m) :
    a ≺ (evaluateJ l)^[2^(m+1)] b := by
  have large : m+2 ≤ 2^(m+1) := Nat.lt_two_pow_self (n := m+1)
  by_cases ln : l=.zero
  · subst l
    rw [plus_zero_left,j_unfold,if_neg one_nz,if_pos rfl] at lt
    exact less_of_lt_of_le (tower_cofinal b hb a ha lt)
      (j_iter_mono rfl hb (by omega))
  rw [j_succ_target hl ln] at lt
  let d := pred1 l
  let t := plus (next b) (power (plus d one))
  have hd : ok d=true := (pred_spec hl ln).1
  have vnb := nextEpsilonIndex_valid b hb
  have vt : ok t=true := plus_valid _ _ vnb (power_valid (plus_valid _ _ hd oneCode_valid))
  have tlast : lastExp t = plus d one := (last_plus (power_ne_zero _) _).trans (last_power _)
  have lim : .zero ≺ lastExp t := by
    rw [tlast]
    exact zero_lt (plus_ne_zero (.inr one_nz))
  have bound : next a ≺ t := next_lt_of_limit ha vt lim lt
  have va := nextEpsilonIndex_valid a ha
  have c := cost_next a
  by_cases l1 : l=one
  · subst l
    have dz : d=.zero := if_pos rfl
    have be : next a ≺ plus (next b) (block .zero (m+1)) := by
      unfold t at bound
      rw [dz] at bound
      exact bounded_cut vnb va rfl bound _ (by omega)
    have xp : a ≺ (evaluateJ one)^[m+2] b := by
      rw [show m+2=m+1+1 from rfl,iter_one b hb]
      exact (less_eps_iff_nextEpsilonIndex _ _ ha (plus_valid _ _ vnb (block_valid rfl _))).2 (le_of_less be)
    exact less_of_lt_of_le xp (j_iter_mono oneCode_valid hb large)
  · have be := bounded_cut vnb va hd bound (m+1) (by omega)
    have xp : a ≺ (evaluateJ l)^[m+1] b := by
      rw [iter_high hl hb ln l1]
      exact (less_eps_iff_nextEpsilonIndex _ _ ha (plus_valid _ _ vnb (block_valid hd _))).2 (le_of_less be)
    exact less_of_lt_of_le xp (j_iter_mono hl hb (by omega))

theorem cut_head_below {c e : Code} (hc : ok c=true) (en : e≠.zero)
    (lt : c ≺ power e) : c.head ≺ e := by
  by_cases cn : c=.zero
  · subst c; exact zero_lt en
  · exact (lt_leaf_iff hc cn).1 lt

theorem j_limit_transfer {l b a k : Code} (hl : ok l=true) (hb : ok b=true) (ha : ok a=true)
    (lim : .zero ≺ lastExp l) (hk : ok k=true) (kl : k ≺ l)
    (h : a ≺ evaluateJ l b)
    (supplier : ∀ z, ok z=true → z ≺ l → cost z≤cost a+7 → z ≺ k) :
    a ≺ evaluateJ k b := by
  have hl0 : l≠.zero := by intro e; subst l; rw [lastExp] at lim; simp [less] at lim
  have hl1 : l≠one := by intro e; rw [e,last_one,less] at lim; contradiction
  have lpred := pred_of_limit hl lim
  rw [j_unfold,if_neg hl0,if_neg hl1,←prev_eq hl1,lpred] at h
  let t := plus (next b) (power l)
  have vb := nextEpsilonIndex_valid b hb
  have va := nextEpsilonIndex_valid a ha
  have vt := plus_valid _ _ vb (power_valid hl)
  have e : .zero ≺ lastExp t := by
    have z := (last_plus (power_ne_zero l) (next b)).trans (last_power l)
    rw [z]
    exact zero_lt hl0
  have challenge := next_lt_of_limit ha vt e h
  obtain ⟨c,hc,cl,cs,use⟩ := cut (next b) (next a) l vb va hl challenge
  have cL := cut_head_below hc hl0 cl
  let z := plus c.head one
  have vz : ok z=true := plus_valid _ _ (head_valid hc) oneCode_valid
  have zl : z ≺ l := no_succ_to hl (head_valid hc) lim cL
  have zcost : cost z≤cost a+7 := by
    have h := cost_succ c.head
    have g := cost_head c
    have r := cost_next a
    unfold z
    omega
  have zk := supplier z vz zl zcost
  have kn := ne_zero_of_less zk
  have k1 : k≠one := by
    intro eq
    rw [eq] at zk
    have bad := less_of_lt_of_le zk (le_oneCode_of_ne_zero vz (plus_ne_zero (.inr one_nz)))
    rw [less_irrefl] at bad
    contradiction
  have kp1 := pred_lt hk hl kn hl0 kl
  rw [lpred] at kp1
  have vp := (pred_spec hk kn).1
  have kp2 : c.head ≺ pred1 k := by
    apply (plus_lt_right_iff oneCode_valid (head_valid hc) vp).1
    rw [(pred_spec hk kn).2]
    exact less_of_le_of_lt (one_plus_bound _ (head_valid hc)) zk
  have powerlo := power_lt kp1
  have powhi : c ≺ power (pred1 k) := by
    by_cases cz : c=.zero
    · subst c; exact zero_lt (power_ne_zero _)
    · exact (lt_leaf_iff hc cz).2 kp2
  have q := use _ (power_valid vp) powerlo powhi
  rw [j_unfold,if_neg kn,if_neg k1,←prev_eq k1]
  exact (less_eps_iff_nextEpsilonIndex _ _ ha (plus_valid _ _ vb (power_valid vp))).2 (le_of_less q)

/-- A uniform finite budget; the larger constants allow for adding a
successor to a challenge index at any nested unit gate. -/
def height : U → ℕ
  | .nil => 0
  | .child i k => height i+height k+1
  | .unit i k => height i+height k+1

theorem e_cofinal (u : U) (lim : u.Lim) (a : Code) (ha : ok a=true)
    (lt : a ≺ normalizeU u) (m : ℕ) (bound : cost a + 8*height u + 4 ≤ m) :
    a ≺ normalizeU (u.E (m+1)) := by
  induction u generalizing a with
  | nil => exact lim.elim
  | child i k _ ih =>
    rcases U.leaf_or_lim lim.1 lim.2 with ⟨e,rfl⟩|lk
    · change a ≺ plus (normalizeU i) (power (plus (normalizeU e) one)) at lt
      change a ≺ normalizeU (U.rep (2^(m+1)) i e)
      rw [norm_rep]
      have hi := Nat.lt_two_pow_self (n:=m+1)
      exact bounded_cut (norm_valid _) ha (norm_valid _) lt _ (by omega)
    · change a ≺ plus (normalizeU i) (power (normalizeU k)) at lt
      obtain ⟨c,hc,cl,cs,own⟩ := cut (normalizeU i) a (normalizeU k)
        (norm_valid i) ha (norm_valid k) lt
      have challenge := cut_head_below hc (norm_nonzero lim.1) cl
      have sub : cost c.head +8*height k+4≤m := by
        have h := cost_head c
        simp only [height] at bound
        omega
      have h := ih lk c.head (head_valid hc) challenge sub
      rw [U.E_child_of_lim (m+1) i lk]
      change a ≺ plus (normalizeU i) (power (normalizeU (k.E (m+1))))
      refine own _ (power_valid (norm_valid _)) (power_lt (norm_E_lt k (m+1) lk)) ?_
      by_cases cz : c=.zero
      · subst c; exact zero_lt (power_ne_zero _)
      · exact (lt_leaf_iff hc cz).2 h
  | unit i l _ ih =>
    rcases U.leaf_or_lim lim.1 lim.2 with ⟨e,rfl⟩|ll
    · change a ≺ evaluateJ (plus (normalizeU e) one) (normalizeU i) at lt
      change a ≺ normalizeU (U.repUnit (2^(m+1)) i e)
      rw [repUnit_norm]
      exact iter_bounded (norm_valid e) (norm_valid i) ha lt m (by omega)
    · change a ≺ evaluateJ (normalizeU l) (normalizeU i) at lt
      rw [U.E_unit_of_lim (m+1) i ll]
      change a ≺ evaluateJ (normalizeU (l.E (m+1))) (normalizeU i)
      refine j_limit_transfer (norm_valid l) (norm_valid i) ha (norm_limit ll)
        (norm_valid _) (norm_E_lt l (m+1) ll) lt ?_
      intro z hz zl zcost
      apply ih ll z hz zl
      simp only [height] at bound
      omega

open UnitForestCompressedPrimitive (enc enc_eps enc_node normC normC_exact lessC lessC_exact admissibleC admissibleC_exact
  coeffC coeffC_primitive)
open UnitForestNumericCalls (encode node tag init last tag_node init_node last_node node_ne_zero
  init_lt last_lt node_primitive tag_primitive init_primitive last_primitive)
open UnitForestNumericNormalization (codeFold codeFold_zero codeFold_node codeFold_primitive)

theorem pair_sum (a b : ℕ) : a+b≤Nat.pair a b := by
  by_cases h : a<b
  · rw [Nat.pair,if_pos h]
    have bpos : 0<b := by omega
    have k := Nat.mul_le_mul_right b (show 1≤b by omega)
    omega
  · rw [Nat.pair,if_neg h]
    omega

theorem node_sum (t i k : ℕ) : i+k+1 ≤ node t i k := by
  have h := pair_sum i k
  have g := pair_sum t (Nat.pair i k)
  change _ ≤ Nat.pair t (Nat.pair i k)+1
  omega

theorem height_enc (u : U) : height u ≤ encode u := by
  induction u with
  | nil => rfl
  | child i k hi hk =>
    exact (by simp only [height]; omega : height (.child i k) ≤ encode i+encode k+1).trans (node_sum 1 _ _)
  | unit i k hi hk =>
    exact (by simp only [height]; omega : height (.unit i k) ≤ encode i+encode k+1).trans (node_sum 2 _ _)

theorem cost_enc (a : Code) : cost a ≤ enc a := by
  induction a with
  | zero => rfl
  | eps i ih =>
    have h := node_sum 1 (enc i) 0
    simp only [cost,enc_eps]
    omega
  | node e n r ihE ihR =>
    have h := node_sum 3 n (enc r)
    have hh := node_sum 2 (enc e) (node 3 n (enc r))
    simp only [cost,enc_node]
    omega

def boundC (p x : ℕ) : ℕ := x + 8*p + 4

theorem boundC_primitive : Primrec₂ boundC :=
  (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd
    (Primrec.nat_mul.comp (Primrec.const 8) Primrec.fst)) (Primrec.const 4)).to₂

theorem coded_cofinal {u : U} (lim : u.Lim) {x : ℕ} (hx : admissibleC x)
    (lt : lessC x (normC (encode u))=true) :
    lessC x (normC (encode (u.E (boundC (encode u) x+1))))=true := by
  obtain ⟨a,ha,rfl⟩ := (admissibleC_exact x).1 hx
  rw [normC_exact,lessC_exact] at lt ⊢
  apply e_cofinal u lim a ha lt
  unfold boundC
  have h := cost_enc a
  have k := height_enc u
  omega

def challengeIndex (p x : ℕ) : ℕ :=
  if tag p=1 ∧ last p=0 then 0 else boundC p x

theorem challengeIndex_primitive : Primrec₂ challengeIndex :=
  (Primrec.ite
    ((Primrec.eq.comp (tag_primitive.comp Primrec.fst) (Primrec.const 1)).and
      (Primrec.eq.comp (last_primitive.comp Primrec.fst) (Primrec.const 0)))
    (Primrec.const 0) boundC_primitive).to₂

open UnitForestNumericCalls (unitCall edgeCode edgeCode_spec good_encode)

theorem ready_literal_reply {u : U} (st : u.steps=0) {x : ℕ} (hx : admissibleC x)
    (lt : lessC x (normC (encode u))=true) :
    ∃ q, edgeCode (encode u) (challengeIndex (encode u) x) q=true ∧
      UnitForestNumericCalls.good q=true ∧ lessC (normC q) x=false := by
  have lim_reply (h : u.Lim) (run : unitCall u (challengeIndex (encode u) x) = some (u.E (boundC (encode u) x+1))) :
      ∃ q, edgeCode (encode u) (challengeIndex (encode u) x) q=true ∧
        UnitForestNumericCalls.good q=true ∧ lessC (normC q) x=false := by
    refine ⟨encode (u.E (boundC (encode u) x+1)),(edgeCode_spec ..).2 ⟨u,_,rfl,rfl,run⟩,good_encode _,?_⟩
    have hlt := coded_cofinal h hx lt
    obtain ⟨a,_,rfl⟩ := (admissibleC_exact x).1 hx
    rw [normC_exact,lessC_exact] at hlt ⊢
    exact less_asymm _ _ hlt
  cases u with
  | nil =>
    rw [normC_exact] at lt
    obtain ⟨a,_,rfl⟩ := (admissibleC_exact x).1 hx
    rw [lessC_exact,UnitForestNormalization.normalizeU,less_zero_right] at lt
    contradiction
  | child i k =>
    cases k with
    | nil =>
      have run : unitCall (.child i .nil) (challengeIndex (encode (.child i .nil)) x) = some i := by
        simp [unitCall,challengeIndex,encode,U.steps]
      refine ⟨encode i,(edgeCode_spec ..).2 ⟨_,i,rfl,rfl,run⟩,good_encode _,?_⟩
      obtain ⟨a,ha,rfl⟩ := (admissibleC_exact x).1 hx
      rw [normC_exact,lessC_exact] at lt ⊢
      change a ≺ plus (normalizeU i) one at lt
      exact (not_less_iff_le (norm_valid i) ha).2 ((le_iff_before_succ ha (norm_valid i)).1 lt)
    | child e r =>
      have eq : challengeIndex (encode (.child i (.child e r))) x=boundC (encode (.child i (.child e r))) x := by
        simp [challengeIndex,encode]
      exact lim_reply ⟨by simp,st⟩ (by simp [eq,unitCall,st])
    | unit e r =>
      have eq : challengeIndex (encode (.child i (.unit e r))) x=boundC (encode (.child i (.unit e r))) x := by
        simp [challengeIndex,encode]
      exact lim_reply ⟨by simp,st⟩ (by simp [eq,unitCall,st])
  | unit i l =>
    have ln : l≠.nil := by rintro rfl; simp [U.steps] at st
    have eq : challengeIndex (encode (.unit i l)) x=boundC (encode (.unit i l)) x := by
      simp [challengeIndex,encode]
    exact lim_reply ⟨ln,(U.steps_unit_of_ne ln).symm.trans st⟩ (by simp [eq,unitCall,st])

end LogicUnity.CrossRepo.UnitForestSyntacticCofinal
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticCofinal.cut
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticCofinal.bounded_cut
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticCofinal.iter_bounded
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticCofinal.j_limit_transfer
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticCofinal.e_cofinal
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticCofinal.boundC_primitive
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticCofinal.challengeIndex_primitive
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticCofinal.coded_cofinal
#print axioms LogicUnity.CrossRepo.UnitForestSyntacticCofinal.ready_literal_reply
