import LogicUnity.CrossRepo.RealizeTapeGaps

/-!
# Detecting doublings by chains of triples with a common endpoint

The finite-table induction follows Randall Dougherty, *Critical points in
an algebra of elementary embeddings, II*, Theorem 3.1,
https://arxiv.org/pdf/math/9503204#page=10.

We work at a single cap. A chain may have arbitrary intermediate
indices. The key descent only needs consecutive triples ending at a
common index and the last unit interval. This also gives a converse
criterion for recognizing the powers of two by such chains.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical
open AppFiniteCriticalAction RealizeRowSolver RealizeFiniteOrbits
open AppSingleLevelQiEvaluator (finite_gap)

variable {c x y z i j n N : ℕ} {f g : LTerm}

def Triple (c x y : ℕ) : Prop := (witness [c,x,y] 1).isSome = true

theorem triple_iff (cN : c < N) (xN : x < N) (yN : y < N) :
    Triple c x y ↔ ∃ w, sigN N w = c ∧ actN N w c = x ∧ actN N w x = y := by
  unfold Triple
  rw [witness_at (N:=N) (by simp [cN,xN,yN])]
  constructor
  · rintro ⟨w,⟨_,a⟩,b⟩
    exact ⟨w,a,b 0 (by simp),b 1 (by simp)⟩
  · rintro ⟨w,a,b,d⟩
    refine ⟨w,⟨by simp,a⟩,?_⟩
    intro i l
    change i+1 < 3 at l
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact b
    · exact d

theorem Triple.transport (t : Triple c x y) (cx : c < x) (xy : x < y) (b : y < N)
    (a : actN N f y < N) : Triple (actN N f c) (actN N f x) (actN N f y) := by
  obtain ⟨w,d,e,h⟩ := (triple_iff (cx.trans (xy.trans b)) (xy.trans b) b).mp t
  exact (triple_iff ((actN_mono N f (cx.trans xy).le).trans_lt a)
    ((actN_mono N f xy.le).trans_lt a) a).mpr
    ⟨.dot f w,by rw [sigN_app,d],by rw [actN_app,e],by rw [actN_app,h]⟩

/-- Start at c. Each step to x carries a witness c ↦ x ↦ y.
The last start is the immediate predecessor of y. -/
inductive Returns : ℕ → ℕ → Prop
  | last {c : ℕ} : Returns (c+1) c
  | step {c x y : ℕ} : c < x → Triple c x y → Returns y x → Returns y c

theorem Returns.lt (h : Returns y c) : c < y := by
  induction h with
  | last => omega
  | step l _ _ ih => exact l.trans ih

theorem Returns.transport (h : Returns y c) (b : y < N) (a : actN N f y < N)
    (last : actN N f (y-1) + 1 = actN N f y) :
    Returns (actN N f y) (actN N f c) := by
  induction h with
  | @last c =>
    rw [Nat.add_sub_cancel] at last
    rw [← last]
    exact .last
  | @step c x y l t h ih =>
    exact .step (actN_strict_active l ((actN_mono N f (l.trans h.lt).le).trans_lt a))
      (t.transport l h.lt b a) (ih b a last)

/-- Locate the crossing of y by following the chain. -/
theorem Returns.cross (h : Returns y c) (b : y < N) (d : sigN N f < y)
    (a : actN N f c < y) :
    ∃ i j, c ≤ i ∧ i < j ∧ j < y ∧ actN N f i < y ∧ y ≤ actN N f j ∧ Triple i j y := by
  induction h with
  | @last c =>
    have p := actN_moves (d.trans b)
    have q := finite_gap f (show sigN N f ≤ c by omega) (a.trans b)
    omega
  | @step c x y l t h ih =>
    rcases lt_or_ge (actN N f x) y with r|r
    · obtain ⟨i,j,e,k⟩ := ih b d r
      exact ⟨i,j,l.le.trans e,k⟩
    · exact ⟨c,x,le_rfl,l,h.lt,a,r,t⟩

/-- A change of row that strictly increases its value in table y.
The new critical point is still below y, and the new image of y
cannot exceed the old one. -/
theorem Returns.descend (h : Returns y c) (b : y < N) (d : sigN N f < y)
    (a : actN N f c < y) :
    ∃ g, sigN N (.dot f g) < y ∧ actN N (.dot f g) y ≤ actN N f y := by
  obtain ⟨i,j,_,l,t,u,r,p⟩ := h.cross b d a
  obtain ⟨g,gc,_,gy⟩ := (triple_iff (l.trans (t.trans b)) (t.trans b) b).mp p
  refine ⟨g,by rwa [sigN_app,gc],?_⟩
  have q := actN_mono N (.dot f g) r
  rwa [actN_app,gy] at q

theorem shift_interval (p : actN N f 0 = y) (q : actN N f y = 2*y) (b : 2*y < N)
    (l : i ≤ y) : actN N f i = y+i := by
  have hi := q.trans_lt b
  have a := finite_gap f l hi
  have d := finite_gap f (Nat.zero_le i) ((actN_mono N f l).trans_lt hi)
  omega

/-- A visible image at a level above the critical point forces a
zero bit at that level of the row address. -/
theorem unchanged (a : sigN N f < j) (v : actN N f i = j) (b : j < N) :
    evalL (j+1) f = evalL j f := by
  have e : evalL (j+1) (.dot f (dyadic i)) = 2^j := by
    have r := sigN_project (N:=N) (M:=j+1) b (.dot f (dyadic i))
    change sigN (j+1) (.dot f (dyadic i)) = min (j+1) (actN N f i) at r
    rw [v,min_eq_right (Nat.le_succ j)] at r
    obtain ⟨l,h⟩ := evalL_range (j+1) (.dot f (dyadic i))
    have u : evalL (j+1) (.dot f (dyadic i)) ≠ 2^(j+1) := by
      exact mt (sigN_zero _ le_rfl).mp (by rw [r];omega)
    have d := (sigN_at_table (.dot f (dyadic i)) (Nat.le_succ j)).mp r.ge
    obtain ⟨m,hm⟩ := d
    have ml : 0 < m := by
      by_contra! k
      rw [Nat.eq_zero_of_le_zero k,Nat.mul_zero] at hm
      exact l.ne' hm
    have mu : m < 2 := by
      by_contra! k
      have g := Nat.mul_le_mul_left (2^j) k
      rw [←pow_succ,←hm] at g
      exact u (le_antisymm h g)
    rw [hm,show m = 1 by omega,Nat.mul_one]
  obtain ⟨p,h⟩ := evalL_range (j+1) f
  have s := lt_of_le_of_ne h (mt (sigN_zero f b).mp (by omega))
  have m : evalL (j+1) f < 2^j := by
    rw [←e]
    obtain ⟨l,u⟩ := evalL_range (j+1) (dyadic i)
    exact (value_range p h l u).2.2 s
  exact (positiveResidue_identity p m.le).symm.trans (evalL_proj j f)

/-- For *any* chain from zero, every mover below the endpoint
at least doubles it. Equality requires the small numerical lift. -/
theorem Returns.barrier (h : Returns y 0) (f : LTerm) (b : 2*y < N)
    (u : sigN N f < y) :
    2*y ≤ actN N f y ∧ (2^y < evalL (2*y) f → 2*y < actN N f y) := by
  have yn : y < N := by omega
  by_cases e : actN N f 0 < y
  · obtain ⟨g,d,l⟩ := h.descend yn u e
    have v := h.barrier (.dot f g) b d
    refine ⟨v.1.trans l,fun r => (v.2 (r.trans ?_)).trans_le l⟩
    obtain ⟨fp,fb⟩ := evalL_range (2*y) f
    obtain ⟨gp,gb⟩ := evalL_range (2*y) g
    have t : evalL (2*y) f ≠ 2^(2*y) := mt (sigN_zero f b.le).mp (by omega)
    exact (value_range fp fb gp gb).2.2 (lt_of_le_of_ne fb t)
  rcases lt_or_ge (2*y) (actN N f y) with r|r
  · exact ⟨r.le,fun _ => r⟩
  have t := finite_gap f (Nat.zero_le y) (r.trans_lt b)
  have p : actN N f 0 = y := by omega
  have q : actN N f y = 2*y := by omega
  have eq (j : ℕ) (lo : y ≤ j) (hi : j ≤ 2*y) : evalL j f = evalL y f := by
    induction j,lo using Nat.le_induction with
    | base => rfl
    | succ j l ih =>
      have v := shift_interval p q b (show j-y ≤ y by omega)
      rw [Nat.add_sub_of_le l] at v
      exact (unchanged (u.trans_le l) v (by omega)).trans (ih (by omega))
  refine ⟨q.ge,fun k => ?_⟩
  rw [eq (2*y) (by omega) le_rfl] at k
  exact ((evalL_range y f).2.not_gt k).elim
termination_by 2^y - evalL y f
decreasing_by
  apply active_application_depth
  exact mt (sigN_zero f yn.le).mp u.not_ge


theorem numeral_at (p : 0 < x) (b : x ≤ 2^N) :
    evalL N (shiftWord (x-1)) = x := by
  rw [shiftWord_eval,Nat.sub_add_cancel p,positiveResidue_identity p b]

theorem power_image (iN : i ≤ N) (jN : j < N)
    (e : value (2^N) (evalL N f) (2^i) = 2^j) : actN N f i = j := by
  have s : evalL N (.dot f (dyadic i)) = 2^j := by
    change value (2^N) (evalL N f) (evalL N (dyadic i)) = _
    rw [dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _)
      (Nat.pow_le_pow_right (by decide) iN),e]
  have a := (sigN_at_table (.dot f (dyadic i)) jN.le).mpr (s ▸ dvd_refl _)
  have d := mt (sigN_at_table (.dot f (dyadic i)) jN).mp (by
    rw [s]
    exact Nat.not_dvd_of_pos_of_lt (Nat.two_pow_pos _) (Nat.pow_lt_pow_right
      (by decide) (Nat.lt_succ_self _)))
  unfold actN
  omega

theorem Returns.period (h : Returns y 0) (l : 2^y < x) (b : x < 2^(2*y))
    (d : ¬ 2^y ∣ x) {p : ℕ} (e : FirstHit (2^(2*y+1)) x p) : p ∣ 2^y := by
  let a := shiftWord (x-1)
  have xp := (Nat.two_pow_pos _).trans l
  have xn := b.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have r : evalL (2*y+1) a = x := numeral_at xp xn.le
  have v : sigN (2*y+1) a < y := by
    exact lt_of_not_ge (mt (sigN_at_table a (by omega : y ≤ 2*y+1)).mp (by rwa [r]))
  have lt := (h.barrier a (Nat.lt_succ_self _) v).2
    (l.trans_eq (numeral_at xp b.le).symm)
  have m := (sigN_zero (.dot a (dyadic y)) le_rfl).mpr lt
  have u : 2^y ≤ 2^(2*y+1) := Nat.pow_le_pow_right (by decide) (by omega)
  change value (2^(2*y+1)) (evalL (2*y+1) a) (evalL (2*y+1) (dyadic y)) = _ at m
  rw [r,dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _) u] at m
  exact (hit_iff_dvd xp xn.le e (Nat.two_pow_pos _) u).mp m

theorem Returns.run (h : Returns y 0) (l : 0 < x) (d : 2^y ∣ x)
    (b : x + 2^y ≤ 2^(2*y)) (ip : 0 < i) (ib : i ≤ 2^y) :
    value (2^(2*y+1)) x i = x+i := by
  have yn := Nat.pow_lt_pow_right (a:=2) (by decide) (Nat.lt_succ_self (2*y))
  have xn : x < 2^(2*y+1) := by omega
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i = 0
    · subst i
      exact (value_source _).first l xn
    rw [(value_source _).next l xn (by omega) (by omega),ih (by omega) (by omega)]
    have xp : 0 < x+i := by omega
    have xN : x+i < 2^(2*y+1) := by omega
    obtain ⟨p,_,r⟩ := exists_first_hit xp xN
    have v := h.period (show 2^y < x+i by have := Nat.le_of_dvd l d;omega) (by omega)
      (fun q => (Nat.not_dvd_of_pos_of_lt (by omega : 0 < i) (by omega : i < 2^y))
        ((Nat.dvd_add_iff_right d).mpr q)) r
    exact (hits_first_iff_dvd xp xN r (by omega) (by omega)).mpr (by
      rw [Nat.add_sub_cancel]
      exact v.trans d)

theorem Returns.linear (h : Returns y 0) (ip : 0 < i) (ib : i ≤ 2^y) :
    value (2^(2*y+1)) (2^y-1) i = 2^y * i := by
  have p : 1 < 2^y := Nat.one_lt_two_pow (ne_of_gt h.lt)
  have u : 2^y < 2^(2*y+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i = 0
    · subst i
      rw [(value_source _).first (by omega) (by omega),Nat.sub_add_cancel p.le,Nat.mul_one]
    rw [(value_source _).next (by omega) (by omega) (by omega) (by omega),
      ih (by omega) (by omega),Nat.sub_add_cancel p.le,Nat.mul_succ]
    apply h.run (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) (dvd_mul_right _ _)
      _ (Nat.two_pow_pos _) le_rfl
    rw [←Nat.mul_succ,two_mul,pow_add]
    exact Nat.mul_le_mul_left _ ib

def jumpWord (y : ℕ) := shiftWord (2^y-1-1)

theorem Returns.actions (h : Returns y 0) :
    let N := 2*y+1
    let f := jumpWord y
    sigN N f = 0 ∧ actN N f 0 = y ∧ actN N f y = 2*y := by
  have p : 1 < 2^y := Nat.one_lt_two_pow (ne_of_gt h.lt)
  have u : 2^y < 2^(2*y+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have e : evalL (2*y+1) (jumpWord y) = 2^y-1 := numeral_at (by omega) (by omega)
  have a : actN (2*y+1) (jumpWord y) 0 = y := by
    apply power_image (by omega) (by omega)
    rw [e,pow_zero,h.linear Nat.one_pos p.le,Nat.mul_one]
  refine ⟨Nat.eq_zero_of_not_pos (fun b => h.lt.ne ((actN_fix b).symm.trans a)),a,?_⟩
  apply power_image (by omega) (by omega)
  rw [e,h.linear (Nat.two_pow_pos _) le_rfl,two_mul,pow_add]

theorem Returns.triple (h : Returns y 0) : Triple 0 y (2*y) := by
  apply (triple_iff (N:=2*y+1) (by omega) (by omega) (by omega)).mpr
  exact ⟨_,h.actions⟩

theorem Returns.upper (h : Returns y 0) : Returns (2*y) y := by
  obtain ⟨_,p,q⟩ := h.actions
  have r := shift_interval p q (Nat.lt_succ_self _) (Nat.sub_le y 1)
  have d := h.lt
  have a := h.transport (N:=2*y+1) (f:=jumpWord y) (by omega) (by omega) (by omega)
  rwa [p,q] at a

theorem Returns.double (h : Returns y 0) : Returns (2*y) 0 :=
  .step h.lt h.triple h.upper

theorem returns_pow (n : ℕ) : Returns (2^n) 0 := by
  induction n with
  | zero => exact .last
  | succ n ih =>
    rw [pow_succ,Nat.mul_comm]
    exact ih.double

theorem jump_pow (n : ℕ) : Triple 0 (2^n) (2^(n+1)) := by
  rw [pow_succ,Nat.mul_comm]
  exact (returns_pow n).triple

theorem Returns.no_cross (h : Returns y c) (d : Returns z 0) (l : c < z) (u : z < y) :
    2*z ≤ y := by
  induction h with
  | last => omega
  | @step c x y e t h ih =>
    rcases lt_or_ge x z with a|a
    · exact ih a u
    let N := 2*z+y+1
    obtain ⟨w,v,_,b⟩ := (triple_iff (N:=N) (by unfold N;omega)
      (by have := h.lt;unfold N;omega) (by unfold N;omega)).mp t
    have q := (d.barrier w (show 2*z < N by unfold N;omega) (v.trans_lt l)).1
    exact q.trans ((actN_mono N w a).trans_eq b)

/-- In particular no other endpoints admit even an irregular chain. -/
theorem returns_iff : Returns y 0 ↔ ∃ n : ℕ, y = 2^n := by
  constructor
  · intro h
    have p := h.lt
    refine ⟨y.log2,?_⟩
    rcases (Nat.log2_self_le p.ne').eq_or_lt with d|d
    · exact d.symm
    have q := h.no_cross (returns_pow y.log2) (Nat.two_pow_pos _) d
    have r : y < 2^(y.log2+1) := Nat.lt_log2_self
    rw [pow_succ] at r
    omega
  · rintro ⟨n,rfl⟩
    exact returns_pow n

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Returns.barrier
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Returns.linear
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.jump_pow
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.returns_iff

