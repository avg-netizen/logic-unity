import LogicUnity.CrossRepo.RealizeTapePointwiseInside

/-!
# Strictness at the square bound

A mover attaining equality at a square has a small representative at
that level. The numerical descent here uses the same finite chain as
the translated square bound.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open AppSingleLevelQiEvaluator (finite_gap)

variable {p q x y c i j n k N : ℕ} {f g : LTerm}

theorem erase (d : sigN N f < x) (l : x ≤ y) (b : y ≤ N)
    (full : ∀ j, x ≤ j → j < y → ∃ i, actN N f i = j) :
    evalL y f = evalL x f := by
  induction y,l using Nat.le_induction with
  | base => rfl
  | succ j l ih =>
    obtain ⟨i,e⟩ := full j l (Nat.lt_succ_self _)
    exact (unchanged (d.trans_le l) e b).trans (ih (by omega) (fun i a q => full i a (by omega)))

theorem at_most (l : x ≤ y) (h : evalL y f ≤ 2^x) : evalL y f = evalL x f :=
  (positiveResidue_identity (evalL_range y f).1 h).symm.trans
    (AppMovingObserver.evalL_residue l f)

theorem active_lt (g : LTerm) (b : y ≤ N) (d : sigN N f < y) :
    evalL y f < evalL y (.dot f g) := by
  obtain ⟨p,r⟩ := evalL_range y f
  obtain ⟨q,t⟩ := evalL_range y g
  have e := lt_of_le_of_ne r (mt (sigN_zero f b).mp d.not_ge)
  exact (value_range p r q t).2.2 e

theorem first_block (a : actN N (.dot f g) 0 = x)
    (b : actN N (.dot f g) x = 2*x) (u : 2*x < N) (d : sigN N f < x) :
    evalL (2*x) f = evalL x f := by
  have c : sigN N (.dot f g) < x := by
    apply lt_of_not_ge
    intro h
    have := actN_fix (by omega : 0 < sigN N (.dot f g))
    omega
  have t : evalL (2*x) (.dot f g) = evalL x (.dot f g) := by
    refine erase c (by omega) u.le ?_
    intro i l e
    exact ⟨i-x,(shift_interval a b u (by omega)).trans (Nat.add_sub_of_le l)⟩
  exact at_most (by omega) (((active_lt g u.le (by omega)).trans_eq t).le.trans
    (evalL_range x _).2)

theorem stretch_step (v : actN N f (2^(n+1)) < N) :
    2 * actN N f (2^n) ≤ actN N f 0 + actN N f (2^(n+1)) := by
  have b : 2^(n+1) < N := lt_of_not_ge fun e => v.ne (actN_sat e _)
  have l := Nat.two_pow_pos n
  have d := Nat.pow_lt_pow_right (a:=2) (by decide) (Nat.lt_succ_self n)
  have p := (jump_pow n).transport l d b v
  exact RealizeTapeGaps.triple (actN_strict_active l
    ((actN_mono N _ (Nat.zero_le _)).trans_lt v)) p

theorem stretch (l : actN N f 0 + q ≤ actN N f 1) (v : actN N f (2^n) < N) :
    actN N f 0 + 2^n*q ≤ actN N f (2^n) := by
  induction n with
  | zero => simpa using l
  | succ n ih =>
    have u := ih ((actN_mono N _ (Nat.pow_le_pow_right
      (show 0 < 2 by decide) (Nat.le_succ _))).trans_lt v)
    have m := stretch_step v
    conv_lhs => rw [pow_succ,Nat.mul_right_comm]
    omega

private theorem compressed (d : sigN N f < q) (a : actN N f 0 = 0)
    (l : q ≤ actN N f 1) (v : actN N f (2^n) < N) (u : actN N f (2^n) ≤ 2^n*q) :
    evalL (2^n*q) f ≤ 2^q := by
  induction n with
  | zero => simpa using (evalL_range q f).2
  | succ n ih =>
    have b : 2^(n+1) < N := lt_of_not_ge fun e => v.ne (actN_sat e _)
    have t := Nat.pow_lt_pow_right (a:=2) (by decide) (Nat.lt_succ_self n)
    have r := (actN_mono N f t.le).trans_lt v
    have s := stretch (show actN N f 0 + q ≤ actN N f 1 by omega) r
    have z := stretch_step v
    have p : 2^(n+1)*q = 2*(2^n*q) := by rw [pow_succ];ring
    rw [p] at u ⊢
    have q₀ : q ≤ 2^n*q := Nat.le_mul_of_pos_left q (Nat.two_pow_pos _)
    have e : actN N f (2^n) = 2^n*q := by omega
    have e' : actN N f (2^(n+1)) = 2*(2^n*q) := by omega
    obtain ⟨g,_,c,h⟩ := (triple_iff (N:=N) (by omega) (t.trans b) b).mp (jump_pow n)
    have c' := actN_app N f g 0
    have h' := actN_app N f g (2^n)
    rw [a,c,e] at c'
    rw [e,h,e'] at h'
    rw [first_block c' h' (e'.symm.trans_lt v) (d.trans_le q₀)]
    exact ih r e.le

theorem small_lift (r : Returns (2^n) 1) (f : LTerm) (u : sigN N f < 2^n)
    (l : actN N f 0 < 2^n) (v : actN N f (2^n) < N) (e : actN N f (2^n) ≤ 2^n*2^n) :
    evalL (2^n*2^n) f ≤ 2^(2^n) := by
  have b : 2^n < N := lt_of_not_ge fun e => v.ne (actN_sat e _)
  have q := (Slide.zero (2^n)).square r f (by simpa using u) (by simpa using l)
    (by simpa using v)
  rw [Nat.zero_add,Nat.zero_add] at q
  have w := q.trans_lt v
  by_cases a : actN N f 0 = 0 ∧ 2^n ≤ actN N f 1
  · exact compressed u a.1 a.2 v e
  have step : ∃ g, sigN N (.dot f g) < 2^n ∧ 0 < sigN N (.dot f g) ∧
      actN N (.dot f g) (2^n) ≤ actN N f (2^n) := by
    rcases lt_or_ge (actN N f 1) (2^n) with d|d
    · obtain ⟨i,j,h,i',j',s,c,t⟩ := r.cross b u d
      obtain ⟨g,gc,_,gy⟩ := (triple_iff (by omega) (by omega) b).mp t
      have m : sigN N (.dot f g) = actN N f i := by rw [sigN_app,gc]
      have k := actN_strict_active (by omega : 0 < i) (l.trans b)
      exact ⟨g,m.trans_lt s,by omega,(actN_mono N _ c).trans_eq (by rw [actN_app,gy])⟩
    have t : Triple 0 1 (2^n) := (jump_pow 0).raise (by decide) (by decide) r.lt
    obtain ⟨g,gc,_,gy⟩ := (triple_iff (by omega) (by omega) b).mp t
    have m : sigN N (.dot f g) = actN N f 0 := by rw [sigN_app,gc]
    exact ⟨g,m.trans_lt l,by omega,(actN_mono N _ d).trans_eq (by rw [actN_app,gy])⟩
  obtain ⟨g,d,t,z⟩ := step
  have y := (Nat.le_mul_of_pos_left (2^n) (Nat.two_pow_pos n))
  exact (active_lt g w.le (u.trans_le y)).le.trans
    (small_lift r (.dot f g) d ((actN_fix t).trans_lt (Nat.two_pow_pos _))
      (z.trans_lt v) (z.trans e))
termination_by 2^(2^n) - evalL (2^n) f
decreasing_by
  apply active_application_depth
  exact mt (sigN_zero f b.le).mp u.not_ge

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.stretch
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.small_lift
