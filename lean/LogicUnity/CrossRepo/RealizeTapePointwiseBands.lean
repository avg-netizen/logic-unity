import LogicUnity.CrossRepo.RealizeTapePointwiseScale

/-!
# Sharp barriers at dyadic endpoints in aligned exponent blocks

A return chain with dyadic start and end bounds motions in exponent
coordinates. At the end of an aligned block, displacement of a point
strictly below the endpoint, while fixing zero, forces at least the
same displacement on exponents as doubling forces on ordinary indices.
The alignment of the endpoint is also necessary.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical

variable {p q c n k i j x y N : ℕ} {f : LTerm}

theorem pow_lt (l : i < j) : 2^i < 2^j := Nat.pow_lt_pow_right (by decide) l

theorem pow_le (l : i ≤ j) : 2^i ≤ 2^j := Nat.pow_le_pow_right (by decide) l

theorem exp_lt (l : 2^i < 2^j) : i < j := lt_of_not_ge fun e => l.not_ge (pow_le e)

theorem exp_le (l : 2^i ≤ 2^j) : i ≤ j := le_of_not_gt fun e => l.not_gt (pow_lt e)

theorem growth_pow (a : actN N f 0 = 0) (u : 2^i ≤ actN N f (2^p))
    (v : actN N f (2^(p+n)) < N) : 2^(i+n) ≤ actN N f (2^(p+n)) := by
  rw [pow_add,Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ u).trans (growth a v)

theorem Returns.band (h : Returns (2^(p+n)) (2^p)) (f : LTerm)
    (a : actN N f 0 = 0) (d : sigN N f < 2^(p+n)) (v : actN N f (2^(p+n)) < N) :
    2^(p+n+n) ≤ actN N f (2^(p+n)) := by
  have b : 2^(p+n) < N := lt_of_not_ge fun e => v.ne (actN_sat e _)
  rcases lt_or_ge (actN N f (2^p)) (2^(p+n)) with g|g
  · obtain ⟨i,j,l,t,r,u,j',w⟩ := h.cross b d g
    obtain ⟨e,k,_,s⟩ := (triple_iff (t.trans (r.trans b)) (r.trans b) b).mp w
    have c : sigN N (.dot f e) = actN N f i := by rw [sigN_app,k]
    have z := (Nat.two_pow_pos _).trans_le l
    have pos := a.symm.trans_lt (actN_strict_active z (a.trans_lt (Nat.two_pow_pos _ |>.trans b)))
    have y := (actN_mono N (.dot f e) j').trans_eq (by rw [actN_app,s])
    exact (h.band _ (actN_fix (pos.trans_eq c.symm)) (c.trans_lt u) (y.trans_lt v)).trans y
  exact growth_pow a g v
termination_by 2^(2^(p+n)) - evalL (2^(p+n)) f
decreasing_by
  apply active_application_depth
  exact mt (sigN_zero f b.le).mp d.not_ge

theorem Returns.band_cross (h : Returns y c) (r : Returns (2^(p+n)) (2^p))
    (a : 0 < c) (l : c < 2^(p+n)) (u : 2^(p+n) < y) : 2^(p+n+n) ≤ y := by
  induction h with
  | last => omega
  | @step c x y d t h ih =>
    rcases lt_or_ge x (2^(p+n)) with w|w
    · exact ih (a.trans d) w u
    obtain ⟨e,k,_,s⟩ := (triple_iff (N:=y+1) (by omega) (Nat.lt_succ_of_lt h.lt)
      (Nat.lt_succ_self _)).mp t
    have v := (actN_mono _ _ w).trans_eq s
    exact (r.band _ (actN_fix (a.trans_eq k.symm)) (k.trans_lt l) (Nat.lt_succ_of_le v)).trans v

theorem Returns.exp_dvd {n : ℕ} (h : Returns (2^y) (2^c)) (l : c+2^n < y) :
    2^(n+1) ∣ y := by
  have w : 2^n ∣ y := by
    cases n with
    | zero => exact one_dvd _
    | succ n =>
      have := pow_le (Nat.le_succ n)
      exact Returns.exp_dvd (n:=n) h (by omega)
  obtain ⟨k,e⟩ := w
  rcases show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega with a|a
  · exact ⟨k/2,by rw [pow_succ,Nat.mul_assoc];exact e.trans (congrArg (2^n * ·) a)⟩
  let z := 2^(n+1)*(k/2)
  have b : y = z+2^n := by
    unfold z
    rw [pow_succ,Nat.mul_assoc,←Nat.mul_succ,Nat.succ_eq_add_one,←a]
    exact e
  have d : 2^(n+1) ∣ z := dvd_mul_right ..
  have u := Nat.le_of_dvd (by omega : 0 < z) d
  have t := (Scale.divides (Nat.dvd_sub d (dvd_refl _))).returns
  have g := exp_le (h.band_cross t (Nat.two_pow_pos _) (pow_lt (by omega))
    (pow_lt (by have := Nat.two_pow_pos n;omega)))
  rw [pow_succ] at g u
  omega
termination_by n

theorem scaled_returns_iff : Returns (2^(p+2^n)) (2^p) ↔ 2^n ∣ p := by
  refine ⟨fun h => ?_,fun d => (Scale.divides d).returns⟩
  cases n with
  | zero => exact one_dvd _
  | succ n =>
    have u := pow_lt (Nat.lt_succ_self n)
    exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr (h.exp_dvd (by omega))

theorem scale_iff : Scale p (2^n) ↔ 2^n ∣ p :=
  ⟨fun s => scaled_returns_iff.mp s.returns,Scale.divides⟩

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Returns.band
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Returns.exp_dvd
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.scaled_returns_iff
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.scale_iff
