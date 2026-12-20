import LogicUnity.CrossRepo.RealizeTapePointwisePrice

/-!
# Exponent bounds on translated blocks

An aligned interval of source addresses suffices to impose growth
on all their active images, including those above the interval.
The growth, square, and crossing inequalities below share one
origin p, fixed by the word.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical

variable {p x y c i j k n N : ℕ} {f : LTerm}

theorem Slide.exp_growth (s : Slide p (2^j)) (a : actN N f p = p) (l : i ≤ j)
    (u : p+2^k ≤ actN N f (p+2^i)) (v : actN N f (p+2^j) < N) :
    p+2^(k+(j-i)) ≤ actN N f (p+2^j) := by
  induction j,l using Nat.le_induction with
  | base => simpa using u
  | succ j l ih =>
    have b : p+2^(j+1) < N := lt_of_not_ge fun e => v.ne (actN_sat e _)
    have d := pow_lt (Nat.lt_succ_self j)
    have m := (actN_mono N f (Nat.add_le_add_left d.le p)).trans_lt v
    have w := ih (s.restrict d.le) m
    have e := Nat.two_pow_pos j
    have h := s.jump.transport (by omega) (by omega) b v
    rw [a] at h
    have g := RealizeTapeGaps.triple (a.symm.trans_lt
      (actN_strict_active (Nat.lt_add_of_pos_right e) (a.trans_lt (by omega)))) h
    rw [show k+(j+1-i) = k+(j-i)+1 by omega,pow_succ]
    omega

theorem Slide.band (s : Slide p (2^(i+n))) (h : Returns (2^(i+n)) (2^i)) (f : LTerm)
    (a : actN N f p = p) (d : sigN N f < p+2^(i+n)) (v : actN N f (p+2^(i+n)) < N) :
    p+2^(i+n+n) ≤ actN N f (p+2^(i+n)) := by
  have b : p+2^(i+n) < N := lt_of_not_ge fun e => v.ne (actN_sat e _)
  rcases lt_or_ge (actN N f (p+2^i)) (p+2^(i+n)) with g|g
  · obtain ⟨j,k,l,t,r,u,k',w⟩ := (s.returns h le_rfl).cross b d g
    obtain ⟨e,c,_,z⟩ := (triple_iff (t.trans (r.trans b)) (r.trans b) b).mp w
    have j' : sigN N (.dot f e) = actN N f j := by rw [sigN_app,c]
    have m := (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)).trans_le l
    have pos := a.symm.trans_lt (actN_strict_active m (a.trans_lt (m.trans (t.trans (r.trans b)))))
    have y := (actN_mono N (.dot f e) k').trans_eq (by rw [actN_app,z])
    exact (s.band h _ (actN_fix (pos.trans_eq j'.symm)) (j'.trans_lt u) (y.trans_lt v)).trans y
  simpa only [Nat.add_sub_cancel_left] using s.exp_growth a (Nat.le_add_right ..) g v
termination_by 2^(p+2^(i+n)) - evalL (p+2^(i+n)) f
decreasing_by
  apply active_application_depth
  exact mt (sigN_zero f b.le).mp d.not_ge

theorem Slide.bridge (s : Slide p (2^(i+n))) (h : Returns x c)
    (r : Returns (2^(i+n)) (2^i)) (b : x ≤ 2^(i+n))
    (l : p < actN N f (p+c)) (u : actN N f (p+c) < p+2^(i+n))
    (w : p+2^(i+n) ≤ actN N f (p+x-1)) (v : actN N f (p+x) < N) :
    p+2^(i+n+n) ≤ actN N f (p+x) := by
  have e : p+x < N := lt_of_not_ge fun g => v.ne (actN_sat g _)
  obtain ⟨j,k,d,t,z,j',k',a⟩ := (s.returns h b).cross_at u w
  obtain ⟨g,cg,_,m⟩ := (triple_iff (t.trans (z.trans e)) (z.trans e) e).mp a
  have c : sigN N (.dot f g) = actN N f j := by rw [sigN_app,cg]
  have d' : p < sigN N (.dot f g) := (l.trans_le (actN_mono _ _ d)).trans_eq c.symm
  have e' := (actN_mono N (.dot f g) k').trans_eq (by rw [actN_app,m])
  exact (s.band r _ (actN_fix d') (c.trans_lt j') (e'.trans_lt v)).trans e'

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Slide.exp_growth
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Slide.band
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Slide.bridge
