import LogicUnity.CrossRepo.RealizeTapePointwiseBands

/-!
# Strict overshoot between aligned boundaries

Two chains suffice. The first locates where the image crosses the
endpoint of the second. Its edge gives a successor fixing zero,
so the second chain gives the exponent bound. This forces larger
costs for intermediate dyadic and ordinary addresses alike.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open AppSingleLevelQiEvaluator (finite_gap)

variable {p q x y z c n i j k N : ℕ} {f : LTerm}

theorem Returns.bridge (h : Returns x c) (r : Returns (2^(p+n)) (2^p))
    (l : 0 < actN N f c) (u : actN N f c < 2^(p+n))
    (b : 2^(p+n) ≤ actN N f (x-1)) (v : actN N f x < N) :
    2^(p+n+n) ≤ actN N f x := by
  have e : x < N := lt_of_not_ge fun g => v.ne (actN_sat g _)
  obtain ⟨i,j,d,t,w,i',j',a⟩ := h.cross_at u b
  obtain ⟨g,s,_,m⟩ := (triple_iff (t.trans (w.trans e)) (w.trans e) e).mp a
  have z : sigN N (.dot f g) = actN N f i := by rw [sigN_app,s]
  have d' : 0 < sigN N (.dot f g) := (l.trans_le (actN_mono _ _ d)).trans_eq z.symm
  have e' := (actN_mono N (.dot f g) j').trans_eq (by rw [actN_app,m])
  exact (r.band _ (actN_fix d') (z.trans_lt i') (e'.trans_lt v)).trans e'

theorem Triple.over (h : Triple 0 x y) (v : x < y)
    (r : Returns (2^(p+n)) (2^p)) (u : x < 2^(p+n)) (l : 2^(p+n) < 2*x) :
    2^(p+n+n) < y := by
  let N := y+1
  have t : y < N := Nat.lt_succ_self _
  have pos := Nat.two_pow_pos (p+n)
  obtain ⟨f,_,a,e⟩ := (triple_iff (by omega) (v.trans t) t).mp h
  have b : 0 < p+n := by
    by_contra! d
    rw [Nat.eq_zero_of_le_zero d,pow_zero] at u l
    omega
  obtain ⟨i,w⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
  have g : 2^(p+n) = 2^i*2 := by rw [w,pow_succ]
  have m : 2^i < x := by omega
  have d := (actN_mono N f m.le).trans_lt (e.trans_lt t)
  have c : 2^(p+n) ≤ actN N f (2^i-1) := by
    have k := finite_gap f (Nat.zero_le _) ((actN_mono N f (Nat.sub_le _ 1)).trans_lt d)
    omega
  exact ((returns_pow i).bridge r (by omega) (a.trans_lt u) c d).trans_lt
    ((actN_strict_active m d).trans_eq e)

theorem growth_across (a : actN N f 0 = 0) (l : i ≤ j) (u : 2^k ≤ actN N f (2^i))
    (v : actN N f (2^j) < N) : 2^(k+(j-i)) ≤ actN N f (2^j) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_sub_cancel_left]
  exact growth_pow a u v

theorem Scale.triple (s : Scale p n) (t : Triple (2^i) (2^j) (2^k))
    (d : i < j) (e : j < k) (u : k ≤ n) :
    Triple (2^(p+i)) (2^(p+j)) (2^(p+k)) := by
  obtain ⟨f,h⟩ := s _ (Nat.lt_succ_self _)
  have b := pow_le (show k ≤ p+n by omega)
  have g := pow_le (Nat.add_le_add_left u p)
  have v := t.transport (pow_lt d) (pow_lt e) (Nat.lt_succ_of_le b)
    ((h k u).trans_lt (Nat.lt_succ_of_le g))
  rwa [h _ (by omega),h _ (by omega),h _ u] at v

theorem Scale.jump (s : Scale p (2^(n+1))) :
    Triple (2^p) (2^(p+2^n)) (2^(p+2^(n+1))) := by
  have h : Triple (2^0) (2^(2^n)) (2^(2^(n+1))) := jump_tower n
  simpa using s.triple h (Nat.two_pow_pos _) (pow_lt (Nat.lt_succ_self _)) le_rfl

theorem Scale.round (s : Scale p (2^(n+1))) (l : p+2^n < x) (u : x < p+2^(n+1))
    (v : x < y) (h : Triple (2^p) (2^x) (2^y)) : p+2^(n+2) < y := by
  let N := 2^y+1
  have t : 2^y < N := Nat.lt_succ_self _
  have d := pow_lt l
  have a := pow_lt (show p < x by omega)
  obtain ⟨f,c,g,m⟩ := (triple_iff (a.trans ((pow_lt v).trans t)) ((pow_lt v).trans t) t).mp h
  have z : actN N f 0 = 0 := actN_fix ((Nat.two_pow_pos _).trans_eq c.symm)
  have r := (actN_mono N f d.le).trans_lt (m.trans_lt t)
  have e := Nat.two_pow_pos n
  have k : 2^(p+2^(n+1)) ≤ actN N f (2^(p+2^n)-1) := by
    have b : 2^(p+(2^n-1)) < 2^(p+2^n) := pow_lt (by omega)
    have y' := growth_pow z g.ge ((actN_mono N f b.le).trans_lt r)
    exact (pow_le (by rw [pow_succ];omega)).trans
      (y'.trans (actN_mono N f (Nat.le_sub_one_of_lt b)))
  have j := (s.restrict (pow_le (Nat.le_succ n))).returns.bridge s.returns
    ((Nat.two_pow_pos _).trans_eq g.symm) (g.trans_lt (pow_lt u)) k r
  have b := exp_lt (j.trans_lt ((actN_strict_active d r).trans_eq m))
  rw [pow_succ _ (n+1)]
  omega

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Returns.bridge
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Triple.over
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Scale.round
