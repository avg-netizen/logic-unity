import LogicUnity.CrossRepo.RealizeTapePointwiseShifted

/-!
# A carry from a block of q equal binary digits

At height q²+1 consider an aligned interval starting at b of length
2^(p+q), entirely below 2^(q²)+1. A carry into the q digits above
the p lowest digits passes through rows of the form b + 2^p j.
Their initial runs are consecutive, and a period bound on the same
rows lets us skip the summand b in the right input.

This gives the carry step for the expansion in Dougherty, *Critical
points in an algebra of elementary embeddings, II*, Theorem 7.2,
https://arxiv.org/pdf/math/9503204#page=21.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise.Width

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical

variable {p q i j b : ℕ}

theorem Block.room (s : Block q p b) : b+2^p ≤ 2^(level q) :=
  (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (Nat.le_add_right p q)) b).trans
    (s.size.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))

theorem Block.val (s : Block q p b) (a : 0 < j) (l : j < 2^q-1) :
    In (level q) (b+2^p*j) :=
  ⟨Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) a),
    ((Nat.le_add_right ..).trans (s.edge l).le).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))⟩

theorem Block.run (s : Block q p b) (a : 0 < j) (l : j < 2^q-1) (v : In p i) :
    cell (level q) (b+2^p*j) i = b+2^p*j+i := by
  have d := Nat.two_pow_pos p
  have dv : 2^p ∣ b+2^p*j :=
    dvd_add ((pow_dvd_pow 2 (Nat.le_add_right ..)).trans s.mark) (dvd_mul_right _ _)
  have u := (s.edge l).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  refine Width.run (s.val a l) dv u ?_ v
  intro k kp kl
  have t : 0 < p := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,pow_zero] at kl
    omega
  have h := ((s.segment t a l).both (s.win t)).1 k ⟨kp,kl.le⟩ kl
  unfold off at h
  rwa [Nat.sub_add_cancel (by omega),Nat.add_sub_cancel] at h

theorem Block.anchor (s : Block q p b) (a : 0 < j) (l : j < 2^q-1) (bp : 0 < b) :
    Hit (level q) (b+2^p*j) (p+q) := by
  let x := b+2^p*j
  let N := level q
  let f := shiftWord (x-1)
  have u := s.val a l
  have t : p+q ≤ N := s.bound.trans (Nat.le_succ _)
  have v : evalL N f = x := numeral_at u.1 u.2
  have c : sigN N f < p+q := by
    apply lt_of_not_ge
    rw [sigN_at_table _ t,v]
    exact s.nondvd a (by omega)
  have h : evalL N (.dot f (dyadic p)) = b+2^p*(j+1) := by
    change value (2^N) (evalL N f) (evalL N (dyadic p)) = _
    rw [dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _) (In.pow (by omega : p ≤ N)).2,
      v,Nat.mul_succ,←Nat.add_assoc]
    exact s.run a l (In.pow le_rfl)
  have g : actN N f p < p+q := by
    apply lt_of_not_ge
    rw [actN,sigN_at_table _ t,h]
    exact s.nondvd (by omega) (by omega)
  apply (hit_iff t u).mpr
  by_contra e
  have w : actN N f (p+q) < N := lt_of_le_of_ne (sigN_le _ _) e
  obtain ⟨n,rfl⟩ := s.power
  by_cases r : p = 0
  · subst p
    simp only [Nat.zero_add] at c g w
    have k := small_lift s.ret _ c g w (Nat.le_of_lt_succ w)
    have y : x < 2^(2^n*2^n) := (Nat.le_add_right ..).trans_lt (s.edge l)
    have z : evalL (2^n*2^n) f = x := numeral_at u.1 y.le
    have lower := Nat.le_of_dvd bp s.mark
    rw [Nat.zero_add] at lower
    rw [z] at k
    unfold x at k
    rw [pow_zero,one_mul] at k
    omega
  have z := s.slide.square s.ret _ c g w
  unfold N level at w z
  omega

theorem Block.reduce (s : Block q p b) (a : 0 < j) (l : j < 2^q-1) :
    cell (level q) (b+2^p*j) (b+2^p) = cell (level q) (b+2^p*j) (2^p) := by
  rcases Nat.eq_zero_or_pos b with rfl|bp
  · simp only [Nat.zero_add]
  have d := Nat.two_pow_pos p
  have e := (s.anchor a l bp).period (s.val a l) ⟨by omega,s.room⟩
  have v : b+2^p ≡ 2^p [MOD 2^(p+q)] := by
    simpa only [Nat.zero_add] using (Nat.modEq_zero_iff_dvd.mpr s.mark).add_right (2^p)
  rwa [red_eq (by omega) d v,(In.pow (Nat.le_add_right ..)).fix] at e

theorem Block.carry (s : Block q p b) (a : 1 < b+2^p) (t : 0 < i) (u : i ≤ 2^q-1) :
    cell (level q) (b+2^p-1) i = b+2^p*i := by
  have v := s.room
  have w := (In.pow ((Nat.le_add_left ..).trans (s.bound.trans (Nat.le_succ _)))).2
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i = 0
    · subst i
      rw [cell,(value_source _).first (by omega) (by omega),
        Nat.sub_add_cancel (by omega),Nat.mul_one]
    have y : i < 2^(level q) := by
      change 2^q ≤ 2^(level q) at w
      omega
    rw [cell,(value_source _).next (by omega) (by omega) (by omega) y]
    change cell (level q) (cell (level q) (b+2^p-1) i) (b+2^p-1+1) = _
    rw [ih (by omega) (by omega),Nat.sub_add_cancel (by omega),
      s.reduce (by omega) u,Nat.mul_succ,←Nat.add_assoc]
    exact s.run (by omega) u (In.pow le_rfl)

end LogicUnity.CrossRepo.RealizeTapePointwise.Width

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Width.Block.carry
