import LogicUnity.CrossRepo.RealizeTapePointwiseBridge

/-!
# Geometric progressions of dyadic addresses

The criterion for equal consecutive gaps on exponents is identical
to the one for ordinary indices. For a positive d, the three powers
at exponents c, c+d, c+2d occur exactly when d is a power of two
and 2d divides c.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction

variable {p c x y d n N : ℕ} {f : LTerm}

theorem Triple.exp_double (h : Triple (2^c) (2^x) (2^y)) (l : c < x) (u : x < y) :
    2*x ≤ c+y := by
  have b := Nat.lt_succ_self (2^y)
  obtain ⟨f,k,a,e⟩ := (triple_iff ((pow_lt (l.trans u)).trans b) ((pow_lt u).trans b) b).mp h
  have z := actN_fix ((Nat.two_pow_pos _).trans_eq k.symm)
  have w := exp_le ((growth_across z l.le a.ge (e.trans_lt b)).trans_eq e)
  omega

theorem Scale.motion (s : Scale p (2^(n+1))) (b : 2^(p+2^(n+1)) < N) :
    ∃ g, sigN N g = 2^p ∧ ∀ i, p ≤ i → i ≤ p+2^n → actN N g (2^i) = 2^(i+2^n) := by
  have a := pow_lt (Nat.lt_succ_self n)
  have l := pow_lt (show p < p+2^n by have := Nat.two_pow_pos n;omega)
  have d := (pow_lt (show p+2^n < p+2^(n+1) by omega)).trans b
  obtain ⟨g,k,r,e⟩ := (triple_iff (l.trans d) d b).mp s.jump
  have z := actN_fix ((Nat.two_pow_pos _).trans_eq k.symm)
  refine ⟨_,k,fun i lo hi => le_antisymm ?_ ?_⟩
  · have v := (growth z (p:=i) (n:=p+2^n-i) (by
      rw [Nat.add_sub_of_le hi];exact e.trans_lt b))
    rw [Nat.add_sub_of_le hi,e] at v
    have t : 2^(p+2^(n+1)) = 2^(p+2^n-i)*2^(i+2^n) := by
      rw [←pow_add,pow_succ]
      congr 1
      omega
    rw [t] at v
    exact Nat.le_of_mul_le_mul_left v (Nat.two_pow_pos _)
  have m := growth_across z lo r.ge ((actN_mono N _ (pow_le hi)).trans_lt (e.trans_lt b))
  rwa [show p+2^n+(i-p) = i+2^n by omega] at m

theorem Scale.tripling (s : Scale p (2^(n+1))) (l : p < c) (u : c ≤ p+2^n)
    (d : c+2^n ≤ x) (v : x < y) (h : Triple (2^c) (2^x) (2^y)) : 3*x ≤ 2*c+y := by
  let N := 2^y+1
  have t : 2^y < N := Nat.lt_succ_self _
  have a := Nat.two_pow_pos n
  have i : c < x := by omega
  have b : 2^(p+2^(n+1)) < N :=
    (pow_lt (by have := h.exp_double i v;rw [pow_succ];omega)).trans t
  obtain ⟨f,k,r,e⟩ := (triple_iff ((pow_lt (i.trans v)).trans t) ((pow_lt v).trans t) t).mp h
  obtain ⟨g,gc,m⟩ := s.motion b
  have z := actN_fix ((Nat.two_pow_pos _).trans_eq k.symm)
  have fp := actN_fix ((pow_lt l).trans_eq k.symm)
  have fv := e.trans_lt t
  have h₁ := growth_across z u r.ge
    ((actN_mono _ _ (pow_le (show p+2^n ≤ x by omega))).trans_lt fv)
  have F₀ : actN N (.dot f g) 0 = 0 :=
    actN_fix (by rw [sigN_app,gc,fp];exact Nat.two_pow_pos _)
  have Fp := actN_app N f g (2^p)
  have Fx := actN_app N f g (2^c)
  rw [fp,m p le_rfl (by omega)] at Fp
  rw [r,m c l.le u] at Fx
  have h₂ := growth_across F₀ (l.trans i).le (h₁.trans_eq Fp.symm)
    (Fx.trans_lt ((actN_mono N f (pow_le d)).trans_lt fv))
  have h₃ := exp_le ((growth_across z d (h₂.trans_eq Fx) fv).trans_eq e)
  omega

theorem Triple.exp_aligned {n : ℕ} (h : Triple (2^c) (2^x) (2^y))
    (v : x < y) (u : 2*c+y < 3*x) (d : c+2^n ≤ x) : 2^(n+1) ∣ c := by
  have w : 2^n ∣ c := by
    cases n with
    | zero => exact one_dvd _
    | succ n =>
      have a := pow_le (Nat.le_succ n)
      exact Triple.exp_aligned (n:=n) h v u (by omega)
  obtain ⟨k,e⟩ := w
  rcases show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega with a|a
  · exact ⟨k/2,by rw [pow_succ,Nat.mul_assoc];exact e.trans (congrArg (2^n * ·) a)⟩
  let p := 2^(n+1)*(k/2)
  have b : c = p+2^n := by
    unfold p
    rw [pow_succ,Nat.mul_assoc,←Nat.mul_succ,Nat.succ_eq_add_one,←a]
    exact e
  have s : Scale p (2^(n+1)) := Scale.divides (dvd_mul_right ..)
  exact (u.not_ge (s.tripling (by have := Nat.two_pow_pos n;omega) b.le d v h)).elim
termination_by n

theorem geometric_iff (a : 0 < d) :
    Triple (2^c) (2^(c+d)) (2^(c+2*d)) ↔ ∃ n : ℕ, d = 2^n ∧ 2^(n+1) ∣ c := by
  constructor
  · intro h
    have t := Nat.log2_self_le a.ne'
    have u : d < 2^(d.log2+1) := Nat.lt_log2_self
    have l := h.exp_aligned (n:=d.log2) (by omega) (by omega) (by omega)
    refine ⟨d.log2,?_,l⟩
    by_contra z
    have k := (Scale.divides l).round (by omega) (by omega) (by omega) h
    rw [pow_succ _ (d.log2+1)] at k
    omega
  rintro ⟨n,rfl,l⟩
  simpa only [pow_succ,Nat.mul_comm] using (Scale.divides l).jump

theorem linear_geometric_iff (a : 0 < d) :
    Triple c (c+d) (c+2*d) ↔ Triple (2^c) (2^(c+d)) (2^(c+2*d)) :=
  (diagonal_iff a).trans (geometric_iff a).symm

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Scale.tripling
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.geometric_iff
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.linear_geometric_iff
