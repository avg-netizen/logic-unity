import LogicUnity.CrossRepo.RealizeTapePointwiseShifted

/-!
# Equality in the doubling bound for arbitrary starting positions

A triple c ↦ c+d ↦ c+2d exists exactly when d is a power of two
and 2d divides c. Two independent obstructions are useful. Crossing
a dyadic boundary in the starting position forces at least a
tripling. Inside an aligned block, an intermediate displacement
costs strictly more than rounding up and doubling.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open AppSingleLevelQiEvaluator (finite_gap)

variable {p q c x y d n N : ℕ} {f : LTerm}

theorem Slide.jump (s : Slide p (2^(n+1))) :
    Triple p (p+2^n) (p+2^(n+1)) := by
  have e := Nat.pow_lt_pow_right (a:=2) (by decide) (Nat.lt_succ_self n)
  simpa only [Nat.add_zero] using s.triple (jump_pow n) (Nat.two_pow_pos _) e le_rfl

theorem Slide.round (s : Slide p (2^(n+1))) (l : p+2^n < x) (u : x < p+2^(n+1))
    (v : x < y) (h : Triple p x y) : p+2^(n+2) < y := by
  let N := y+1
  have t : y < N := Nat.lt_succ_self _
  have a := Nat.two_pow_pos n
  have b := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_succ n)
  obtain ⟨f,c,r,e⟩ := (triple_iff (by omega) (by omega) t).mp h
  have g := (s.returns (returns_pow n) b)
  have w := s.returns (returns_pow (n+1)) le_rfl
  rw [Nat.add_zero] at g w
  have d := (actN_mono N f l.le).trans_lt (e.trans_lt t)
  have m : p+2^(n+1) ≤ actN N f (p+2^n-1) := by
    have z := (actN_mono N f (Nat.sub_le (p+2^n) 1)).trans_lt d
    have k := finite_gap f (show p ≤ p+2^n-1 by omega) z
    rw [pow_succ]
    omega
  obtain ⟨i,j,_,ij,jb,d₀,d₁,r'⟩ := g.cross_at (r.trans_lt u) m
  obtain ⟨a',c',_,e'⟩ := (triple_iff (by omega) (by omega) (by omega : p+2^n < N)).mp r'
  have v' : actN N (.dot f a') (p+2^(n+1)) < y :=
    (actN_mono N _ d₁).trans_lt (by rw [actN_app,e'];exact (actN_strict_active l d).trans_eq e)
  have k := w.relative (.dot f a') (by rw [sigN_app,c'];exact d₀) (v'.trans t)
  rw [pow_succ _ (n+1)]
  omega

theorem Slide.tripling (s : Slide p (2^(n+1))) (l : p < c) (u : c ≤ p+2^n)
    (d : c+2^n ≤ x) (v : x < y) (h : Triple c x y) : 3*x ≤ 2*c+y := by
  let N := y+1
  have t : y < N := Nat.lt_succ_self _
  have b : p+2^(n+1) < N := by
    have := RealizeTapeGaps.triple (by have := Nat.two_pow_pos n;omega : c < x) h
    rw [pow_succ];omega
  have a := Nat.two_pow_pos n
  obtain ⟨f,k,r,e⟩ := (triple_iff (by omega) (by omega) t).mp h
  obtain ⟨g,_,g₀,g₁⟩ := (triple_iff (by omega) (by rw [pow_succ] at b;omega) b).mp s.jump
  have gv : actN N g (p+2^n) < N := g₁.trans_lt b
  have gi : actN N g c = c+2^n := by
    have r₀ := finite_gap g l.le ((actN_mono N g u).trans_lt gv)
    have r₁ := finite_gap g u gv
    rw [pow_succ] at g₁
    omega
  have f₀ : actN N f p = p := actN_fix (l.trans_eq k.symm)
  have fv := e.trans_lt t
  have m := finite_gap f u
    ((actN_mono N f (show p+2^n ≤ x by omega)).trans_lt fv)
  have j := finite_gap f d fv
  have v₀ := (actN_mono N f d).trans_lt fv
  have z : actN N (.dot f g) (actN N f c) < N := by rw [actN_app,gi];exact v₀
  have w := finite_gap (.dot f g) (show actN N f p ≤ actN N f c from actN_mono _ _ l.le) z
  rw [actN_app,actN_app,gi,g₀,f₀,r] at w
  omega

theorem Triple.aligned {n : ℕ} (h : Triple c x y) (v : x < y) (u : 2*c+y < 3*x)
    (d : c+2^n ≤ x) : 2^(n+1) ∣ c := by
  have w : 2^n ∣ c := by
    cases n with
    | zero => exact one_dvd _
    | succ n =>
      have a := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_succ n)
      exact Triple.aligned (n:=n) h v u (by omega)
  obtain ⟨k,e⟩ := w
  rcases show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega with a|a
  · exact ⟨k/2,by rw [pow_succ,Nat.mul_assoc];exact e.trans (congrArg (2^n * ·) a)⟩
  let p := 2^(n+1)*(k/2)
  have b : c = p+2^n := by
    unfold p
    rw [pow_succ,Nat.mul_assoc,←Nat.mul_succ,Nat.succ_eq_add_one,←a]
    exact e
  have s : Slide p (2^(n+1)) := Slide.divides (dvd_mul_right ..)
  exact (u.not_ge (s.tripling (by have := Nat.two_pow_pos n;omega) b.le d v h)).elim
termination_by n

theorem diagonal_iff (a : 0 < d) :
    Triple c (c+d) (c+2*d) ↔ ∃ n : ℕ, d = 2^n ∧ 2^(n+1) ∣ c := by
  constructor
  · intro h
    have t := Nat.log2_self_le a.ne'
    have u : d < 2^(d.log2+1) := Nat.lt_log2_self
    have l := h.aligned (n:=d.log2) (by omega) (by omega) (by omega)
    refine ⟨d.log2,?_,l⟩
    by_contra z
    have k := (Slide.divides l).round (by omega) (by omega) (by omega) h
    rw [pow_succ _ (d.log2+1)] at k
    omega
  rintro ⟨n,rfl,l⟩
  simpa only [pow_succ,Nat.mul_comm] using (Slide.divides l).jump

theorem double_iff (a : 0 < d) : Triple 0 d (2*d) ↔ ∃ n : ℕ, d = 2^n := by
  simpa using (diagonal_iff (c:=0) a)

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Slide.round
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Slide.tripling
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.diagonal_iff
