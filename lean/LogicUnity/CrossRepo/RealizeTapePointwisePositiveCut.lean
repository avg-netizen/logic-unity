import LogicUnity.CrossRepo.RealizeTapePointwiseBridge

/-!
# The first possible crossing of a cut with positive starting index

A crossing starts strictly between zero and the cut, goes at
least as far as the cut and finishes at the specified endpoint.
Writing the cut as a multiple of the next higher power plus the
lowest set bit gives a sharp bound. At an exact power of two,
perform this calculation one level up, in the exponent.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction

variable {s x y z c p n m N : ℕ} {f : LTerm}

def PosCross (s y : ℕ) : Prop :=
  ∃ c, 0 < c ∧ c < s ∧ ∃ x, s ≤ x ∧ x < y ∧ Triple c x y

theorem PosCross.raise (h : PosCross s y) (v : y ≤ z) : PosCross s z := by
  obtain ⟨c,l,a,x,b,d,q⟩ := h
  exact ⟨c,l,a,x,b,d.trans_le v,q.raise (a.trans_le b) d v⟩

theorem PosCross.lt (h : PosCross s y) : s < y := by
  obtain ⟨_,_,_,_,u,v,_⟩ := h
  exact u.trans_lt v

theorem PosCross.relative (h : PosCross s y) (r : Returns s p) : 2*s ≤ p+y := by
  obtain ⟨c,l,u,x,b,d,q⟩ := h
  obtain ⟨f,k,_,e⟩ := (triple_iff (N:=y+1) (by omega) (by omega) (by omega)).mp q
  have v := (actN_mono (y+1) f b).trans_eq e
  exact (r.relative f (k.trans_lt u) (Nat.lt_succ_of_le v)).trans (Nat.add_le_add_left v _)

theorem PosCross.band (h : PosCross (2^(p+n)) y) (r : Returns (2^(p+n)) (2^p)) :
    2^(p+n+n) ≤ y := by
  obtain ⟨c,l,u,x,b,d,q⟩ := h
  obtain ⟨f,k,_,e⟩ := (triple_iff (N:=y+1) (by omega) (by omega) (by omega)).mp q
  have v := (actN_mono (y+1) f b).trans_eq e
  exact (r.band f (actN_fix (l.trans_eq k.symm)) (k.trans_lt u) (Nat.lt_succ_of_le v)).trans v

theorem low_part {s : ℕ} (h : 0 < s) : ∃ p n, s = p+2^n ∧ 2^(n+1) ∣ p := by
  rcases show s = 2*(s/2)+1 ∨ s = 2*(s/2) by omega with a|a
  · exact ⟨2*(s/2),0,a,dvd_mul_right 2 _⟩
  obtain ⟨p,n,d,k⟩ := low_part (s:=s/2) (by omega)
  refine ⟨p*2,n+1,?_,?_⟩
  · rw [pow_succ];omega
  · rw [pow_succ _ (n+1)]
    exact Nat.mul_dvd_mul k (dvd_refl 2)
termination_by s
decreasing_by omega

theorem PosCross.interval_min (a : 0 < p) (d : 2^(n+1) ∣ p) :
    PosCross (p+2^n) y ↔ p+2^(n+1) ≤ y := by
  have g := Nat.two_pow_pos n
  have v := pow_lt (Nat.lt_succ_self n)
  constructor
  · intro h
    have w := h.relative (returns_interval_iff.mpr
      ((pow_dvd_pow 2 (Nat.le_succ n)).trans d))
    rw [pow_succ];omega
  intro l
  exact PosCross.raise ⟨p,a,by omega,p+2^n,le_rfl,
    by omega,(Slide.divides d).jump⟩ l

theorem PosCross.power_min (d : 2^(n+1) ∣ p) :
    PosCross (2^(p+2^n)) y ↔ 2^(p+2^(n+1)) ≤ y := by
  have g := Nat.two_pow_pos n
  have v := pow_lt (Nat.lt_succ_self n)
  constructor
  · intro h
    have w := h.band ((Scale.divides d).restrict (pow_le (Nat.le_succ n))).returns
    rw [show p+2^(n+1) = p+2^n+2^n by rw [pow_succ];omega]
    exact w
  intro l
  exact PosCross.raise ⟨2^p,Nat.two_pow_pos _,pow_lt (by omega),2^(p+2^n),le_rfl,
    pow_lt (by omega),(Scale.divides d).jump⟩ l

/-- For an upper bound on the endpoint one can always use the cut
itself as the middle point. -/
theorem posCross_iff :
    PosCross s y ↔ ∃ c, 0 < c ∧ c < s ∧ Triple c s y := by
  constructor
  · intro h
    obtain ⟨c,u,l,_,_,_,_⟩ := id h
    obtain ⟨p,n,rfl,d⟩ := low_part (s:=s) (by omega)
    rcases Nat.eq_zero_or_pos p with rfl|a
    · rw [Nat.zero_add] at h l ⊢
      obtain ⟨p,k,rfl,e⟩ := low_part (s:=n) (by
        by_contra! v
        rw [show n=0 by omega,pow_zero] at l
        omega)
      have g := Nat.two_pow_pos k
      have v := pow_lt (Nat.lt_succ_self k)
      exact ⟨2^p,Nat.two_pow_pos _,pow_lt (by omega),
        (Scale.divides e).jump.raise (pow_lt (by omega)) (pow_lt (by omega))
          ((PosCross.power_min e).mp h)⟩
    have g := Nat.two_pow_pos n
    have v := pow_lt (Nat.lt_succ_self n)
    exact ⟨p,a,by omega,(Slide.divides d).jump.raise (by omega) (by omega)
      ((PosCross.interval_min a d).mp h)⟩
  rintro ⟨c,u,l,t⟩
  have v := RealizeTapeGaps.triple l t
  exact ⟨c,u,l,s,le_rfl,by omega,t⟩

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.PosCross.interval_min
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.PosCross.power_min
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.posCross_iff
