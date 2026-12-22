import LogicUnity.CrossRepo.RealizeTapePointwisePositiveCut

/-!
# Which positive cuts can survive a doubling?

Beyond 1 the cut has to be a power of four. There is a
precise upper bound on the permitted endpoint, with equality
already impossible. We also identify the condition with the
absence of a return chain across the cut.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction

variable {s x y z c p n m N : ℕ} {f : LTerm}

theorem Returns.posCross (r : Returns z c) (a : 0 < c) (d : c < s) (u : s < z) :
    PosCross s z := by
  induction r with
  | last => omega
  | @step c x z e w h ih =>
    rcases lt_or_ge x s with l|l
    · exact ih (a.trans e) l u
    exact ⟨c,a,d,x,l,h.lt,w⟩

theorem posCross_returns :
    PosCross s y ↔ ∃ c z, 0 < c ∧ c < s ∧ s < z ∧ z ≤ y ∧ Returns z c := by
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
      exact ⟨2^p,2^(p+2^(k+1)),Nat.two_pow_pos _,pow_lt (by omega),pow_lt (by omega),
        (PosCross.power_min e).mp h,(Scale.divides e).returns⟩
    have g := Nat.two_pow_pos n
    have v := pow_lt (Nat.lt_succ_self n)
    exact ⟨p,p+2^(n+1),a,by omega,by omega,(PosCross.interval_min a d).mp h,
      returns_interval_iff.mpr d⟩
  rintro ⟨c,z,a,d,u,v,r⟩
  exact (r.posCross a d u).raise v

def Window (s y : ℕ) : Prop :=
  ∃ p n, 2^(n+2) ∣ p ∧ s = 2^(p+2^(n+1)) ∧ y < 2^(p+2^(n+2))

theorem Window.no_cross (h : Window s y) : ¬PosCross s y := by
  obtain ⟨p,n,d,rfl,u⟩ := h
  exact mt (PosCross.power_min (n:=n+1) d).mp u.not_ge

theorem window_iff (a : 1 < s) (h : 2*s ≤ y) : Window s y ↔ ¬PosCross s y := by
  refine ⟨Window.no_cross,?_⟩
  intro t
  obtain ⟨p,n,rfl,d⟩ := low_part (s:=s) (by omega)
  rcases Nat.eq_zero_or_pos p with rfl|e
  · rw [Nat.zero_add] at a h t ⊢
    obtain ⟨p,k,rfl,b⟩ := low_part (s:=n) (by
      by_contra! v
      rw [show n=0 by omega,pow_zero] at a
      omega)
    have u := lt_of_not_ge (mt (PosCross.power_min b).mpr t)
    cases k with
    | zero =>
      rw [show p+2^(0+1) = p+2^0+1 by simp [Nat.add_assoc],pow_succ] at u
      omega
    | succ k => exact ⟨p,k,b,rfl,u⟩
  exact (t ((PosCross.interval_min e d).mpr (by rw [pow_succ];omega))).elim

theorem Window.four (h : Window s y) : ∃ k, 0 < k ∧ s = 4^k := by
  obtain ⟨p,n,d,rfl,_⟩ := h
  obtain ⟨q,u⟩ : 2 ∣ p := ((pow_dvd_pow 2 (show 1 ≤ n+2 by omega))).trans d
  have w := Nat.two_pow_pos n
  refine ⟨q+2^n,by omega,?_⟩
  rw [show (4:ℕ) = 2^2 by decide,←pow_mul,u,pow_succ _ n]
  congr 1
  omega

theorem Window.lower (h : Window s y) : 4 ≤ s := by
  obtain ⟨k,u,rfl⟩ := h.four
  exact (show 4^1 ≤ 4^k from Nat.pow_le_pow_right (by decide) u)

/-- A gap of r doublings requires a strictly larger dyadic gap
in the exponent of the cut. -/
theorem Window.room (h : Window s y) (l : 2^m*s ≤ y) :
    ∃ n, m < 2^(n+1) ∧ 2^(2^(n+1)) ≤ s := by
  obtain ⟨p,n,d,rfl,u⟩ := h
  rw [←pow_add] at l
  have g := exp_lt (l.trans_lt u)
  rw [pow_succ _ (n+1)] at g
  exact ⟨n,by omega,pow_le (by omega)⟩

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.posCross_returns
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.window_iff
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Window.room
