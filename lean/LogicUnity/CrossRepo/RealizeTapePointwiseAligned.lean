import LogicUnity.CrossRepo.RealizeTapePointwiseDiagonal

/-!
# Alignment forced by arbitrary return chains

The largest power of two up to which a translation by p is possible
must divide p. Dually, every return chain with span longer than d,
a power of two, ends at a multiple of 2d. Neither assertion assumes
an arithmetic form of the intermediate entries.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction

variable {p c x y z d n : ℕ}

theorem slide_iff : Slide p (2^n) ↔ 2^n ∣ p := by
  refine ⟨fun s => ?_,Slide.divides⟩
  cases n with
  | zero => exact one_dvd _
  | succ n =>
    have h : Triple p (p+2^n) (p+2*2^n) := by
      simpa only [pow_succ,Nat.mul_comm] using s.jump
    obtain ⟨k,e,u⟩ := (diagonal_iff (Nat.two_pow_pos _)).mp h
    rw [pow_succ,←e,←pow_succ] at u
    exact u

theorem Returns.blocking (h : Returns y c) (t : Returns z p) (l : c < z) (u : z < y) :
    2*z ≤ p+y := by
  induction h with
  | last => omega
  | @step c x y a r h ih =>
    rcases lt_or_ge x z with e|e
    · exact ih e u
    obtain ⟨f,k,_,d⟩ := (triple_iff (N:=y+1) (by omega)
      (Nat.lt_succ_of_lt h.lt) (by omega)).mp r
    have v := (actN_mono _ _ e).trans_eq d
    have g := t.relative f (k.trans_lt l) (Nat.lt_succ_of_le v)
    omega

theorem Returns.dvd {n : ℕ} (h : Returns y c) (l : c+2^n < y) :
    2^(n+1) ∣ y := by
  have w : 2^n ∣ y := by
    cases n with
    | zero => exact one_dvd _
    | succ n =>
      have := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_succ n)
      exact Returns.dvd (n:=n) h (by omega)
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
  have s := Slide.divides (Nat.dvd_sub d (dvd_refl _))
  have t := s.returns (returns_pow (n+1)) le_rfl
  rw [Nat.sub_add_cancel u,Nat.add_zero] at t
  have g := h.blocking t (by omega) (by have := Nat.two_pow_pos n;omega)
  rw [pow_succ] at g u
  omega
termination_by n

theorem Returns.dyadic (h : Returns y c) (l : c+2^n ≤ y) : 2^n ∣ y := by
  cases n with
  | zero => exact one_dvd _
  | succ n =>
    have t := Nat.pow_lt_pow_right (a:=2) (by decide) (Nat.lt_succ_self n)
    exact h.dvd (by omega)

theorem returns_interval_iff : Returns (p+2^n) p ↔ 2^n ∣ p := by
  constructor
  · intro h
    exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr (h.dyadic le_rfl)
  intro h
  simpa only [Nat.add_zero] using (Slide.divides h).returns (returns_pow n) le_rfl

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.slide_iff
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Returns.dvd
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.returns_interval_iff
