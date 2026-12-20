import LogicUnity.CrossRepo.RealizeTapePointwiseGeometric

/-!
# Lowering a critical position while retaining both targets

If c ↦ a ↦ b and a ↦ x ↦ y are possible with b ≤ x,
apply the second word to the first and raise its last position.
Repeated use lets us round the critical position down in either
ordinary or exponent coordinates.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction

variable {p a b c x y i j k n : ℕ}

theorem Triple.back (h : Triple a x y) (v : x < y) (t : Triple c a b)
    (l : c < a) (u : a < b) (w : b ≤ x) : Triple c x y := by
  have e := Nat.lt_succ_self y
  obtain ⟨f,d,z,g⟩ := (triple_iff (by omega) (v.trans e) e).mp h
  have r := (actN_mono _ _ w).trans_eq g
  have s := t.transport l u (by omega) (r.trans_lt e)
  rw [actN_fix (l.trans_eq d.symm),z] at s
  exact s.raise (by omega) (z.symm.trans_lt (actN_strict_active u (z.trans_lt (v.trans e)))) r

theorem Triple.back_interval {k : ℕ} (d : 2^k ∣ p) (l : p ≤ a) (u : a < p+2^k)
    (w : p+2^k ≤ x) (v : x < y) (h : Triple a x y) : Triple p x y := by
  induction k generalizing a p with
  | zero =>
    rw [pow_zero] at u
    rwa [show p = a by omega]
  | succ k ih =>
    have r := (pow_dvd_pow 2 (Nat.le_succ k)).trans d
    have g := Nat.two_pow_pos k
    rcases lt_or_ge a (p+2^k) with m|m
    · exact ih r l m (by rw [pow_succ] at w;omega) h
    have t := ih (dvd_add r (dvd_refl _)) m (by rw [pow_succ] at u;omega)
      (by rw [pow_succ] at w;omega) h
    exact t.back v (Slide.divides d).jump (by omega) (by rw [pow_succ];omega) w

theorem Triple.back_exp {k : ℕ} (d : 2^k ∣ p) (l : p ≤ a) (u : a < p+2^k)
    (w : 2^(p+2^k) ≤ x) (v : x < y) (h : Triple (2^a) x y) : Triple (2^p) x y := by
  induction k generalizing a p with
  | zero =>
    rw [pow_zero] at u
    rwa [show p = a by omega]
  | succ k ih =>
    have r := (pow_dvd_pow 2 (Nat.le_succ k)).trans d
    have g := Nat.two_pow_pos k
    rcases lt_or_ge a (p+2^k) with m|m
    · exact ih r l m ((pow_le (by rw [pow_succ];omega)).trans w) h
    have t := ih (dvd_add r (dvd_refl _)) m (by rw [pow_succ] at u;omega)
      ((pow_le (by rw [pow_succ];omega)).trans w) h
    exact t.back v (Scale.divides d).jump (pow_lt (by omega)) (pow_lt (by rw [pow_succ];omega)) w

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Triple.back_interval
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Triple.back_exp
