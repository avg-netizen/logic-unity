import LogicUnity.CrossRepo.RealizeTapePointwiseRelative

/-!
# Rounding within an aligned block

Below the next threshold, lower an interior critical position to
the first dyadic point of the exponent block. The relative growth
and crossing inequalities then force a strict overshoot.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction

variable {p a b c i k x y : ℕ}

theorem Slide.back_exp {k : ℕ} (s : Slide p (2^(b+2^k))) (d : 2^k ∣ b)
    (l : b ≤ a) (u : a < b+2^k) (w : p+2^(b+2^k) ≤ x) (v : x < y)
    (h : Triple (p+2^a) x y) : Triple (p+2^b) x y := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero] at u
    rwa [show b = a by omega]
  | succ k ih =>
    have r := (pow_dvd_pow 2 (Nat.le_succ k)).trans d
    have g := Nat.two_pow_pos k
    rcases lt_or_ge a (b+2^k) with m|m
    · have q := pow_le (show b+2^k ≤ b+2^(k+1) by rw [pow_succ];omega)
      exact ih (s.restrict q) r l m ((Nat.add_le_add_left q p).trans w) h
    have e : b+2^k+2^k = b+2^(k+1) := by rw [pow_succ];omega
    have t := ih (s.restrict (pow_le e.le)) (dvd_add r (dvd_refl _)) m
      (by omega) ((Nat.add_le_add_left (pow_le e.le) p).trans w) h
    have l₀ := pow_lt (show b < b+2^k by omega)
    have l₁ := pow_lt (show b+2^k < b+2^(k+1) by omega)
    exact t.back v (s.triple (Scale.divides d).jump l₀ l₁ le_rfl)
      (Nat.add_lt_add_left l₀ p) (Nat.add_lt_add_left l₁ p) w

theorem Slide.back_to (s : Slide p (2^(b+2^k))) (d : 2^k ∣ b)
    (l : p+2^b ≤ a) (u : a < p+2^(b+2^k)) (w : p+2^(b+2^k) ≤ x)
    (v : x < y) (h : Triple a x y) : Triple (p+2^b) x y := by
  let i := (a-p).log2
  have l₀ : b ≤ i := Nat.le_log2 (by have := Nat.two_pow_pos b;omega) |>.mpr (by omega)
  have lo : 2^i ≤ a-p := Nat.log2_self_le (by have := Nat.two_pow_pos b;omega)
  have hi : a-p < 2^(i+1) := Nat.lt_log2_self
  have u₀ : i < b+2^k := exp_lt (lo.trans_lt (by omega))
  have g := pow_le (show i+1 ≤ b+2^k from u₀)
  have e : 2^i ∣ p+2^i :=
    dvd_add ((pow_dvd_pow 2 u₀.le).trans (slide_iff.mp s)) (dvd_refl _)
  rw [pow_succ] at hi g
  exact s.back_exp d l₀ u₀ w v (h.back_interval e (by omega) (by omega) (by omega) v)

theorem Slide.below (s : Slide p (2^(b+2^(k+1)))) (d : 2^(k+1) ∣ b)
    (l : p+2^b ≤ a) (u : a < p+2^(b+2^k)) (w : p+2^(b+2^k+1) ≤ x)
    (r : x < p+2^(b+2^(k+1))) (v : x < y) (h : Triple a x y) :
    p+2^(b+2^(k+2)) < y := by
  let N := y+1
  have t : y < N := Nat.lt_succ_self _
  have q := Nat.two_pow_pos k
  have i := pow_le (Nat.le_succ k)
  have j := pow_le (Nat.add_le_add_left i b)
  have g := pow_lt (Nat.lt_succ_self (b+2^k))
  have z := (s.restrict j).back_to ((pow_dvd_pow 2 (Nat.le_succ k)).trans d) l u
    (by omega) v h
  obtain ⟨f,c,e,m⟩ := (triple_iff (by omega) (v.trans t) t).mp z
  have fp := actN_fix ((Nat.lt_add_of_pos_right (Nat.two_pow_pos _)).trans_eq c.symm)
  have h₀ : p+2^(b+2^k) < x := by omega
  have sv := (actN_mono N f h₀.le).trans_lt (m.trans_lt t)
  have h₁ : p+2^(b+2^(k+1)) ≤ actN N f (p+2^(b+2^k)-1) := by
    have t₀ := pow_lt (show b+2^k-1 < b+2^k by omega)
    have a₀ := Nat.add_lt_add_left t₀ p
    have a₁ := (s.restrict (t₀.le.trans j)).exp_growth fp (show b ≤ b+2^k-1 by omega)
      (w.trans_eq e.symm) ((actN_mono N f a₀.le).trans_lt sv)
    exact (Nat.add_le_add_left (pow_le (by rw [pow_succ];omega)) p).trans
      (a₁.trans (actN_mono N f (Nat.le_sub_one_of_lt a₀)))
  have t₁ := Scale.divides d
  have b₀ := s.bridge (t₁.restrict i).returns t₁.returns j
    (by have := Nat.two_pow_pos b;omega) (e.trans_lt r) h₁ sv
  rw [show b+2^(k+1)+2^(k+1) = b+2^(k+2) by rw [pow_succ _ (k+1)];omega] at b₀
  exact b₀.trans_lt ((actN_strict_active h₀ sv).trans_eq m)

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Slide.back_to
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Slide.below
