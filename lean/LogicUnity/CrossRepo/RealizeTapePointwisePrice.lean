import LogicUnity.CrossRepo.RealizeTapePointwiseBackward

/-!
# A uniform lower bound at every positive anchor

Write B for the largest power of two below or equal to the first
address, and D for 2^(2^k). Once the middle address reaches 2BD,
the last address is at least BD⁴. Equality requires the middle
address BD². The proof rounds the anchor down in two stages and
uses a crossing at the next aligned exponent.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction

variable {a b p x y k : ℕ}

theorem Triple.aligned_price (h : Triple (2^b) x y) (v : x < y)
    (l : 2^(b+2^k+1) ≤ x) (d : 2^(k+1) ∣ p) (lo : p ≤ b) (hi : b < p+2^k) :
    2^(b+2^(k+2)) ≤ y ∧ (y = 2^(b+2^(k+2)) → x = 2^(b+2^(k+1))) := by
  let N := y+1
  have t : y < N := Nat.lt_succ_self _
  have q := Nat.two_pow_pos k
  have a := (pow_lt (show b < b+2^k+1 by omega)).trans_le l
  obtain ⟨f,c,r,e⟩ := (triple_iff (a.trans (v.trans t)) (v.trans t) t).mp h
  have z := actN_fix ((Nat.two_pow_pos _).trans_eq c.symm)
  have fv := e.trans_lt t
  have s := Scale.divides d
  have u : 2^(k+1) = 2^k*2 := pow_succ ..
  have w : 2^(k+2) = 2^(k+1)*2 := pow_succ ..
  by_cases g : b = p ∧ 2^(p+2^(k+1)) ≤ x
  · obtain ⟨rfl,g⟩ := g
    have m := (actN_mono _ f g).trans_lt fv
    have k' := s.returns.band _ z (c.trans_lt s.returns.lt) m
    rw [show b+2^(k+1)+2^(k+1) = b+2^(k+2) by omega] at k'
    refine ⟨k'.trans ((actN_mono _ f g).trans_eq e),fun a' => ?_⟩
    exact (g.eq_or_lt.resolve_right (fun z' =>
      (k'.trans_lt ((actN_strict_active z' m).trans_eq e)).ne a'.symm)).symm
  have r₀ : actN N f (2^p) < 2^(p+2^(k+1)) := by
    rcases lo.eq_or_lt with rfl|i
    · rw [r]
      exact lt_of_not_ge (fun e => g ⟨rfl,e⟩)
    rw [actN_fix ((pow_lt i).trans_eq c.symm)]
    exact pow_lt (by omega)
  have r₁ : 0 < actN N f (2^p) := z.symm.trans_lt
    (actN_strict_active (Nat.two_pow_pos _) (z.trans_lt (by omega)))
  have a' := pow_lt (show p+2^k < b+2^k+1 by omega)
  have sv := (actN_mono N f (a'.le.trans l)).trans_lt fv
  have j : 2^(p+2^(k+1)) ≤ actN N f (2^(p+2^k)-1) := by
    have m := pow_lt (show p+2^k-1 < p+2^k by omega)
    have e' := growth_across z (show b ≤ p+2^k-1 by omega) (l.trans_eq r.symm)
      ((actN_mono N f m.le).trans_lt sv)
    exact (pow_le (by omega)).trans (e'.trans (actN_mono N f (Nat.le_sub_one_of_lt m)))
  have y₀ := (s.restrict (pow_le (Nat.le_succ k))).returns.bridge s.returns r₁ r₀ j sv
  have y₁ := growth_across z (show p+2^k ≤ b+2^k+1 by omega) y₀
    ((actN_mono N f l).trans_lt fv)
  have y₂ : 2^(b+2^(k+2)) < y :=
    (pow_lt (by omega)).trans_le (y₁.trans ((actN_mono N f l).trans_eq e))
  exact ⟨y₂.le,fun w => (y₂.ne w.symm).elim⟩

theorem Triple.power_price {b k : ℕ} (h : Triple (2^b) x y) (v : x < y)
    (l : 2^(b+2^k+1) ≤ x) :
    2^(b+2^(k+2)) ≤ y ∧ (y = 2^(b+2^(k+2)) → x = 2^(b+2^(k+1))) := by
  let p := b/2^(k+1)*2^(k+1)
  have d : 2^(k+1) ∣ p := dvd_mul_left ..
  have lo : p ≤ b := Nat.div_mul_le_self _ _
  have hi : b < p+2^(k+1) := by
    have a := Nat.mod_lt b (Nat.two_pow_pos (k+1))
    have e : b % 2^(k+1) + p = b := by unfold p;rw [Nat.mul_comm];exact Nat.mod_add_div _ _
    omega
  rcases lt_or_ge b (p+2^k) with u|u
  · exact h.aligned_price v l d lo u
  have t : 2^(p+2^(k+1)+1) ≤ x := (pow_le (by rw [pow_succ];omega)).trans l
  have j := h.back_exp d lo hi ((pow_le (Nat.le_succ _)).trans t) v
  have g := Nat.two_pow_pos k
  have w := (Triple.power_price j v t).1
  have a : b+2^(k+2) < p+2^(k+1+2) := by
    rw [pow_succ _ (k+1+1),pow_succ _ (k+1)]
    have := Nat.two_pow_pos (k+1)
    omega
  have y₀ := (pow_lt a).trans_le w
  exact ⟨y₀.le,fun z => (y₀.ne z.symm).elim⟩
termination_by b
decreasing_by omega

theorem Triple.price (h : Triple a x y) (v : x < y)
    (u : 2^b ≤ a) (d : a < 2^(b+1)) (l : 2^(b+2^k+1) ≤ x) :
    2^(b+2^(k+2)) ≤ y ∧ (y = 2^(b+2^(k+2)) → x = 2^(b+2^(k+1))) := by
  rw [pow_succ,Nat.mul_two] at d
  have w : 2^b+2^b ≤ x := by
    rw [←Nat.mul_two,←pow_succ]
    exact (pow_le (by have := Nat.two_pow_pos k;omega)).trans l
  exact (h.back_interval (dvd_refl _) u d w v).power_price v l

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Triple.price
