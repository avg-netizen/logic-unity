import LogicUnity.CrossRepo.RealizeTapePointwisePrice

/-!
# Removing a factor of two from the trigger for the fourth-power bound

Let B = 2^b, D = 2^(2^k) and k > 0, with 2^(k+1) dividing b.
For a triple from B through x to y, even x = BD + 1 implies
y > BD^4. More generally BD < x < BD² implies the same.
A non-dyadic image at B forces an overshoot at 2B, so the
crossing argument still works below the old threshold 2BD.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction

variable {a b x y k N : ℕ} {f : LTerm}

/-- At a dyadic input, crossing a dyadic output by a single unit
forces at least the next two output levels at the doubled input. -/
theorem two_levels (z : actN N f 0 = 0)
    (w : 2^a < actN N f (2^b)) (v : actN N f (2^(b+1)) < N) :
    2^(a+2) ≤ actN N f (2^(b+1)) := by
  have l := pow_lt (Nat.lt_succ_self b)
  have s := (actN_mono N f l.le).trans_lt v
  have t := (jump_pow b).transport (Nat.two_pow_pos _) l
    (lt_of_not_ge fun u => v.ne (actN_sat u _)) v
  rw [z] at t
  rcases lt_or_ge (actN N f (2^b)) (2^(a+1)) with h|h
  · have r := (Slide.zero (2^(a+1))).round (by simpa using w) (by simpa using h)
      (actN_strict_active l s) t
    simpa only [Nat.zero_add] using r.le
  have r := growth_across z (Nat.le_succ b) h v
  simpa using r

theorem Triple.sharp_price (t : Triple (2^b) x y) (v : x < y)
    (d : 2^(k+1) ∣ b) (h : 0 < k) (l : 2^(b+2^k) < x) :
    2^(b+2^(k+2)) ≤ y ∧ (y = 2^(b+2^(k+2)) → x = 2^(b+2^(k+1))) := by
  rcases lt_or_ge x (2^(b+2^(k+1))) with u|u
  · let N := y+1
    have yN : y < N := Nat.lt_succ_self _
    have m : 2 ≤ 2^k := pow_le h
    have a := (pow_lt (show b < b+2^k by omega)).trans l
    obtain ⟨f,c,r,e⟩ := (triple_iff (a.trans (v.trans yN)) (v.trans yN) yN).mp t
    have z := actN_fix ((Nat.two_pow_pos _).trans_eq c.symm)
    have w := (actN_mono N f l.le).trans_lt (e.trans_lt yN)
    have i := pow_lt (show b+2^k-1 < b+2^k by omega)
    have j := (actN_mono N f i.le).trans_lt w
    have g : b+1 ≤ b+2^k-1 := by omega
    have g₁ := two_levels z (l.trans_eq r.symm) ((actN_mono N f (pow_le g)).trans_lt j)
    have g₂ := growth_across z g g₁ j
    have cross : 2^(b+2^(k+1)) ≤ actN N f (2^(b+2^k)-1) :=
      (pow_le (by rw [pow_succ _ k];omega)).trans
        (g₂.trans (actN_mono N f (Nat.le_sub_one_of_lt i)))
    have s := Scale.divides d
    have t' := (s.restrict (pow_le (Nat.le_succ k))).returns.bridge s.returns
      (((Nat.two_pow_pos _).trans a).trans_eq r.symm) (r.trans_lt u) cross w
    rw [show b+2^(k+1)+2^(k+1) = b+2^(k+2) by rw [pow_succ _ (k+1)];omega] at t'
    have y₀ := t'.trans_lt ((actN_strict_active l w).trans_eq e)
    exact ⟨y₀.le,fun eq => (y₀.ne eq.symm).elim⟩
  exact t.power_price v ((pow_le (by rw [pow_succ _ k];have := Nat.two_pow_pos k;omega)).trans u)

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.two_levels
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Triple.sharp_price
