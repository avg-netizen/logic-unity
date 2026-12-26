import LogicUnity.CrossRepo.CodexForwardFour

/-!
# Raised gap eight from the second pin

At gap eight the first pin is one level too low for the column estimate.
Use the return from the end of the source to the *second* pin, and round
the start of the crossing down through the successive blocks of lengths
four and two. This applies to every matching word, regardless of its code.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeQiUniversality
open RealizeTapePointwise (Triple pow_lt pow_le exp_lt exp_le Returns Scale)
open GeminiWitnessForwardD4Tower2059 (triple_q1_q2_q8)
open GeminiWitnessForwardFiveD (fork_d2_of_dvd)

variable {q n y z c : ℕ} {H : Leveled} {f : (initial H).A}

theorem eight_return (dv : 8 ∣ q) : Returns (2^(q+8)) (2^(q+1)) := by
  have d : 2^2 ∣ q+4 := dvd_add ((by decide : 2^2 ∣ 8).trans dv) (dvd_refl _)
  exact .step (pow_lt (by omega)) (triple_q1_q2_q8 dv)
    (.step (pow_lt (by omega)) (fork_d2_of_dvd dv) (Scale.divides d).returns)

theorem eight_cross (dv : 8 ∣ q) (h : Cross (2^(q+1)) (2^(q+8)) z) :
    2^(q+2^2059) ≤ z := by
  obtain ⟨c,l,u,y,hy,yz,t⟩ := h
  by_cases hi : 2^(q+4) ≤ c
  · exact four_cross dv ⟨c,hi,u,y,hy,yz,t⟩
  have lo : 2^c.log2 ≤ c := Nat.log2_self_le ((Nat.two_pow_pos _).trans_le l).ne'
  have hi' : c < 2^(c.log2+1) := Nat.lt_log2_self
  have upper := exp_lt (lo.trans_lt (not_le.mp hi))
  have lower := exp_lt (l.trans_lt hi')
  have t' := t.back_interval (dvd_refl _) lo (by rw [←Nat.mul_two,←pow_succ];exact hi')
    (by rw [←Nat.mul_two,←pow_succ];exact (pow_le (by omega)).trans hy) yz
  apply four_column dv hy yz
  by_cases eq : c.log2 = q+1
  · rwa [eq] at t'
  have d : 2^1 ∣ q+2 := dvd_add ((by decide : 2^1 ∣ 8).trans dv) (dvd_refl _)
  have t2 := t'.back_exp d (by omega) (by omega) ((pow_le (by omega)).trans hy) yz
  exact t2.back yz (triple_q1_q2_q8 dv) (pow_lt (by omega)) (pow_lt (by omega)) hy

theorem eight_tight (r : Range q 8 n) (w : Holds H q 8 n f) (small : n < 8+2^2059) :
    Tight H q 8 f := by
  by_contra bad
  have a := r.toFrame.divides
  have e : (initial H).act f (2^(q+1)) = 2^(q+8+1) := w.2 1 (by simp [pins])
  have u := w.lower 7
  have b := u.eq_or_lt.resolve_left (fun h =>
    bad fun j l => fill w.zero w.first h.symm (Nat.le_of_lt_succ l))
  have cr := end_cross (a:=q+7) (eight_return a) w.zero
    (e.trans_le (pow_le (by omega))) b
  rw [e,show q+8+7+1 = q+8+8 by omega] at cr
  have bound := eight_cross (dvd_add a (dvd_refl 8)) cr
  change _ ≤ (initial H).act f (2^(q+8)) at bound
  rw [w.endpt, Nat.add_assoc] at bound
  exact (pow_lt (Nat.add_lt_add_left small q)).not_ge bound

theorem eight_every (r : Range q 8 n) (H : Leveled) (small : n < 8+2^2059) :
    Every H q 8 n := by
  have tight := eight_tight r (r.winner_ok H) small
  exact fun L pr ne => (r.all_hits H pr ne).mpr fun i m => tight i (pr.2 i m).2

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.eight_every
