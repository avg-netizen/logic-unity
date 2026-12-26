import LogicUnity.CrossRepo.CodexForwardEight
import LogicUnity.CrossRepo.DotWitnessRaisedBandCompression
import LogicUnity.CrossRepo.RealizeTapePointwiseWidth

/-!
# Consecutive cells after a high multiple

If h fixes B and sends R to the cap, then so does h·k at B whenever
k sends B to at least R. The induced period bound makes the next cell
in row h consecutive. This proves the run by induction, without a bound
on the number of cells to be traversed.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise (Returns pow_le pow_lt numeral_at)
open RealizeTapePointwise.Width (In red)

variable {B R N x k a q d : ℕ} {h : LTerm}

theorem upper_cut_dead (dv : 8 ∣ a) (size : 2^(a+8) < N)
    (cap : N ≤ 2^(a+2^2059)) (lo : 2^(a+1) < sigN N h)
    (hi : sigN N h < 2^(a+8)) : actN N h (2^(a+8)) = N := by
  by_contra ne
  have small := lt_of_le_of_ne (show actN N h (2^(a+8)) ≤ N from sigN_le _ _) ne
  obtain ⟨y,z,l,u,b,t⟩ := (eight_return dv).reduce h size hi (actN_fix lo) small
  exact ((b.trans_lt small).trans_le cap).not_ge (four_column dv l u t)

theorem band_before (r : Returns (2^(q+d)) (2^q)) (size : 2^(q+d+d) ≤ N)
    (kp : 0 < k) (ks : k+1 < 2^(2^(q+d))) :
    2^(q+d+d) ≤ actN N (shiftWord (k-1)) (2^(q+d)) := by
  let f := shiftWord (k-1)
  let B := 2^(q+d)
  change k+1 < 2^B at ks
  have bn : B ≤ N := (pow_le (Nat.le_add_right ..)).trans size
  have high := pow_le bn
  have v : evalL N f = k := numeral_at kp (by omega)
  have low : sigN N f < B := by
    apply lt_of_not_ge
    rw [sigN_at_table _ bn,v]
    exact Nat.not_dvd_of_pos_of_lt kp (by omega)
  have u : actN N f 0 < B := by
    apply lt_of_not_ge
    rw [actN,sigN_at_table _ bn]
    have e : evalL N (.dot f (dyadic 0)) = k+1 := by
      change value (2^N) (evalL N f) (evalL N (dyadic 0)) = _
      rw [v,dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _)
        (In.pow (Nat.zero_le N)).2,pow_zero]
      exact (value_source _).first kp (by omega)
    rw [e]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) ks
  by_contra! small
  exact small.not_ge (DotWitnessRaisedBand.small_band r f low u (small.trans_le size) small.le).1

theorem block_hit (bn : B ≤ N) (ev : evalL N h = x)
    (fixB : actN N h B = B) (dead : actN N h R = N)
    (kp : 0 < k) (kn : k ≤ 2^N)
    (cross : R ≤ actN N (shiftWord (k-1)) B) :
    RealizeTapePointwise.Width.Hit N (RealizeTapePointwise.Width.cell N x k) B := by
  let w := shiftWord (k-1)
  have v : evalL N w = k := numeral_at kp kn
  have growth := (actN_mono N h cross)
  rw [dead,← actN_app N h w B,fixB] at growth
  have e := (sigN_zero (.dot (.dot h w) (dyadic B)) (le_refl N)).mpr growth
  change value (2^N) (value (2^N) (evalL N h) (evalL N w)) (evalL N (dyadic B)) = 2^N at e
  rw [ev,v,dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _) (pow_le bn)] at e
  exact e

theorem block_run (bn : B ≤ N) (ev : evalL N h = x)
    (fixB : actN N h B = B) (dead : actN N h R = N)
    (all : ∀ i, 0 < i → i+1 < 2^B → R ≤ actN N (shiftWord (i-1)) B)
    (dv : 2^B ∣ x) (kp : 0 < k) (ks : k+1 < 2^B) (xn : x+k < 2^N) :
    RealizeTapePointwise.Width.cell N x k = x+k ∧
      RealizeTapePointwise.Width.Hit N (x+k) B := by
  have xp : 0 < x := (evalL_range _ _).1.trans_eq ev
  induction k with
  | zero => omega
  | succ k ih =>
    have eq : RealizeTapePointwise.Width.cell N x (k+1) = x+(k+1) := by
      by_cases z : k = 0
      · rw [z]
        exact (value_source _).first xp (by omega)
      have pos : 0 < k := by omega
      obtain ⟨prev,period⟩ := ih pos (by omega) (by omega)
      have r : red B (x+1) = 1 := by
        have mod : x+1 ≡ 1 [MOD 2^B] := by
          simpa using (Nat.modEq_zero_iff_dvd.mpr dv).add_right 1
        exact (RealizeTapePointwise.Width.red_eq (by omega) Nat.one_pos mod).trans (In.one B).fix
      rw [RealizeTapePointwise.Width.cell,
        (value_source _).next xp (by omega) pos (by omega)]
      change RealizeTapePointwise.Width.cell N (RealizeTapePointwise.Width.cell N x k) (x+1) = _
      rw [prev,period.period ⟨by omega,by omega⟩ ⟨by omega,by omega⟩,r]
      exact (value_source _).first (by omega) (by omega)
    exact ⟨eq,eq ▸ block_hit bn ev fixB dead kp (by omega) (all _ kp ks)⟩

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.upper_cut_dead
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.block_run
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.band_before
