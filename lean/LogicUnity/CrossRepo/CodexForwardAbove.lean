import LogicUnity.CrossRepo.CodexForwardRecord
import LogicUnity.CrossRepo.CodexForwardWindow

/-!
# The lower period record is necessary throughout the open band

The shifted triple at any roof strictly below eight widths excludes
all earlier live rows at the preceding cut. Thus every sufficiently
small live offset at this roof acts on the seed by literal addition.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise (Scale pow_le pow_lt exp_le Triple triple_iff numeral_at)
open RealizeTapePointwise.Width (In red red_eq)
open DotWitnessForkRecord (EarlierLive)
open GeminiWitnessForwardFiveD (two_step_scale_bound)

variable {B R N W q d k x i : ℕ} {h : LTerm}

theorem Frame.half_pair (r : Frame q d) :
    Triple (2^(q+d)) (2^(q+d+d/2)) (2^(q+d+d)) := by
  have room := r.room
  obtain ⟨k,e⟩ := r.gap
  have dv := dvd_add r.divides (dvd_refl d)
  cases k with
  | zero => rw [e,pow_zero] at room;omega
  | succ k =>
    have half : d/2=2^k := by rw [e,pow_succ];omega
    rw [half,e]
    rw [e] at dv
    exact (Scale.divides dv).jump

theorem Frame.no_previous (r : Frame q d)
    (rw' : 2^(q+d+d) < W) (cap : W < 2^(q+8*d))
    (mid : Triple (2^(q+d+d/2)) (2^(q+d+d)) W) :
    ¬ EarlierLive (2^(q+d)) (2^(q+d+d)) (2^q) := by
  have room := r.room
  have u := mid.back rw' r.half_pair (pow_lt (by omega)) (pow_lt (by omega)) le_rfl
  obtain ⟨k,e⟩ := r.gap
  cases k with
  | zero => rw [e,pow_zero] at room;omega
  | succ k =>
    subst d
    intro early
    have t := (alt_iff_mid r.divides).mp ((earlier_iff_alt r).mp early)
    have half : 2^(k+1)=2*2^k := by rw [pow_succ,Nat.mul_comm]
    have l := u.back rw' t (pow_lt (by omega)) (pow_lt (by omega)) le_rfl
    have full : q+2^(k+1)+2^(k+1) = q+4*2^k := by omega
    rw [full] at rw' l
    have dv : 4*2^k ∣ q := by
      rw [show 4*2^k = 2^(k+1)+2^(k+1) by omega]
      exact r.aligned
    have low := two_step_scale_bound (Nat.two_pow_pos k) le_rfl dv rw' l
    exact cap.not_ge ((pow_le (by omega)).trans low)

theorem Frame.previous_strict (_r : Frame q d)
    (no : ¬ EarlierLive (2^(q+d)) (2^(q+d+d)) (2^q))
    (rn : 2^(q+d+d) < N) (pos : 0 < i) (early : i < seed q d) :
    2^(q+d+d) < actN N (shiftWord (i-1)) (2^(q+d)) := by
  by_contra! low
  have b : 2^(2^(q+d)) ≤ 2^(2^(q+d+d)+1) :=
    pow_le ((pow_le (Nat.le_add_right ..)).trans (Nat.le_succ _))
  have num : evalL (2^(q+d+d)+1) (shiftWord (i-1)) = i :=
    numeral_at pos (early.le.trans ((Nat.sub_le ..).trans b))
  apply no
  refine ⟨_,num.trans_lt early,?_⟩
  rw [actN_project rn]
  exact (min_le_right ..).trans low

theorem run_until (xp : 0 < x) (dv : 2^B ∣ x)
    (kp : 0 < k) (xn : x+k < 2^N)
    (all : ∀ i, 0 < i → i < k →
      RealizeTapePointwise.Width.Hit N (RealizeTapePointwise.Width.cell N x i) B) :
    RealizeTapePointwise.Width.cell N x k = x+k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases z : k=0
    · rw [z]
      exact (value_source _).first xp (by omega)
    have pos : 0 < k := by omega
    have prev := ih pos (by omega) fun i ip l => all i ip (by omega)
    have period := all k pos (Nat.lt_succ_self _)
    rw [prev] at period
    have r : red B (x+1) = 1 := by
      have mod : x+1 ≡ 1 [MOD 2^B] := by
        simpa using (Nat.modEq_zero_iff_dvd.mpr dv).add_right 1
      exact (red_eq (by omega) Nat.one_pos mod).trans (In.one B).fix
    rw [RealizeTapePointwise.Width.cell,
      (value_source _).next xp (by omega) pos (by omega)]
    change RealizeTapePointwise.Width.cell N (RealizeTapePointwise.Width.cell N x k) (x+1) = _
    rw [prev,period.period ⟨by omega,by omega⟩ ⟨by omega,by omega⟩,r]
    exact (value_source _).first (by omega) (by omega)

theorem Frame.offset_sum (r : Frame q d)
    (no : ¬ EarlierLive (2^(q+d)) (2^(q+d+d)) (2^q))
    (rw' : 2^(q+d+d) < W)
    (lo : 2^(q+d) < sigN (W+1) h)
    (live : actN (W+1) h (2^(q+d+d)) = W)
    (ev : evalL (W+1) h = x) (size : x + seed q d < 2^(W+1)) :
    RealizeTapePointwise.Width.cell (W+1) x (seed q d) = x + seed q d := by
  have xp := (evalL_range _ _).1.trans_eq ev
  have rn := rw'.trans (Nat.lt_succ_self _)
  have bn := ((pow_le (Nat.le_add_right ..)).trans_lt rn).le
  have dv : 2^(2^(q+d)) ∣ x := by rw [←ev];exact (sigN_at_table h bn).mp lo.le
  have dead : actN (W+1) h (2^(q+d+d)+1) = W+1 := by
    have gt := live.symm.trans_lt
      (actN_strict_active (Nat.lt_succ_self _) (live.trans_lt (Nat.lt_succ_self _)))
    exact le_antisymm (sigN_le _ _) gt
  apply run_until xp dv r.seed_size.1 size
  intro i ip early
  exact block_hit bn ev (actN_fix lo) dead ip (by omega)
    (r.previous_strict no rn ip early)

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Frame.no_previous
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Frame.offset_sum
