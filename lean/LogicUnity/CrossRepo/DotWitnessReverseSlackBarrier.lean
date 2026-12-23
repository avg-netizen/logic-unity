import LogicUnity.CrossRepo.DotWitnessReverseBlock
import LogicUnity.CrossRepo.RealizeTapePointwiseDiagonal

namespace LogicUnity.CrossRepo.DotWitnessReverseSlackBarrier

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical (Leveled)
open AppFiniteCriticalAction
open AppSingleLevelQiEvaluator (finite_gap)
open RealizeTapeRecognition RealizeTapePointwise
open DotWitnessReverseBlock (chart_return_block)

private theorem chart_gap {H : Leveled} {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {i j b n : ℕ} (IJ : i < j) (J : j < xs.length)
    (B : read xs i=b) (Above : read xs 0 < 2^n) (Pos : 0 < b) (D : 2^n ∣ b) :
    b+2^n ≤ read xs j := by
  have BL := Nat.le_of_dvd Pos D
  let p := b-2^n
  have DP : 2^n ∣ p := Nat.dvd_sub D (dvd_refl _)
  have S : Slide p (2^n) := Slide.divides DP
  have R : Returns b p := by
    have A := S.returns (returns_pow n) le_rfl
    rwa [show p+2^n=b by dsimp [p]; omega,Nat.add_zero] at A
  have Ne : 0 < i := by
    by_contra! K
    have E : i=0 := by omega
    rw [E] at B
    omega
  have U := chart_return_block H X Ne IJ J R (Above.trans_le BL) B.ge
  dsimp [p] at U
  omega

/-- Uniform slack obstruction for the forced-reversal geometry, without
requiring the owner b itself to be dyadic. The first output window above b
has width 2^n, its largest dyadic divisor. One named point b+y forces y
past that width, and the two named inputs y,u force u past twice that
width. An exact translation to the request (or slack smaller than the
width) would contradict the aligned-triple law. -/
theorem forced_slack {H : Leveled} {P : Pat} {xs : List ℕ} (X : Admitted P xs)
    {iy iu ib iv b y u n N : ℕ} {w : LTerm}
    (Yu : iy < iu) (Ui : iu < xs.length) (Bv : ib < iv) (Vi : iv < xs.length)
    (Y : read xs iy=y) (U : read xs iu=u)
    (B : read xs ib=b) (V : read xs iv=b+y)
    (Above : read xs 0 < 2^n) (Pos : 0 < b) (D : 2^n ∣ b) (Exact : ¬2^(n+1) ∣ b)
    (Start : actN N w 0=b) (Seen : actN N w u < N) :
    b+u+2^n ≤ actN N w u := by
  have YO := chart_gap (H:=H) X Bv Vi B Above Pos D
  rw [V] at YO
  have YL : 2^n ≤ y := by omega
  have Pi : 0 < iy := by
    by_contra! Non
    have E : iy=0 := by omega
    rw [E] at Y
    omega
  have End := chart_return_block H X Pi Yu Ui (returns_pow n) Above (Y.symm ▸ YL)
  rw [U,Nat.add_zero] at End
  have UN : u < N := by
    by_contra! A
    exact Seen.ne (actN_sat A w)
  have PosL := Nat.two_pow_pos n
  have Cap : 2*2^n < N := by omega
  have A1 := (actN_mono N w (show 2^n ≤ u by omega)).trans_lt Seen
  have A2 := (actN_mono N w End).trans_lt Seen
  have R : Triple 0 (2^n) (2*2^n) := (returns_pow n).triple
  have T := R.transport (f:=w) PosL (by omega : 2^n < 2*2^n) Cap A2
  rw [Start] at T
  have Between := actN_strict_active (a:=w) (show 2^n < 2*2^n by omega) A1
  have Low := finite_gap w (show 0 ≤ 2^n by omega) A1
  rw [Start] at Low
  have High : 3*actN N w (2^n) ≤ 2*b+actN N w (2*2^n) := by
    by_contra! Short
    exact Exact (T.aligned (n:=n) Between Short (by omega))
  have Gap := finite_gap w End Seen
  omega

#print axioms forced_slack

end LogicUnity.CrossRepo.DotWitnessReverseSlackBarrier
