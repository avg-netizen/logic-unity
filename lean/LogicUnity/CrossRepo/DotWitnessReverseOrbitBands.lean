import LogicUnity.CrossRepo.DotWitnessReverseOrbitShell

namespace LogicUnity.CrossRepo.DotWitnessReverseOrbitBands

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppFiniteSourceSupply
open RealizeTapePointwise
open RoadWitnessRigid (actN_ge)
open DotWitnessReverseOrbitSpine
open DotWitnessReverseMixedSquare (Pair)

theorem crosses_floor {N d : ℕ} {g : LTerm} (P : 0<d)
    (C : sigN N g < 2^d.log2) (K : 2^(d.log2+1)<N) :
    2^(d.log2+1) ≤ actN N g d := by
  have Pow : 2^d.log2 ≤ d := Nat.log2_self_le P.ne'
  have H : 2*2^d.log2 < N := by rw [pow_succ,Nat.mul_comm] at K; exact K
  have A := ((returns_pow d.log2).barrier g H C).1.trans (actN_mono N g Pow)
  rwa [pow_succ,Nat.mul_comm]

theorem strict_above_floor {N m d : ℕ} {g : LTerm}
    (D : 2^m < d) (K : 2^(m+1)<N) (C : sigN N g < 2^m) :
    2^(m+1) < actN N g d := by
  have H : 2*2^m < N := by rw [pow_succ,Nat.mul_comm] at K; exact K
  have L := ((returns_pow m).barrier g H C).1
  rcases lt_or_ge (actN N g (2^m)) N with P|P
  · have LL : 2^(m+1) ≤ actN N g (2^m) := by rw [pow_succ,Nat.mul_comm]; exact L
    exact LL.trans_lt (actN_strict_active D P)
  · exact K.trans_le (P.trans (actN_mono N g D.le))

/-- A transition remaining strictly inside one dyadic band has a high
critical point; only a crossing can have a low critical point. -/
theorem stays_high {N m d : ℕ} {g : LTerm}
    (D : 2^m < d) (K : 2^(m+1)<N)
    (End : actN N g d ≤ 2^(m+1)) : 2^m ≤ sigN N g := by
  by_contra! C
  exact (strict_above_floor D K C).not_ge End

def lowCrossings (N : ℕ) : LTerm → ℕ
  | .gen => 0
  | .dot g w => lowCrossings N w +
    (if sigN N g < 2^(orbit N w 1).log2 then 1 else 0)

theorem crossing_count {N m : ℕ} (Big : 2^m<N) (_N0 : 9≤N)
    (w : LTerm) (B : orbit N w 1 ≤ 2^m) :
    lowCrossings N w ≤ (orbit N w 1).log2 := by
  induction w with
  | gen => simp [lowCrossings]
  | dot g w _ IH =>
    let d := orbit N w 1
    let d' := orbit N (.dot g w) 1
    have D : d ≤ d' := (actN_ge (orbit_le N w 1)).trans_eq (orbit_dot N g w 1).symm
    have P : 0 < d := by
      have C := orbit_le N w 0
      rcases C.lt_or_eq with C|C
      · exact Nat.zero_le _ |>.trans_lt (actN_moves (a:=w) C)
      · have E : d = N := by
          change actN N w (orbit N w 0) = N
          rw [C,actN_cap]
        omega
    have W := IH (D.trans B)
    change lowCrossings N w ≤ d.log2 at W
    have A : d' = actN N g d := orbit_dot N g w 1
    change lowCrossings N w + (if sigN N g < 2^d.log2 then 1 else 0) ≤ d'.log2
    split
    · rename_i L
      have K : 2^(d.log2+1)<N := by
        by_contra! Bad
        have F : d.log2 ≤ m := by
          have J := (Nat.le_log2 (Nat.two_pow_pos m).ne').mpr ((Nat.log2_self_le P.ne').trans (D.trans B))
          rwa [Nat.log2_two_pow] at J
        have Eq : d.log2 = m := by
          by_contra! C
          exact Bad.not_gt ((Nat.pow_le_pow_right (by decide) (by omega : d.log2+1≤m)).trans_lt Big)
        have H : d = 2^m := by
          have Pow := Nat.log2_self_le P.ne'
          rw [Eq] at Pow
          omega
        have DX : d < actN N g d := moves_active (a:=g) (by rw [Eq] at L; omega) (by omega)
        omega
      have Next : 2^(d.log2+1) ≤ d' := (crosses_floor P L K).trans_eq A.symm
      have Log := (Nat.le_log2 (P.trans_le D).ne').mpr Next
      omega
    · simpa using W.trans ((Nat.le_log2 (P.trans_le D).ne').mpr ((Nat.log2_self_le P.ne').trans D))

theorem middle_crossing_count {N : ℕ} (H : 257≤N) {w : LTerm} (P : Pair N 4 256 w) :
    lowCrossings N w ≤ 8 := by
  have E : orbit N w 1 = 256 := by rw [orbit_succ,orbit_zero,P.1,P.2]
  have B := crossing_count (show 2^8<N by omega) (show 9≤N by omega) w (by rw [E]; decide)
  rwa [E] at B

#print axioms stays_high
#print axioms crossing_count
#print axioms middle_crossing_count

end LogicUnity.CrossRepo.DotWitnessReverseOrbitBands
