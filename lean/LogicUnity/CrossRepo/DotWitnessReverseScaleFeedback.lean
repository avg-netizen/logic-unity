import LogicUnity.CrossRepo.RealizeTapePointwiseGeometric
import LogicUnity.CrossRepo.RealizeFiniteOrbits

namespace LogicUnity.CrossRepo.DotWitnessReverseScaleFeedback

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppFiniteCriticalAction AppDyadicCritical
open RealizeRowSolver (witness)
open RealizeFiniteOrbits RealizeTapePointwise

/-- Feed a known dyadic output back into the same action through a
scale motion. One can iterate this without computing any table
at a level as high as the output of the resulting bound. -/
theorem scale_feedback {N c d x e : ℕ} {f : LTerm}
    (C : 0 < c) (D : c ≤ 2^d)
    (Crit : sigN N f = 2^c)
    (First : actN N f (2^c) = 2^x)
    (Cap : 2^(2^(d+1)) < N)
    (In : 2^e ≤ actN N f (2^(2^d)))
    (Top : actN N f (2^(c+2^d)) < N) :
    2^(e+x) ≤ actN N f (2^(c+2^d)) := by
  obtain ⟨g,Cg,G⟩ := (Scale.zero (2^(d+1))).motion (by simpa using Cap)
  have Fix1 : actN N f 1 = 1 := actN_fix (by rw [Crit]; exact Nat.one_lt_two_pow C.ne')
  let F := LTerm.dot f g
  have Fc : sigN N F = 1 := by
    change sigN N (.dot f g) = 1
    rw [sigN_app,Cg,pow_zero,Fix1]
  have F0 : actN N F 0 = 0 := actN_fix (Fc.symm ▸ Nat.zero_lt_one)
  have G0 : actN N g 1 = 2^(2^d) := by simpa using G 0 le_rfl (by simp)
  have Gc : actN N g (2^c) = 2^(c+2^d) := by simpa using G c (Nat.zero_le c) (by simpa using D)
  have F1 := actN_app N f g 1
  rw [Fix1,G0] at F1
  have Fx := actN_app N f g (2^c)
  rw [First,Gc] at Fx
  have B := growth_across F0 (i := 0) (j := x) (Nat.zero_le x)
    (show 2^e ≤ actN N F (2^0) from In.trans_eq F1.symm) (Fx.symm ▸ Top)
  rw [Nat.sub_zero] at B
  change 2^(e+x) ≤ actN N (.dot f g) (2^x) at B
  exact B.trans_eq Fx

/-- For the base-point middle orbit, the third and fourth points have
genuine exponent-amplified lower bounds, not simply the chart shell
bounds. The proof is valid when either of those points is not a power
of two. It does not compute either minimum. -/
theorem middle_orbit_lower {r p : ℕ} (W : (witness [4,256,r,p] 1).isSome = true) :
    2^26 ≤ r ∧ 2^56 ≤ p := by
  let N := (2:ℕ)^32 + p + r + 257
  have PN : p < N := by dsimp [N]; omega
  have RN : r < N := by dsimp [N]; omega
  have B : ∀ i ∈ [4,256,r,p], i < N := by
    intro i I
    simp at I
    rcases I with rfl|rfl|rfl|rfl <;> dsimp [N] at * <;> omega
  obtain ⟨f,C,F⟩ := (witness_at B 1).mp W
  have Crit : sigN N f = 4 := C.2
  have G : actN N f (2^2) = 2^8 := F 0 (by change 0+1<4; decide)
  have R : actN N f (2^8) = r := F 1 (by change 1+1<4; decide)
  have P : actN N f r = p := F 2 (by change 2+1<4; decide)
  have Fix : actN N f 0 = 0 := actN_fix (by rw [Crit]; decide)
  have V {i : ℕ} (I : i ≤ 8) : actN N f (2^i) < N :=
    ((actN_mono N f (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) I)).trans_eq R).trans_lt RN
  have W {i : ℕ} (I : 2^i ≤ r) : actN N f (2^i) < N :=
    ((actN_mono N f I).trans_eq P).trans_lt PN
  have Cap1 : (2:ℕ)^(2^(1+1)) < N := by dsimp [N]; omega
  have Cap2 : (2:ℕ)^(2^(2+1)) < N := by dsimp [N]; omega
  have Cap3 : (2:ℕ)^(2^(3+1)) < N := by dsimp [N]; omega
  have Cap4 : (2:ℕ)^(2^(4+1)) < N := by dsimp [N]; omega
  have L4 : 2^16 ≤ actN N f (2^4) :=
    scale_feedback (c := 2) (d := 1) (x := 8) (e := 8) (by decide) (by decide)
      Crit G Cap1 G.ge (V (show 2+2^1≤8 by decide))
  have L6 : 2^24 ≤ actN N f (2^6) :=
    scale_feedback (c := 2) (d := 2) (x := 8) (e := 16) (by decide) (by decide)
      Crit G Cap2 L4 (V (show 2+2^2≤8 by decide))
  have L8 : 2^26 ≤ actN N f (2^8) :=
    growth_across Fix (i := 6) (j := 8) (by decide) L6 (V le_rfl)
  have R' : 2^26 ≤ r := L8.trans_eq R
  have L10 : 2^34 ≤ actN N f (2^10) :=
    scale_feedback (c := 2) (d := 3) (x := 8) (e := 26) (by decide) (by decide)
      Crit G Cap3 L8 (W ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by decide : 10 ≤ 26)).trans R'))
  have L16 : 2^40 ≤ actN N f (2^16) :=
    growth_across Fix (i := 10) (j := 16) (by decide) L10
      (W ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by decide : 16 ≤ 26)).trans R'))
  have L18 : 2^48 ≤ actN N f (2^18) :=
    scale_feedback (c := 2) (d := 4) (x := 8) (e := 40) (by decide) (by decide)
      Crit G Cap4 L16 (W ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by decide : 18 ≤ 26)).trans R'))
  have L26 : 2^56 ≤ actN N f (2^26) :=
    growth_across Fix (i := 18) (j := 26) (by decide) L18 (W R')
  exact ⟨R',L26.trans ((actN_mono N f R').trans_eq P)⟩

#print axioms scale_feedback
#print axioms middle_orbit_lower

end LogicUnity.CrossRepo.DotWitnessReverseScaleFeedback
