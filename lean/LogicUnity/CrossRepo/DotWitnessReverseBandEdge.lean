import LogicUnity.CrossRepo.DotWitnessReverseOrbitBands

namespace LogicUnity.CrossRepo.DotWitnessReverseBandEdge

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction
open RealizeTapePointwise
open Proofs.III25
open RoadWitnessRigid (bit_clear same_residue)

variable {a d : ℕ}

/-- The right endpoint extends the affine shift one more level,
where the shifted action is capped. -/
private theorem slide_edge (R : Returns a 0) (i : ℕ) :
    actN (2*a+1) (jumpWord a) i = a + min (a+1) i := by
  obtain ⟨_,A,B⟩ := R.actions
  rcases le_or_gt i a with L|L
  · rw [min_eq_right (by omega)]
    exact shift_interval A B (Nat.lt_succ_self _) L
  · have Q : actN (2*a+1) (jumpWord a) a < 2*a+1 := by rw [B]; omega
    have T := actN_strict_active (a:=jumpWord a) L Q
    rw [B] at T
    rw [min_eq_left (by omega)]
    have C : actN (2*a+1) (jumpWord a) i ≤ 2*a+1 := sigN_le _ _
    omega

theorem action_edge (R : Returns a 0) (w : LTerm) (i : ℕ) (I : i≤a) :
    actN (2*a+1) (.dot (jumpWord a) w) (a+i) = a + actN (a+1) w i := by
  have E := actN_app (2*a+1) (jumpWord a) w i
  rwa [slide_edge R i,min_eq_right (by omega : i≤a+1),slide_edge R,
    ←actN_project (show a+1≤2*a+1 by omega)] at E

theorem onto_edge (R : Returns a 0) {g : LTerm}
    (High : a ≤ sigN (2*a+1) g) (Low : evalL (2*a+1) g ≤ 2^(2*a)) :
    ∃ w, evalL (2*a+1) (.dot (jumpWord a) w) = evalL (2*a+1) g := by
  obtain ⟨j,J⟩ := (sigN_at_table g (show a≤2*a+1 by omega)).mp High
  have JP : 0<j := by
    have G := (evalL_range (2*a+1) g).1
    rw [J] at G
    exact Nat.pos_of_mul_pos_left G
  have JL : j ≤ 2^a := by
    rw [J,show 2*a=a+a by omega,pow_add] at Low
    exact Nat.le_of_mul_le_mul_left Low (Nat.two_pow_pos _)
  let w := shiftWord (j-1)
  refine ⟨w,?_⟩
  have E : evalL (2*a+1) (jumpWord a) = 2^a-1 :=
    numeral_at (Nat.sub_pos_of_lt (Nat.one_lt_two_pow R.lt.ne')) (by
      have A : (2:ℕ)^a ≤ 2^(2*a+1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega)
  change value (2^(2*a+1)) (evalL (2*a+1) (jumpWord a)) (evalL (2*a+1) w) = _
  rw [E,show evalL (2*a+1) w = j from numeral_at JP
    (JL.trans (Nat.pow_le_pow_right (by decide) (by omega))),J]
  exact R.linear JP JL

/-- The local last-edge question reflects across the extra endpoint:
the attained output itself forces the high-critical word into the
observable lower half of the translated table. -/
theorem edge_iff (R : Returns a 0) (D : d<a) :
    (∃ g, a≤sigN (2*a+1) g ∧ actN (2*a+1) g (a+d)=2*a) ↔
      ∃ w, actN (a+1) w d=a := by
  constructor
  · rintro ⟨g,G,E⟩
    have B := bit_clear (by omega : 2*a<2*a+1) E (by omega : a+d<2*a)
    obtain ⟨w,W⟩ := onto_edge R G B.le
    have T := (same_residue W).2 (a+d)
    rw [E,action_edge R w d D.le] at T
    exact ⟨w,by omega⟩
  · rintro ⟨w,W⟩
    refine ⟨.dot (jumpWord a) w,?_,?_⟩
    · rw [sigN_app,slide_edge R]
      omega
    · rw [action_edge R w d D.le,W]
      omega

/-- Any last edge from the interior of the upper dyadic band into 256
already has a translated representative at cap 257. All observations in
that cap, not just the endpoint, are preserved. -/
theorem last_edge_256 {g : LTerm} (D : 128<d) (U : d<256) (E : actN 257 g d=256) :
    ∃ w, evalL 257 (.dot (jumpWord 128) w) = evalL 257 g ∧
      actN 129 w (d-128) = 128 := by
  have High : 128 ≤ sigN 257 g := DotWitnessReverseOrbitBands.stays_high
    (m:=7) D (by decide) (E.le)
  have Low : evalL 257 g < 2^256 := bit_clear (by decide : 256<257) E U
  obtain ⟨w,W⟩ := onto_edge (returns_pow 7) High Low.le
  have Eq := (same_residue W).2 d
  change actN 257 ((jumpWord 128).dot w) d = actN 257 g d at Eq
  have R : Returns 128 0 := returns_pow 7
  have A := action_edge R w (d-128) (by omega)
  rw [show 128+(d-128) = d by omega] at A
  change actN 257 ((jumpWord 128).dot w) d = 128+actN 129 w (d-128) at A
  rw [E,A] at Eq
  exact ⟨w,W,by omega⟩

#print axioms onto_edge
#print axioms last_edge_256
#print axioms edge_iff

end LogicUnity.CrossRepo.DotWitnessReverseBandEdge
