import LogicUnity.CrossRepo.DotWitnessReverseRoofCaps

namespace LogicUnity.CrossRepo.DotWitnessReverseTwoCaps

open Proofs.III25
open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical AppFiniteCriticalAction RealizeTapePointwise
open RealizeTapeRecognition RealizeCompletion
open RealizeQiCompletion (middle)
open AppMovingObserver
open DotWitnessReverseMiddleDuel DotWitnessReverseOneRoof DotWitnessReverseRoofCaps

/-- A witness in the lower cap. The exact third point is immaterial:
the room bound only asks the fourth column to be nonterminal. -/
def LowerVisible (R : ℕ) : Prop :=
  ∃ a, 0 < a ∧ a ≤ 2^(R+1) ∧ PositiveResidue (2^257) a = rowRoot ∧
    value (2^(R+1)) a 4 ≠ 2^(R+1)

theorem visible_supplies_triple {R : ℕ} (Gate : 256 ≤ R) (Show : LowerVisible R) :
    ∃ r ≤ R, 256 < r ∧ Triple 4 256 r := by
  obtain ⟨a,A,U,E,F⟩ := Show
  let N := R+1
  have L : 256 < N := by dsimp [N]; omega
  let w := shiftWord (a-1)
  have W : evalL N w = a := numeral_at A U
  have Z : evalL 257 w = rowRoot := by rw [←evalL_residue L,W,E]
  obtain ⟨C,B,P⟩ := (row_start_iff L).mpr Z
  let r := actN N w 2
  have K : r < N := by
    by_contra! B
    have T := (sigN_zero (.dot w (dyadic 2)) (show N ≤ N from le_rfl)).mpr B
    change value (2^N) (evalL N w) (evalL N (dyadic 2)) = 2^N at T
    rw [W,dyadic_eval,positiveResidue_identity (by decide : 0 < (2:ℕ)^2)
      (Nat.pow_le_pow_right (by decide) (show 2≤N by omega))] at T
    exact F T
  have R' : 256 < r := P.symm.trans_lt
    (actN_strict_active (a := w) (by decide : 1<2) (P.symm ▸ L))
  obtain ⟨j0,J0,J1,_,_⟩ := generator_small (show 9≤N by omega)
  let g := LTerm.dot w .gen
  have Cg : sigN N g = 4 := by dsimp [g]; rw [sigN_app,j0,B]
  have G0 := actN_app N w .gen 0
  have G1 := actN_app N w .gen 1
  rw [B,J0,P] at G0
  rw [P,J1] at G1
  exact ⟨r,Nat.le_of_lt_succ K,R',
    (triple_iff (show 4<N by omega) L K).mpr ⟨g,Cg,G0,G1⟩⟩

/-- A positive lower-cap witness and a universal exclusion in one
larger admitted roof cap settle (R) negatively on the fixed face. -/
theorem two_caps_refute (H : Leveled) {R U : ℕ} (Gate : 256 ≤ R) (L : R < U)
    (Roof : Admitted middle (At U)) (Yes : LowerVisible R) (No : Excludes R U) :
    ¬ Descends H middle 3 := by
  obtain ⟨r,Bound,Rp,T⟩ := visible_supplies_triple Gate Yes
  exact one_roof_exclusion_fails H Roof Rp T
    (fun s Ls => (roof_exclusion_iff Gate L).mp No s (Ls.trans Bound))

#print axioms visible_supplies_triple
#print axioms two_caps_refute

end LogicUnity.CrossRepo.DotWitnessReverseTwoCaps
