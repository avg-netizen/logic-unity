import LogicUnity.CrossRepo.DotWitnessReverseOneRoof
import LogicUnity.CrossRepo.DotWitnessReversePairResidue

namespace LogicUnity.CrossRepo.DotWitnessReverseRoofCaps

open Proofs.III25
open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical AppFiniteCriticalAction AppFiniteSourceSupply
open AppMovingObserver
open RealizeTapePointwise RealizeFiniteOrbits RealizeRowSolver
open RoadWitnessRigid (middle_replies row_five succ_residue)
open DotWitnessReversePairResidue DotWitnessReverseMiddleDuel

def rowRoot : ℕ := 2^256-17

/-- Both terminal column tests have a single residue class to inspect.
The starter condition is for the row word, not its orbit successor. -/
theorem row_start_iff {N : ℕ} {w : LTerm} (L : 256 < N) :
    (sigN N w = 0 ∧ actN N w 0 = 4 ∧ actN N w 1 = 256) ↔
      evalL 257 w = rowRoot := by
  obtain ⟨c,j0,j1,_,_⟩ := generator_small (show 9 ≤ N by omega)
  let g := LTerm.dot w .gen
  have pair := critical_pair_residue_iff (w := g) (show 4 < 256 by decide) L
  have starter (A : actN N w 0 = 4) : actN N g 4 = actN N w 1 := by
    have Q := actN_app N w .gen 0
    rwa [A,j0] at Q
  have cc : sigN N g = actN N w 0 := by dsimp [g]; rw [sigN_app,c]
  have Root : rowRoot+1 = 2^256-16 := by
    unfold rowRoot
    have H : 17 ≤ (2:ℕ)^256 := (show 17≤2^5 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by decide))
    omega
  constructor
  · rintro ⟨Cs,A,B⟩
    have C257 : sigN 257 w = 0 := by rw [sigN_project L,Cs,min_eq_right (Nat.zero_le _)]
    have Q := pair.mp ⟨cc.trans A,(starter A).trans B⟩
    change evalL 257 (.dot w .gen) = _ at Q
    rw [succ_residue (by decide : 1 ≤ 257) C257] at Q
    change evalL 257 w+1 = 2^256-16 at Q
    exact Nat.add_right_cancel (Q.trans Root.symm)
  · intro R
    have C257 : sigN 257 w = 0 := by
      by_contra C
      have P : 1 ≤ sigN 257 w := Nat.pos_of_ne_zero C
      have D := (sigN_at_table w (by decide : 1≤257)).mp P
      rw [R] at D
      have E : 2 ∣ (2:ℕ)^256 := pow_dvd_pow 2 (show 1≤256 by decide)
      have Bound : 17 ≤ (2:ℕ)^256 := (show 17≤2^5 by decide).trans
        (Nat.pow_le_pow_right (by decide) (by decide))
      change 2 ∣ (2:ℕ)^256-17 at D
      have K := Nat.dvd_sub E D
      have Z : (2:ℕ)^256 - (2^256-17) = 17 := by omega
      rw [Z] at K
      exact (by decide : ¬(2:ℕ)∣17) K
    have Cw : sigN N w = 0 := by
      rw [sigN_project L] at C257
      exact (min_eq_iff.mp C257).elim (fun c => by omega) (fun c => c.1)
    have y : evalL 257 g = 2^256-16 :=
      (succ_residue (by decide : 1≤257) C257).trans ((congrArg (· + 1) R).trans Root)
    obtain ⟨g0,g1⟩ := pair.mpr y
    have A := cc.symm.trans g0
    exact ⟨Cw,A,(starter A).symm.trans g1⟩

private theorem cap_column {M i : ℕ} {w : LTerm} (I : i ≤ M) :
    value (2^M) (evalL M w) (2^i) = 2^M ↔ actN M w i = M := by
  have Eq : evalL M (.dot w (dyadic i)) = value (2^M) (evalL M w) (2^i) := by
    change value (2^M) (evalL M w) (evalL M (dyadic i)) = _
    rw [dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _)
      (Nat.pow_le_pow_right (by decide) I)]
  constructor
  · intro A
    exact (sigN_le M _).antisymm ((sigN_zero _ le_rfl).mp (Eq.trans A))
  · intro A
    exact Eq.symm.trans ((sigN_zero _ le_rfl).mpr A.ge)

private theorem roof_column {U i : ℕ} {w : LTerm} (I : i ≤ U+1) :
    value (2^(U+1)) (evalL (U+1) w) (2^i) = 2^U ↔ actN (U+1) w i = U := by
  refine ⟨power_image I (Nat.lt_succ_self _),?_⟩
  intro A
  let t := LTerm.dot w (dyadic i)
  have E : sigN (U+1) t = U := A
  have D : 2^U ∣ evalL (U+1) t := (sigN_at_table t (Nat.le_succ U)).mp E.ge
  have Bad : evalL (U+1) t ≠ 2^(U+1) := by
    intro B
    have Z := (sigN_zero t (show U+1 ≤ U+1 from le_rfl)).mp B
    rw [E] at Z; omega
  have Upper := lt_of_le_of_ne (evalL_range _ _).2 Bad
  rw [pow_succ,Nat.mul_two] at Upper
  have Lo := Nat.le_of_dvd (evalL_range _ _).1 D
  have S : evalL (U+1) t-2^U < 2^U := by omega
  have M : evalL (U+1) t % 2^U = (evalL (U+1) t-2^U) % 2^U := Nat.mod_eq_sub_mod Lo
  rw [Nat.mod_eq_of_lt S,Nat.mod_eq_zero_of_dvd D] at M
  have Eq : evalL (U+1) t = 2^U := by omega
  change value (2^(U+1)) (evalL (U+1) w) (evalL (U+1) (dyadic i)) = _ at Eq
  rwa [dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _)
    (Nat.pow_le_pow_right (by decide) I)] at Eq

/-- One actual roof U excludes replies at or below R exactly when
every eligible roof lift projects to a top at the lower column.
No enumeration of intermediate charts is part of this equivalence. -/
def Excludes (R U : ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → a ≤ 2^(U+1) →
    PositiveResidue (2^257) a = rowRoot →
    value (2^(U+1)) a 16 = 2^U →
    value (2^(R+1)) (PositiveResidue (2^(R+1)) a) 4 = 2^(R+1)

theorem roof_exclusion_iff {R U : ℕ} (Gate : 256 ≤ R) (L : R < U) :
    Excludes R U ↔ ∀ r ≤ R, ¬ Orbit r U := by
  let N := U+1
  have V : 256 < N := by dsimp [N]; omega
  have V' : 257 ≤ N := V
  have L' : R+1 ≤ N := by dsimp [N]; omega
  obtain ⟨_,j0,j1,j2,_⟩ := generator_small (show 9 ≤ N by omega)
  constructor
  · intro Test r Rr O
    have B : ∀ x ∈ [4,256,r,U], x < N := by
      intro x X
      simp at X
      rcases X with rfl|rfl|rfl|rfl <;> dsimp [N] <;> omega
    obtain ⟨g,C,F⟩ := (witness_at B 1).mp O
    obtain ⟨w,W,W2⟩ := (middle_replies (show 1≤N by omega) j0 j1 j2).mpr
      ⟨g,C.2,F 0 (by change 0+1<4; decide),F 1 (by change 1+1<4; decide),
        F 2 (by change 2+1<4; decide)⟩
    obtain ⟨Cs,W0,W1,W4⟩ := row_five.mp W
    have Root := (row_start_iff V).mp ⟨Cs,W0,W1⟩
    have Ucol := (roof_column (w := w) (show 4≤U+1 by omega)).mpr W4
    have M := Test _ (evalL_range N w).1 (evalL_range N w).2
      ((evalL_residue V' w).trans Root) Ucol
    rw [evalL_residue L'] at M
    have X := (cap_column (w := w) (show 2≤R+1 by omega)).mp M
    change actN N w 2 = r at W2
    rw [actN_project L',W2,min_eq_right (by omega)] at X
    omega
  · intro None a Ap An Root Roof
    let w := shiftWord (a-1)
    have W : evalL N w = a := numeral_at Ap An
    by_contra Bad
    have C := (row_start_iff V).mpr (((evalL_residue V' w).symm.trans
      (congrArg (PositiveResidue (2^257)) W)).trans Root)
    have W4 : actN N w 4 = U := (roof_column (show 4≤U+1 by omega)).mp (W.symm ▸ Roof)
    let r := actN N w 2
    have Small : r ≤ R := by
      have B : actN (R+1) w 2 ≠ R+1 := by
        intro Q
        apply Bad
        rw [←W,evalL_residue L']
        exact (cap_column (w := w) (show 2≤R+1 by omega)).mpr Q
      rw [actN_project L'] at B
      by_contra! RL
      exact B (min_eq_left RL)
    have Orb := (middle_replies (show 1≤N by omega) j0 j1 j2).mp
      ⟨w,row_five.mpr ⟨C.1,C.2.1,C.2.2,W4⟩,rfl⟩
    have B : ∀ x ∈ [4,256,r,U], x < N := by
      intro x X
      simp at X
      rcases X with rfl|rfl|rfl|rfl <;> dsimp [N] <;> omega
    refine None r Small ((witness_at B 1).mpr ?_)
    obtain ⟨g,D,Ga,Gb,Gc⟩ := Orb
    refine ⟨g,⟨by simp,D⟩,?_⟩
    intro j J
    change j+1<4 at J
    rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl
    · exact Ga
    · exact Gb
    · exact Gc

#print axioms row_start_iff
#print axioms roof_exclusion_iff

end LogicUnity.CrossRepo.DotWitnessReverseRoofCaps
