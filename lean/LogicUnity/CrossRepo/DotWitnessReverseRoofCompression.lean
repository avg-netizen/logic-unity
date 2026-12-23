import LogicUnity.CrossRepo.DotWitnessReverseRoofCaps
import LogicUnity.CrossRepo.DotWitnessReverseZeroCompression

namespace LogicUnity.CrossRepo.DotWitnessReverseRoofCompression

open Proofs.III25
open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical AppFiniteCriticalAction AppFiniteSourceSupply AppMovingObserver
open RealizeTapeRecognition RealizeTapePointwise RealizeFiniteOrbits
open RealizeRowSolver (witness)
open RoadWitnessRigid (same_residue middle_replies row_five)
open DotWitnessReverseMiddleDuel DotWitnessReverseRoofCaps DotWitnessReverseZeroCompression

/-- A row which is too near the top at its last observed zero can
move that zero down while preserving its low root and never
increasing its reply. This is a strict roof compression in the
fixed-owner duel, not a claim that every lift is a high factor. -/
theorem compress_middle_roof (H : Leveled) {p q d r : ℕ}
    (Q : 257 ≤ q) (L : q < p) (Room : 2*d < 2^q)
    {w : LTerm} (Root : evalL 257 w = rowRoot)
    (Shape : evalL (p+1) w = 2^p-d)
    (End : actN (p+1) w 4 = p) (Reply : actN (p+1) w 2 = r) (R : r ≤ p) :
    ∃ r' ≤ r, Orbit r' q := by
  let t := shoulder q d
  let u := shoulder p d
  have D : d < 2^q := by omega
  have P : d < 2^p := D.trans_le (Nat.pow_le_pow_right (by decide) L.le)
  have E : evalL (p+1) w = evalL (p+1) u := Shape.trans
    (numeral_at (Nat.sub_pos_of_lt P) ((Nat.sub_le ..).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))).symm
  have Eu := (same_residue E).2
  have EndU : actN (p+1) u 4 = p := (Eu 4).symm.trans End
  have ReplyU : actN (p+1) u 2 = r := (Eu 2).symm.trans Reply
  have EndT := (shoulder_terminal_shrinks H Room L (show 4<q by omega) EndU.le).2 EndU
  let r' := actN (q+1) t 2
  have RR : r' ≤ r := (shoulder_terminal_shrinks H Room L (show 2<q by omega)
    (ReplyU.symm ▸ R)).1.trans_eq ReplyU
  have Pow : (2:ℕ)^q ≤ 2^p := Nat.pow_le_pow_right (by decide) L.le
  have Diff : 2^257 ∣ (2:ℕ)^p-2^q := Nat.dvd_sub
    (pow_dvd_pow 2 (Q.trans L.le)) (pow_dvd_pow 2 Q)
  have Pos : 0 < (2:ℕ)^q-d := Nat.sub_pos_of_lt D
  have Split : (2:ℕ)^p-d = (2^p-2^q)+(2^q-d) := by omega
  have PRes : PositiveResidue (2^257) (2^p-d) = PositiveResidue (2^257) (2^q-d) := by
    rw [Split]
    unfold PositiveResidue
    rw [show (2^p-2^q)+(2^q-d)-1=(2^p-2^q)+(2^q-d-1) by omega,Nat.add_mod,
      Nat.mod_eq_zero_of_dvd Diff,Nat.zero_add,Nat.mod_mod]
  have A : evalL (q+1) t = 2^q-d :=
    numeral_at Pos ((Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  have T : evalL 257 t = rowRoot := by
    rw [←evalL_residue (show 257≤q+1 by omega) t,A,←PRes,←Shape,
      evalL_residue (show 257≤p+1 by omega),Root]
  obtain ⟨C,T0,T1⟩ := (row_start_iff (by omega : 256<q+1)).mpr T
  have LT : r' < q+1 := by
    have X : actN (q+1) t 2 ≤ actN (q+1) t 4 := actN_mono _ _ (by decide)
    rw [EndT] at X
    exact X.trans_lt (Nat.lt_succ_self _)
  have bounds : ∀ a ∈ [4,256,r',q], a < q+1 := by
    intro a A
    simp at A
    rcases A with rfl|rfl|rfl|rfl <;> omega
  obtain ⟨_,J0,J1,J2,_⟩ := generator_small (show 9≤q+1 by omega)
  obtain ⟨g,Cg,G0,G1,G2⟩ := (middle_replies (show 1≤q+1 by omega) J0 J1 J2).mp
    ⟨t,row_five.mpr ⟨C,T0,T1,EndT⟩,rfl⟩
  refine ⟨r',RR,(witness_at bounds 1).mpr ⟨g,⟨by simp,Cg⟩,?_⟩⟩
  intro j J
  change j+1<4 at J
  rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl
  · exact G0
  · exact G1
  · exact G2

/-- In the residue of any Pareto roof on the fixed-owner face, the
last zero is at most two levels after the previous zero (expressed
as a lower bound on the binary deficit). -/
theorem minimal_roof_deficit (H : Leveled) {p d r : ℕ} (P : 258 ≤ p)
    {w : LTerm} (Root : evalL 257 w = rowRoot)
    (Shape : evalL (p+1) w = 2^p-d)
    (End : actN (p+1) w 4 = p) (Reply : actN (p+1) w 2 = r) (R : r ≤ p)
    (Minimal : ∀ q < p, ∀ r' ≤ r, ¬ Orbit r' q) :
    2^(p-2) ≤ d := by
  by_contra! Small
  have Room : 2*d < 2^(p-1) := by
    rw [show p-1 = (p-2)+1 by omega,pow_succ,Nat.mul_two]
    omega
  obtain ⟨r',R',W⟩ := compress_middle_roof H (q := p-1) (by omega) (by omega)
    Room Root Shape End Reply R
  exact Minimal (p-1) (by omega) r' R' W

#print axioms compress_middle_roof
#print axioms minimal_roof_deficit

end LogicUnity.CrossRepo.DotWitnessReverseRoofCompression
