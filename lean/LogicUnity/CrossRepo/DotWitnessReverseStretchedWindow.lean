import LogicUnity.CrossRepo.DotWitnessReverseShiftWindow

namespace LogicUnity.CrossRepo.DotWitnessReverseStretchedWindow

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction
open Proofs.III25
open AppMovingObserver (evalL_residue)
open DotWitnessReversePairResidue (critical_pair_residue_iff)
open DotWitnessReverseMixedSquare (Pair)
open RealizeTapePointwise (numeral_at jump_pow Triple)
open RealizeFiniteOrbits

private theorem collapsed {u v M : ℕ} {g x y : LTerm} (UV : u<v) (VM : v+1<M)
    (Sat : actN M g (v+1)=M) (X : Pair M u v x) (Y : Pair M u v y) :
    evalL M (.dot g x) = evalL M (.dot g y) := by
  have E := ((critical_pair_residue_iff UV (show v<M by omega)).mp X).trans
    ((critical_pair_residue_iff UV (show v<M by omega)).mp Y).symm
  obtain ⟨gp,gM⟩ := evalL_range M g
  obtain ⟨xp,xM⟩ := evalL_range M x
  obtain ⟨yp,yM⟩ := evalL_range M y
  by_cases Top : evalL M g = 2^M
  · have F := (sigN_zero g (show M≤M from le_rfl)).mp Top
    have G := actN_fix (a := g) (show v+1 < sigN M g from by omega)
    omega
  obtain ⟨p,_,P⟩ := exists_first_hit gp (lt_of_le_of_ne gM Top)
  have Hit := (sigN_zero (.dot g (dyadic (v+1))) (show M≤M from le_rfl)).mpr Sat.ge
  have Div := (action_zero P (v+1)).mp Hit
  have Mod : (evalL M x - 1) % p = (evalL M y - 1) % p := by
    rw [←(evalL_residue (show v+1≤M from VM.le) x),←(evalL_residue (show v+1≤M from VM.le) y)] at E
    simp only [PositiveResidue,Nat.add_right_cancel_iff] at E
    calc
      _ = ((evalL M x - 1) % 2^(v+1)) % p := (Nat.mod_mod_of_dvd _ Div).symm
      _ = ((evalL M y - 1) % 2^(v+1)) % p := by rw [E]
      _ = _ := Nat.mod_mod_of_dvd _ Div
  change value (2^M) (evalL M g) (evalL M x) = value (2^M) (evalL M g) (evalL M y)
  rw [(value_source _).period_mod gp (lt_of_le_of_ne gM Top) P.1 P.2.2.1 xp xM,
    (value_source _).period_mod gp (lt_of_le_of_ne gM Top) P.1 P.2.2.1 yp yM,Mod]

/-- Just beyond the end of a genuine stretch the source pair has collapsed
to one transported residue, but the corresponding target fiber has two
genuine lifts. Thus transport is not onto for the pair. -/
theorem not_onto_of_stretch {u v a b : ℕ} {g : LTerm}
    (UV : u<v) (VB : v<b+1) (AB : a<b)
    (Sat : actN (b+2) g (v+1)=b+2) :
    ∃ z, Pair (b+2) a b z ∧
      ¬ ∃ w, Pair (b+2) u v w ∧
        evalL (b+2) (.dot g w) = evalL (b+2) z := by
  let t := 2^b-2^a
  let N := b+2
  have TP : 0 < t := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) AB)
  have TL : t ≤ 2^b := Nat.sub_le ..
  have BL : t ≤ 2^(b+1) := TL.trans (Nat.pow_le_pow_right (by decide) (by omega))
  let c := t + 2^(b+1)
  have CN : c ≤ 2^N := by change t+2^(b+1) ≤ 2^(b+2); rw [show (2:ℕ)^(b+2) = 2^(b+1)*2 from pow_succ 2 (b+1),Nat.mul_two]; omega
  let x := shiftWord (t-1)
  let y := shiftWord (c-1)
  have XN : evalL N x = t := numeral_at TP (BL.trans (Nat.pow_le_pow_right (by decide) (by dsimp [N]; omega)))
  have YN : evalL N y = c := numeral_at (by dsimp [c]; omega) CN
  have X : Pair N a b x := (critical_pair_residue_iff AB (by dsimp [N]; omega)).mpr
    (numeral_at TP BL)
  have Y : Pair N a b y := by
    apply (critical_pair_residue_iff AB (by dsimp [N]; omega)).mpr
    rw [←evalL_residue (show b+1≤N by dsimp [N]; omega),YN]
    have E : c-1 = (t-1)+2^(b+1) := by dsimp [c]; omega
    unfold PositiveResidue
    rw [E,Nat.add_mod_right]
    exact (positiveResidue_identity TP BL)
  by_cases Test : ∃ w, Pair N u v w ∧ evalL N (.dot g w) = evalL N x
  · obtain ⟨w,W,E⟩ := Test
    refine ⟨y,Y,?_⟩
    rintro ⟨w',W',E'⟩
    have I := collapsed UV (show v+1<N by dsimp [N]; omega) Sat W W'
    rw [E,E',XN,YN] at I
    have Pos := Nat.two_pow_pos (b+1)
    dsimp [c] at I
    omega
  · exact ⟨x,X,Test⟩

/-- In particular the shifted obstruction at 0 → 1 cannot simply be
reflected through a map sending that pair to 4 → 256. The missing lift
already exists at cap 258. -/
theorem middle_not_onto {g : LTerm} (A : actN 258 g 0 = 4) (B : actN 258 g 1 = 256) :
    ∃ z, Pair 258 4 256 z ∧
      ¬ ∃ w, Pair 258 0 1 w ∧ evalL 258 (.dot g w) = evalL 258 z := by
  have Sat : actN 258 g 2 = 258 := by
    apply (sigN_le _ _).antisymm
    by_contra! L
    change actN 258 g 2 < 258 at L
    have J : Triple 0 1 2 := jump_pow 0
    have T := J.transport (f:=g) (by decide : 0<1) (by decide : 1<2)
      (by decide : 2<258) L
    rw [A,B] at T
    have F := RealizeTapeGaps.triple (by decide : 4<256) T
    omega
  exact not_onto_of_stretch (by decide : 0<1) (by decide : 1<256+1)
    (by decide : 4<256) Sat

#print axioms not_onto_of_stretch
#print axioms middle_not_onto

end LogicUnity.CrossRepo.DotWitnessReverseStretchedWindow

