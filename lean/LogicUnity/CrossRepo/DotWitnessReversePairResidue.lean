import LogicUnity.CrossRepo.RoadWitnessRigid
import LogicUnity.CrossRepo.RealizeTapePointwiseDescent
import LogicUnity.CrossRepo.AppMovingObserver

namespace LogicUnity.CrossRepo.DotWitnessReversePairResidue

open Proofs.III25
open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction
open AppMovingObserver RealizeTapePointwise
open RoadWitnessRigid (bit_clear same_residue)

private theorem lift_split (w : LTerm) {j : ℕ} (Low : evalL j w < 2^j) :
    evalL (j+1) w = evalL j w ∨ evalL (j+1) w = evalL j w + 2^j := by
  let m := (2:ℕ)^j
  let a := evalL (j+1) w
  have M : 0 < m := Nat.two_pow_pos _
  have AP : 0 < a := (evalL_range _ _).1
  have AH : a ≤ 2*m := by
    have t := (evalL_range (j+1) w).2
    rwa [pow_succ,Nat.mul_comm] at t
  have pr := evalL_residue (Nat.le_succ j) w
  change (a-1)%m+1 = evalL j w at pr
  have D' : a-1 < 2*m := by omega
  have D : (a-1)/m < 2 := (Nat.div_lt_iff_lt_mul M).mpr D'
  have E := Nat.mod_add_div (a-1) m
  have Both : (a-1)/m = 0 ∨ (a-1)/m = 1 := by
    rcases lt_or_ge ((a-1)/m) 1 with B|B
    · exact .inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ B))
    · exact .inr (le_antisymm (Nat.le_of_lt_succ D) B)
  rcases Both with r|r
  · rw [r,mul_zero,Nat.add_zero] at E
    change a = evalL j w ∨ a = evalL j w+m
    left
    omega
  · rw [r,mul_one] at E
    change a = evalL j w ∨ a = evalL j w+m
    right
    omega

private theorem minimal_crit_residue {N a : ℕ} {w : LTerm}
    (A : a < N) (C : sigN N w = a) : evalL (a+1) w = 2^a := by
  have E : sigN (a+1) w = a := by rw [sigN_project A,C,min_eq_right (Nat.le_succ _)]
  have D := (sigN_at_table w (Nat.le_succ a)).mp E.ge
  have Ne : evalL (a+1) w ≠ 2^(a+1) := by
    intro Bad
    have K := (sigN_zero w (show a+1 ≤ a+1 from le_rfl)).mp Bad
    rw [E] at K
    omega
  have U := lt_of_le_of_ne (evalL_range (a+1) w).2 Ne
  rw [pow_succ,Nat.mul_two] at U
  have V := Nat.le_of_dvd (evalL_range (a+1) w).1 D
  have S : evalL (a+1) w - 2^a < 2^a := by omega
  have M := Nat.mod_eq_sub_mod V
  rw [Nat.mod_eq_of_lt S,Nat.mod_eq_zero_of_dvd D] at M
  omega

private theorem pair_residue_at_cap {a j : ℕ} (A : a < j) :
    evalL (j+1) (pairWord a j) = 2^j-2^a :=
  numeral_at (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) A))
    ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))

/-- A critical jump a→b determines the entire observed residue
through b. Any lower bit-hole would realize the smaller canonical
jump by finite action uniqueness. -/
theorem critical_pair_residue {N a b : ℕ} {w : LTerm}
    (A : a < b) (B : b < N) (C : sigN N w = a) (E : actN N w a = b) :
    evalL (b+1) w = 2^b-2^a := by
  have pre : ∀ j, a ≤ j → j < b → evalL (j+1) w = 2^(j+1)-2^a := by
    intro j L
    induction j,L using Nat.le_induction with
    | base =>
      intro _
      rw [minimal_crit_residue (A.trans B) C,pow_succ,Nat.mul_two,Nat.add_sub_cancel]
    | succ j L ih =>
      intro jb
      have J : j < b := (Nat.lt_succ_self j).trans jb
      have Prev := ih J
      have D : evalL (j+1) w < 2^(j+1) := by
        rw [Prev]
        exact Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      obtain Low|High := lift_split w D
      · have Aj : a < j+1 := Nat.lt_succ_of_le L
        have Eq : evalL (j+2) w = evalL (j+2) (pairWord a (j+1)) :=
          Low.trans (Prev.trans (pair_residue_at_cap Aj).symm)
        have T := (same_residue Eq).2 a
        rw [(pair_actions Aj (Nat.lt_succ_self _)).2,
          actN_project (show j+2 ≤ N by omega) w a,E,min_eq_left (by omega)] at T
        omega
      · rw [High,Prev,pow_succ (2:ℕ) (j+1),Nat.mul_two]
        have Small : (2:ℕ)^a ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
  have J : a ≤ b-1 := by omega
  have E' : b-1+1 = b := by omega
  have Prev := pre (b-1) J (by omega)
  rw [E'] at Prev
  have L : evalL b w < 2^b := by
    rw [Prev]
    exact Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have Final := bit_clear B E A
  obtain Low|High := lift_split w L
  · exact Low.trans Prev
  · omega

/-- The base-point middle orbit words all share this residue; the
question about their third and fourth points is entirely one of
choosing extensions of the residue above height 257. -/
theorem middle_pair_residue {N : ℕ} {w : LTerm} (L : 256 < N)
    (C : sigN N w = 4) (E : actN N w 4 = 256) :
    evalL 257 w = 2^256-16 :=
  critical_pair_residue (by decide) L C E

/-- There are no further restrictions on the lift. Every word with
this low residue has precisely the same critical jump. -/
theorem critical_pair_residue_iff {N a b : ℕ} {w : LTerm} (A : a < b) (B : b < N) :
    sigN N w = a ∧ actN N w a = b ↔ evalL (b+1) w = 2^b-2^a := by
  refine ⟨fun Q => critical_pair_residue A B Q.1 Q.2,?_⟩
  intro R
  obtain ⟨C,F⟩ := same_residue (R.trans (pair_residue_at_cap A).symm)
  have FA := F a
  obtain ⟨Pc,Pa⟩ := pair_actions A (Nat.lt_succ_self b)
  rw [Pc,sigN_project B] at C
  rw [Pa,actN_project B] at FA
  exact ⟨(min_eq_iff.mp C).elim (fun h => by omega) (fun h => h.1),
    (min_eq_iff.mp FA).elim (fun h => by omega) (fun h => h.1)⟩

#print axioms critical_pair_residue_iff
#print axioms critical_pair_residue
#print axioms middle_pair_residue

end LogicUnity.CrossRepo.DotWitnessReversePairResidue
