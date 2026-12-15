import LogicUnity.CrossRepo.AppMovingObserver
import Proofs.III25.PrefixChecker

/-! A certified negative control for a tempting full observer key:
do not just substitute the moving dyadic block size and keep the
quotient and remainder of every depth. The first nontrivial moving
transition already falsifies that. -/
namespace LogicUnity.CrossRepo.AppMovingSaturationTest

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical AppMovingObserver

theorem row_depth_mono (t : LTerm) {n m : ℕ} (le : n≤m) :
    2^n-evalL n t ≤ 2^m-evalL m t := by
  induction le with
  | refl => exact le_rfl
  | @step m nm ih =>
    refine ih.trans ?_
    let b := (2:ℕ)^m
    let x := evalL (m+1) t
    have ep : PositiveResidue b x=evalL m t := evalL_proj m t
    have rng := evalL_range (m+1) t
    have bpos : 0<b := Nat.two_pow_pos _
    have xl : 0<x := rng.1
    have xb : x≤2*b := by
      change evalL (m+1) t≤2*2^m
      simpa only [pow_succ,Nat.mul_comm (2^m) 2] using rng.2
    have diff : x≤evalL m t+b := by
      by_cases small : x≤b
      · rw [←ep,positiveResidue_identity xl small]
        exact Nat.le_add_right ..
      · have rr : PositiveResidue b x=x-b := by
          unfold PositiveResidue
          rw [show x-1=(x-b-1)+b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
          omega
        rw [←ep,rr]
        omega
    change b-evalL m t≤2^(m+1)-x
    rw [pow_succ,Nat.mul_comm _ 2]
    change b-evalL m t≤2*b-x
    omega

private theorem candidate_value {N a b out : ℕ} {T : Rows}
    (check : prefixesCheck N T=true)
    (ap : 0<a) (aN : a<N) (bp : 0<b) (bN : b≤N)
    (run : readTable N T a b=some out) :
    value N a b=out := by
  apply readTable_sound_given_rows (value_source N) ap aN.le bp bN _ run
  intro xs row
  exact prefix_sound (value_source N) check ap aN row

private def rows128 : Rows := #[
#[],
#[2,12,14,112,114,124,126,128],
#[3,12,15,48,51,60,63,64,67,76,79,112,115,124,127,128],
#[4,8,12,80,84,88,92,96,100,104,108,112,116,120,124,128],
#[5,6,7,8,109,110,111,112,117,118,119,120,125,126,127,128],
#[6,120,126,128],
#[7,120,127,128],
#[8,112,120,128],
#[9,10,11,12,109,110,111,112,121,122,123,124,125,126,127,128],
#[10,124,126,128],
#[11,124,127,128],
#[12,112,124,128],
#[13,14,15,80,93,94,95,96,109,110,111,112,125,126,127,128],
#[14,112,126,128],
#[15,112,127,128],
#[16,32,48,64,80,96,112,128],
#[17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128],
#[18,28,30,96,114,124,126,128],
#[19,28,31,96,115,124,127,128],
#[20,24,28,32,52,56,60,64,84,88,92,96,116,120,124,128],
#[21,22,23,24,93,94,95,96,117,118,119,120,125,126,127,128],
#[22,120,126,128],
#[23,120,127,128],
#[24,96,120,128],
#[25,26,27,28,93,94,95,96,121,122,123,124,125,126,127,128],
#[26,124,126,128],
#[27,124,127,128],
#[28,96,124,128],
#[29,30,31,32,61,62,63,64,93,94,95,96,125,126,127,128],
#[30,96,126,128],
#[31,96,127,128],
#[32,64,96,128],
#[33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128],
#[34,44,46,112,114,124,126,128],
#[35,44,47,112,115,124,127,128],
#[36,40,44,48,52,56,60,64,100,104,108,112,116,120,124,128],
#[37,38,39,40,109,110,111,112,117,118,119,120,125,126,127,128],
#[38,120,126,128],
#[39,120,127,128],
#[40,112,120,128],
#[41,42,43,44,109,110,111,112,121,122,123,124,125,126,127,128],
#[42,124,126,128],
#[43,124,127,128],
#[44,112,124,128],
#[45,46,47,48,61,62,63,64,109,110,111,112,125,126,127,128],
#[46,112,126,128],
#[47,112,127,128],
#[48,64,112,128],
#[49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128],
#[50,60,62,64,114,124,126,128],
#[51,60,63,64,115,124,127,128],
#[52,56,60,64,116,120,124,128],
#[53,54,55,56,61,62,63,64,117,118,119,120,125,126,127,128],
#[54,120,126,128],
#[55,120,127,128],
#[56,64,120,128],
#[57,58,59,60,61,62,63,64,121,122,123,124,125,126,127,128],
#[58,124,126,128],
#[59,124,127,128],
#[60,64,124,128],
#[61,62,63,64,125,126,127,128],
#[62,64,126,128],
#[63,64,127,128],
#[64,128],
#[65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128],
#[66,76,78,112,114,124,126,128],
#[67,76,79,112,115,124,127,128],
#[68,72,76,80,84,88,92,96,100,104,108,112,116,120,124,128],
#[69,70,71,72,109,110,111,112,117,118,119,120,125,126,127,128],
#[70,120,126,128],
#[71,120,127,128],
#[72,112,120,128],
#[73,74,75,76,109,110,111,112,121,122,123,124,125,126,127,128],
#[74,124,126,128],
#[75,124,127,128],
#[76,112,124,128],
#[77,78,79,80,93,94,95,96,109,110,111,112,125,126,127,128],
#[78,112,126,128],
#[79,112,127,128],
#[80,96,112,128],
#[81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128],
#[82,92,94,96,114,124,126,128],
#[83,92,95,96,115,124,127,128],
#[84,88,92,96,116,120,124,128],
#[85,86,87,88,93,94,95,96,117,118,119,120,125,126,127,128],
#[86,120,126,128],
#[87,120,127,128],
#[88,96,120,128],
#[89,90,91,92,93,94,95,96,121,122,123,124,125,126,127,128],
#[90,124,126,128],
#[91,124,127,128],
#[92,96,124,128],
#[93,94,95,96,125,126,127,128],
#[94,96,126,128],
#[95,96,127,128],
#[96,128],
#[97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128],
#[98,108,110,112,114,124,126,128],
#[99,108,111,112,115,124,127,128],
#[100,104,108,112,116,120,124,128],
#[101,102,103,104,109,110,111,112,117,118,119,120,125,126,127,128],
#[102,120,126,128],
#[103,120,127,128],
#[104,112,120,128],
#[105,106,107,108,109,110,111,112,121,122,123,124,125,126,127,128],
#[106,124,126,128],
#[107,124,127,128],
#[108,112,124,128],
#[109,110,111,112,125,126,127,128],
#[110,112,126,128],
#[111,112,127,128],
#[112,128],
#[113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128],
#[114,124,126,128],
#[115,124,127,128],
#[116,120,124,128],
#[117,118,119,120,125,126,127,128],
#[118,120,126,128],
#[119,120,127,128],
#[120,128],
#[121,122,123,124,125,126,127,128],
#[122,124,126,128],
#[123,124,127,128],
#[124,128],
#[125,126,127,128],
#[126,128],
#[127,128],
#[128],
#[]
]

private def rows32 : Rows := #[
#[],
#[2,12,14,16,18,28,30,32],
#[3,12,15,16,19,28,31,32],
#[4,8,12,16,20,24,28,32],
#[5,6,7,8,13,14,15,16,21,22,23,24,29,30,31,32],
#[6,24,30,32],
#[7,24,31,32],
#[8,16,24,32],
#[9,10,11,12,13,14,15,16,25,26,27,28,29,30,31,32],
#[10,28,30,32],
#[11,28,31,32],
#[12,16,28,32],
#[13,14,15,16,29,30,31,32],
#[14,16,30,32],
#[15,16,31,32],
#[16,32],
#[17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32],
#[18,28,30,32],
#[19,28,31,32],
#[20,24,28,32],
#[21,22,23,24,29,30,31,32],
#[22,24,30,32],
#[23,24,31,32],
#[24,32],
#[25,26,27,28,29,30,31,32],
#[26,28,30,32],
#[27,28,31,32],
#[28,32],
#[29,30,31,32],
#[30,32],
#[31,32],
#[32],
#[]
]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem table128 : prefixesCheck 128 rows128=true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem table32 : prefixesCheck 32 rows32=true := by decide +kernel

private theorem row128_one_two : value 128 1 2=12 :=
  candidate_value table128 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem row128_twelve_sixteen : value 128 12 16=128 :=
  candidate_value table128 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem row32_one_two : value 32 1 2=12 :=
  candidate_value table32 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem row32_twelve_four : value 32 12 4=16 :=
  candidate_value table32 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem word7 : evalL 7 (uL 2)=12 := by
  change value 128 1 (value 128 1 1)=12
  rw [(value_source 128).first (by decide) (by decide)]
  exact row128_one_two

private theorem word5 : evalL 5 (uL 2)=12 := by
  change value 32 1 (value 32 1 1)=12
  rw [(value_source 32).first (by decide) (by decide)]
  exact row32_one_two

private theorem holds7 (H : Leveled) : 7≤action H (uL 2) 4 := by
  apply (sig_zero H _ 7).mp
  change value 128 (evalL 7 (uL 2)) (evalL 7 (dyadic 4))=128
  rw [word7,dyadic_eval,positiveResidue_identity (by decide) (by decide)]
  exact row128_twelve_sixteen

private theorem less5 (H : Leveled) : action H (uL 2) 2<5 := by
  apply lt_of_not_ge
  intro h
  have hit := (sig_zero H _ 5).mpr h
  change value 32 (evalL 5 (uL 2)) (evalL 5 (dyadic 2))=32 at hit
  rw [word5,dyadic_eval,positiveResidue_identity (by decide) (by decide)] at hit
  change value 32 12 4=32 at hit
  rw [row32_twelve_four] at hit
  omega

/-- At the actual action level of u₂ on input 4, depth 15
does not keep its quotient/remainder when replacing block size 4
by the image of that dyadic boundary. -/
theorem no_affine_observer_at_next_rail (H : Leveled) :
    let n := action H (uL 2) 4
    3*2^(action H (uL 2) 2)+3 < 2^n-observer H (uL 2) 4 1 := by
  intro n
  have lo := row_depth_mono (uL 2) (holds7 H)
  have key : 116≤2^n-evalL n (uL 2) := by simpa [word7] using lo
  have top : evalL n (uL 2)<2^n :=
    lt_of_le_of_ne (evalL_range n (uL 2)).2 (fun e => by rw [e,Nat.sub_self] at key;omega)
  have first : observer H (uL 2) 4 1=evalL n (uL 2)+1 :=
    (value_source _).first (evalL_range n (uL 2)).1 top
  have big := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_of_lt_succ (less5 H))
  rw [first]
  norm_num at big ⊢
  omega

#print axioms table128
#print axioms no_affine_observer_at_next_rail
end LogicUnity.CrossRepo.AppMovingSaturationTest
