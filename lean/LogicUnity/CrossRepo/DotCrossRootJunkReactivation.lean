import LogicUnity.CrossRepo.DotCrossRootJunkAttach
import Mathlib.SetTheory.Ordinal.Principal
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo LogicUnity.Lanes.AstraA2
open scoped Ordinal

/-- Repeating a block with pointer 3 outside the copy boundary 4.
The pointer is dormant in the first block, but in each later copy
it sees the preceding live root and performs genuine ordinal feedback. -/
def chain : ℕ→Word
  | 0 => [1]
  | n+1 => chain n++[3,0]

noncomputable def v : ℕ→O
  | 0 => 0
  | n+1 => v n*ω+1

theorem chain_pos (n : ℕ) : 0<(chain n).length := by cases n <;> simp [chain]

theorem chain_rank (n : ℕ) : RankW (chain n) (v n) := by
  induction n with
  | zero => exact .junk .empty
  | succ n IH =>
    rw [chain,v,show [3,0]=[3]++[0] by rfl,←List.append_assoc]
    exact .root (rank_times_omega IH (chain_pos n))

theorem chain_blocks (n : ℕ) : chain n=[1]++blocks 4 [3,0] n := by
  induction n with
  | zero => rfl
  | succ n IH =>
    rw [chain,IH,show blocks 4 [3,0] (n+1)=blocks 4 [3,0] n++([3,0]:Word).map (sh 4 (([3,0]:Word).length*n)) from rfl]
    simp [sh,List.append_assoc]

theorem pow_mul_omega_add (b : O) (B : 0<b) : ((ω:O)^b+1)*ω=ω^(b+1) := by
  have W : (1:O)≤ω^b := Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)
  have D : (ω:O)^b≤ω^b+1 := le_self_add
  have U : (ω:O)^b+1≤ω^b*2 := by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one];exact add_le_add_right W _
  have K : (2:O)*ω=ω := by exact Ordinal.mul_omega0 (by norm_num) (by exact Ordinal.natCast_lt_omega0 2)
  rw [←Order.succ_eq_add_one b,opow_succ]
  apply le_antisymm
  · calc
      _≤(ω:O)^b*2*ω := mul_le_mul_left U _
      _=(ω:O)^b*ω := by rw [mul_assoc,K]
  · exact mul_le_mul_left D _

theorem v_one : v 1=1 := by simp [v]
theorem v_two : v 2=ω+1 := by rw [v,v_one,one_mul]

theorem v_formula (n : ℕ) : v (n+2)=(ω:O)^((n+1:ℕ):O)+1 := by
  induction n with
  | zero => simpa using v_two
  | succ n IH =>
    rw [show n+1+2=n+2+1 by omega,v,IH,pow_mul_omega_add]
    · simp [Nat.cast_succ,add_assoc]
    · exact_mod_cast Nat.succ_pos n

theorem v_lower (n : ℕ) : (ω:O)^(n:O)≤v (n+1) := by
  cases n with
  | zero => simp [v_one]
  | succ n => rw [show n+1+1=n+2 by omega,v_formula];exact le_self_add

theorem v_upper (n : ℕ) : v n≤(ω:O)^ω := by
  cases n with
  | zero => simp [v]
  | succ n =>
    cases n with
    | zero => rw [v_one];exact Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)
    | succ n =>
      rw [show n+1+1=n+2 by omega,v_formula]
      have A : (ω:O)^((n+1:ℕ):O)+1≤ω^((n+1:ℕ):O)*2 := by
        rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
        exact add_le_add_right (Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)) _
      apply A.trans
      have B : (ω:O)^((n+1:ℕ):O)*2≤ω^((n+1:ℕ):O)*ω := mul_le_mul_right (natCast_lt_omega0 2).le _
      apply B.trans
      rw [←opow_succ,Order.succ_eq_add_one]
      apply (isNormal_opow one_lt_omega0).monotone
      rw [←Nat.cast_succ]
      exact (natCast_lt_omega0 _).le

theorem v_mono : Monotone v := by
  apply monotone_nat_of_le_succ
  intro n
  rw [v]
  have H : v n≤v n*ω := by simpa using (mul_le_mul_right (show (1:O)≤ω from one_lt_omega0.le) (v n))
  exact H.trans le_self_add

def outer : Word := [1,3,0,4]

theorem outer_child (m : ℕ) : openAt [1,3,0] 4 m=chain (2^(m+1)) := by rw [chain_blocks];rfl

theorem dyadic_sup : (⨆ m:ℕ,v (2^(m+1)))=(ω:O)^ω := by
  apply le_antisymm (Ordinal.iSup_le fun m=>v_upper _)
  have S : (⨆ n:ℕ,(ω:O)^(n:O))=(ω:O)^ω := by
    calc
      _ = (ω:O)^(⨆ n:ℕ,(n:O)) := ((isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small).symm
      _ = _ := by rw [Ordinal.iSup_natCast]
  rw [←S]
  apply Ordinal.iSup_le
  intro n
  have L : n+1≤2^(n+1) := by have H:=Nat.lt_two_pow_self (n:=n+1);omega
  exact (v_lower n).trans ((v_mono L).trans (Ordinal.le_iSup (fun m=>v (2^(m+1))) n))

/-- A real rank jump caused by resurrection of a dormant pointer,
not by a finite search or a choice of one E child. -/
theorem outer_rank : RankW outer ((ω:O)^ω) := by
  rw [←dyadic_sup]
  exact .lim (w:=[1,3,0]) (p:=4) (by decide) (by decide) _ fun m=>outer_child m ▸ chain_rank (2^(m+1))

theorem outer_valid : Allowed outer := valid_iff.mp (RawBLPWellFormed.valid_iff_syntax.mpr (by decide))

theorem outer_rank_raw : HasRankRaw (tape outer) ((ω:O)^ω) := rank_sound outer_rank outer_valid

/-- If one drops the original junk and also drops its originally dormant
pointer, retargeting the last pointer to the first surviving root, the
result is [0,3], of rank ω. It misses the real feedback ω^ω. -/
theorem naive_rank : HasRankRaw (tape [0,3]) ω := by
  have A : RankW [0] 1 := by simpa using RankW.root (w:=[]) RankW.empty
  have B := rank_times_omega A (by decide : 0<([0]:Word).length)
  exact rank_sound (by simpa using B) (valid_iff.mp (RawBLPWellFormed.valid_iff_syntax.mpr (by decide)))

theorem strict_resurrection : (ω:O)<ω^ω := by
  calc (ω:O)=ω^(1:O) := (opow_one _).symm
       _<ω^ω := (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0

#print axioms chain_rank
#print axioms outer_rank_raw
#print axioms naive_rank
#print axioms strict_resurrection
end LogicUnity.CrossRepo.DotCrossRootJunkWord
