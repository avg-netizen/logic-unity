import LogicUnity.CrossRepo.DotWalls3TransfiniteFirstIndex

/-! The hard-wall enumeration itself advances by an omega factor
at a successor stage and by the supremum at a limit stage, whenever
a certified stage top exists. This is independent of whether the
row-one reach remainder fits a fixed power formula. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open RnCarlsonRecurrence (AddIndecomp addIndecomp_add_lt)
open scoped Ordinal

variable {rows:Rows} {n:ℕ}

theorem lhB_index_le {B i j:O} (hi:i < thetaB rows B) (hj:j < thetaB rows B)
    (h:lhB rows B i≤lhB rows B j):i≤j:=by
  by_contra! no
  exact (lhB_strictMono no hi).not_ge h

theorem lhB_index_lt {B i j:O} (hi:i < thetaB rows B) (hj:j < thetaB rows B)
    (h:lhB rows B i < lhB rows B j):i < j:=by
  have le:=lhB_index_le hi hj h.le
  exact lt_of_le_of_ne le (fun eq=>h.ne (by rw [eq]))

theorem lhB_mul_nat_stage (hR:presents (· ≤ n) false rows) (hn:2≤n)
    {B i:O} (hB:AddIndecomp B) (hi:i < thetaB rows B):
    ∀ k:ℕ,i*(k:O) < thetaB rows B ∧ lhB rows B (i*(k:O))=lhB rows B i*(k:O) := by
  have hth: AddIndecomp (thetaB rows B):=(thetaB_add_indecomp_and_lhB_add hR hn hB).1
  intro k
  induction k with
  | zero=>simpa [lhB_zero hR (by omega) hB.1] using hth.1
  | succ k ih=>
    rw [Nat.cast_succ,mul_add,mul_one,mul_add,mul_one]
    exact ⟨addIndecomp_add_lt hth ih.1 hi,by rw [lhB_add hR hn hB ih.1 hi,ih.2]⟩

theorem stage_index_cofinal {ι:Type*} [Small.{0} ι]
    (hR:presents (· ≤ n) false rows) (hn:1≤n)
    {B M r J:O} (S:WallStage rows n M r) (WB:M+r < B)
    (F:ι→O) (hJ:(⨆ i,F i)=J) (lim:Order.IsSuccLimit J)
    (idx:∀ i,F i < thetaB rows B) (strict:∀ i,F i < J)
    (cof:(⨆ i,lhB rows B (F i))=M) :
    J < thetaB rows B ∧ lhB rows B J=M+r := by
  obtain ⟨j,jB,ej⟩:=exists_index_of_mem_wallsBelow (rows:=rows) (B:=B) ⟨WB,S.wall⟩
  have jle:J≤j:=by
    rw [←hJ]
    apply Ordinal.iSup_le
    intro i
    apply lhB_index_le (idx i) jB
    rw [ej,←cof]
    exact (Ordinal.le_iSup (fun i=>lhB rows B (F i)) i).trans le_self_add
  have JB:J < thetaB rows B:=jle.trans_lt jB
  have κeq:kappaB rows B J=M:=by
    rw [←iSup_lhB_eq_kappaB_limit hR hn lim JB,←cof]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro ⟨a,aj⟩
      rw [←hJ] at aj
      obtain ⟨i,ai⟩:=Ordinal.lt_iSup_iff.1 aj
      exact (lhB_strictMono ai (idx i)).le.trans (Ordinal.le_iSup _ i)
    · apply Ordinal.iSup_le
      intro i
      exact Ordinal.le_iSup (fun x:Set.Iio J=>lhB rows B x.1) ⟨F i,strict i⟩
  have E: IsLh (rows 1) M (lhB rows B J):=κeq ▸ (kappaB_spec hR hn JB).2
  exact ⟨JB,le_antisymm (S.endpoint.2 E.1) (E.2 S.endpoint.1)⟩

private theorem mul_omega_eq_sup {A:O} (hp:0 < A):
    A*ω=⨆ k:ℕ,A*(k:O) := by
  rw [←Ordinal.iSup_natCast]
  exact (Ordinal.isNormal_mul_right hp).map_iSup ⟨ω,by rintro _ ⟨k,rfl⟩;exact (Ordinal.natCast_lt_omega0 k).le⟩

theorem stage_index_succ (hR:presents (· ≤ n) false rows) (hn:2≤n)
    {B i W r:O} (hB:AddIndecomp B)
    (hi:i < thetaB rows B) (eq:lhB rows B i=W) (wp:0 < W)
    (S:WallStage rows n (W*ω) r) (WB:W*ω+r < B) :
    i*ω<thetaB rows B ∧ lhB rows B (i*ω)=W*ω+r := by
  have ip:0 < i:=by
    apply pos_iff_ne_zero.2
    intro z
    rw [z,lhB_zero hR (by omega) hB.1] at eq
    exact wp.ne' eq.symm
  have lim:Order.IsSuccLimit (i*ω):=
    Ordinal.isSuccLimit_mul_right ip Ordinal.isSuccLimit_omega0
  have every:=lhB_mul_nat_stage hR hn hB hi
  apply stage_index_cofinal hR (by omega) S WB (fun k:ℕ=>i*(k:O)) (mul_omega_eq_sup ip).symm lim
  · exact fun k=>(every k).1
  · exact fun k=>(Ordinal.isNormal_mul_right ip).strictMono (Ordinal.natCast_lt_omega0 k)
  · calc (⨆ k:ℕ,lhB rows B (i*(k:O)))=(⨆ k:ℕ,W*(k:O)) := by
          congr 1
          funext k
          rw [(every k).2,eq]
      _=W*ω:=(mul_omega_eq_sup wp).symm

#print axioms stage_index_cofinal
#print axioms stage_index_succ
end LogicUnity.CrossRepo.DotWalls3Transfinite
