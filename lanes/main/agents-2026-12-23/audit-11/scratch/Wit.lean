import LogicUnity.CrossRepo.RoadCrossRootOpsCoefFun
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open CNam
/-- The hypotheses of `run_log_all`, `run_log_inf`, `coef_rows` hold together: a tape of rank ω^ω in every chain cone. -/
theorem wit_run (i : ℕ) : ∃ (P : Pat) (u v : CNam), Reaches (family epsStep i) P ∧ HasRankRaw P u.ord ∧ u.ord < ε₀ ∧ u ≠ 0 ∧
    v.ord = Ordinal.log ω u.ord ∧ ω ≤ v.ord ∧ u.ord = ω^(ω:O) := by
  have n1 : (ONote.oadd 1 1 0).NF := ONote.NF.oadd_zero _ _
  haveI := n1
  have n2 : (ONote.oadd (ONote.oadd 1 1 0) 1 0).NF := ONote.NF.oadd_zero _ _
  have r1 : (ONote.oadd 1 1 0).repr = (ω:O) := by simp [ONote.repr]
  have r2 : (ONote.oadd (ONote.oadd 1 1 0) 1 0).repr = (ω:O)^(ω:O) := by rw [ONote.repr,r1]; simp [ONote.repr]
  obtain ⟨P,w,r,_⟩ := leastN_met epsilon_jump i n2
  obtain ⟨Q,w',r',_⟩ := leastN_met epsilon_jump i n1
  rw [r2] at r; rw [r1] at r'
  have eu := ord_ofTape (.path w) r
  have ev := ord_ofTape (.path w') r'
  refine ⟨P,ofTape P (.path w),ofTape Q (.path w'),w,by rw [eu]; exact r,?_,?_,?_,ev.ge,eu⟩
  · rw [eu]; exact eps0_pow (Ordinal.omega0_lt_epsilon 0)
  · intro z; rw [z,ord_zero] at eu; exact absurd eu (Ordinal.opow_pos _ omega0_pos).ne
  · rw [eu,ev,Ordinal.log_opow one_lt_omega0]
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.wit_run
