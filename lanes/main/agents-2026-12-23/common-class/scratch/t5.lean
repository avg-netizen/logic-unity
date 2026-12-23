import OpsMeet

/-!
# CROSS-ROOT: a tape of the common class outside `OrdK` and `OrdP`

* **`newT_spec`**: `newT` (16 rows, the product of the block of ω and a cone block) is in `OrdC`, not in `OrdK`, not in `OrdP`; it has a name.
-/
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
set_option maxHeartbeats 20000
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te Some' AtomsOk Cl opR opR_sound opR_settles opR_only named_iff cl_op cl_pos cl_gap opens_eps)
open Joint (JointInput)
variable {U V W P Q R : Pat} {x y z : O} {n k f : ℕ} {i j : CutAddr} {A : ℕ → Pat}



/-- The product of the block of ω and the block `pb epsStep 0` of the chain. -/
def newT : Pat := stem ++ product atomRows (pb epsStep 0)

theorem pb_cone (n : ℕ) : ConeB (pb epsStep n) := ⟨(pb_block epsilon_jump n).linked,0,self_reach n⟩

theorem newT_rank : HasRankRaw newT (Calc.zr εF 1) := by
  have h := (atom_asm.block.mul (pb_block epsilon_jump 0)).rank
  have e : (ω:O)*Calc.zr εF (0+1) = Calc.zr εF 1 := by
    have w : (ω:O)^(Calc.zr εF 1) = Calc.zr εF 1 := by
      have := omega0_opow_epsilon (Calc.zr εF 1)
      rwa [zr_eps] at this
    have o : (1:O)+Calc.zr εF 1 = Calc.zr εF 1 := one_add_of_omega0_le omega_zr.le
    calc (ω:O)*Calc.zr εF 1 = ω^(1:O)*ω^(Calc.zr εF 1) := by rw [opow_one,w]
      _ = Calc.zr εF 1 := by rw [← opow_add,o,w]
  rwa [e] at h

/-- The new tape has a name by the standard table. -/
theorem newT_named : NamedC tabS newT := by
  have a : Cl tabS (ω:O) := cl_seed.1 _ ((omega0_lt_epsilon 0).trans_le (base_step.normal.monotone zero_le))
  exact .extra (atom_asm.block.mul (pb_block epsilon_jump 0)).root.valid
    (.inr ⟨_,rfl,.mul (.leaf (.asm atom_asm)) (.leaf (.cone (pb_cone 0))) atom_asm.block (pb_block epsilon_jump 0) a
      (cl_pos epsilon_jump [] 1)⟩)

theorem newT_in : OrdC newT := newT_named.toC

theorem newT_outP : ¬ OrdP newT := by
  refine index_outP (s:=0) (omega0_pos.trans omega_zr) ?_
  rw [add_zero,zr_eps]; exact newT_rank


def chT : ℕ → LogicUnity.TrackA.Raw.Pat → List LogicUnity.TrackA.Raw.Pat | 0,_ => [] | k+1,P => P :: match Compose.childOf P with | none => [] | some Q => chT k Q
#eval (chT 30 newT).map List.length
#eval (chT 3 newT)
#eval (chT 30 newT).map fun P => (endpointQ (tapeFuel P.length) P).isSome
#eval (chT 30 newT).map fun P => decide (omegaB (askB leafK 0) P = some false)
#eval (chT 30 newT).map fun P => decide (anyT (sumB (askB leafK 0) P) P.length = some false)
