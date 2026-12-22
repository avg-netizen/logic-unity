import LogicUnity.CrossRepo.RoadCrossRootLimitMember

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {U V W B : Pat} {a b z : O}

/-! ## The letters `omegaLetter h` are in place in every chain base -/

theorem omegaLetter_len (h : ℕ) : (omegaLetter h).length = h + 1 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [omegaLetter,List.length_append,ih]; rfl

theorem omegaLetter_copies (h : ℕ) : omegaLetter h = finitePowerBlocks (h+1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [omegaLetter,finitePowerBlocks,RawTransientClosure.copies,← finitePowerBlocks,← ih,slot_eq,
      omegaLetter_len]
    simp [atomRows,mapRow,sh,nodeRow]
    omega

theorem omega_factor (h : ℕ) : InPlace factorRows (omegaLetter h) := by
  rw [omegaLetter_copies]
  exact finitePowerBlocks_place _

theorem factor_seqB (T : ℕ → Pat) (V : Pat) (n k : ℕ) : factorRows <+: seqB T V n k :=
  (List.prefix_append _ _).trans (List.prefix_append _ _)

theorem omega_chain (T : ℕ → Pat) (V : Pat) (n k h : ℕ) :
    InPlace (seqB T V n k) (omegaLetter h) :=
  .pre (factor_seqB T V n k) (omega_factor h)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
