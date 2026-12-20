import LogicUnity.CrossRepo.BOPathLiteralUpper
import LogicUnity.CrossRepo.BOPathCalibrateWord

/-!
# Exact literal order types at BO and three larger explicit tapes

The last path is included in every type. The three extensions add
six, seven and eight rows to gainLimit.
-/

namespace LogicUnity.CrossRepo.BOPath.Literal
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RankLowerBounds (LitLT litLT_isWellOrder rank_lt_literal_type)
open Order (IsSuccLimit)
variable {c d : O} {f g : List ℕ → O}


open Above.Product
open Alexander313.Carlson (coreBound)
open Calibration (omega_value large_value)

noncomputable def size (r : HasRankRaw P a) : O :=
  letI := litLT_isWellOrder (raw_calls_accessible r)
  Ordinal.type (LitLT P)

theorem size_eq (p : Root P) (r : HasRankRaw P a) (l : Raw.case P=.limit) (e : (ω:O)^a=a) :
    size r=a+1 := by
  letI := litLT_isWellOrder (raw_calls_accessible r)
  exact branch_exact p r l e

theorem named_bo : size HeightWilkenTrace.rank_coreBound=coreBound+1 :=
  size_eq bo _ (by decide) core_power

theorem compact_bo : size factor_block.rank=coreBound+1 :=
  size_eq factor_block.root _ (by decide) core_power

theorem epsilon_of_jump {T : ℕ → Pat} {F : O → O} (s : Jumps T F) (a : O) :
    (ω:O)^nextOf F a=nextOf F a := by
  obtain ⟨x,t⟩ := (next_spec s.normal a).1.2
  rw [←t]
  exact s.eps _

theorem six : size gamma_block.rank=Γ_ (coreBound+1)+1 := by
  refine size_eq gamma_block.root _ (by decide) ?_
  rw [←gamma_tier]
  exact epsilon_of_jump (all_rungs 1 epsilon_jump) _

theorem seven : size omega_block.rank=level ω omegaPower 1 (coreBound+1)+1 :=
  (size_eq omega_block.root _ (by decide) (epsilon_of_jump omega_standard_jump _)).trans
    (congrArg (·+1) omega_value)

theorem eight : size large_block.rank=largeVeblen (coreBound+1)+1 :=
  (size_eq large_block.root _ (by decide) large_power).trans (congrArg (·+1) large_value)

end LogicUnity.CrossRepo.BOPath.Literal

#print axioms LogicUnity.CrossRepo.BOPath.Literal.size_eq
#print axioms LogicUnity.CrossRepo.BOPath.Literal.named_bo
#print axioms LogicUnity.CrossRepo.BOPath.Literal.compact_bo
#print axioms LogicUnity.CrossRepo.BOPath.Literal.six
#print axioms LogicUnity.CrossRepo.BOPath.Literal.seven
#print axioms LogicUnity.CrossRepo.BOPath.Literal.eight
