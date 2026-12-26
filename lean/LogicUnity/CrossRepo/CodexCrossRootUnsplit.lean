import LogicUnity.CrossRepo.CodexCrossRootSplitWitness

/-!
# CROSS-ROOT. An idle prefix and irreducible cuts
-/
namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy RawAffineTransient
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Calc.Gen
open RoadCrossRoot.Open RoadCrossRoot.More RoadCrossRoot.Comp
open RoadCrossRoot.NOrdE (ix ix_lt end_ix)
open RoadCrossRoot.Joint (Prime)
open RoadCrossRoot.Compose (advance_step)
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open StandIns
open RawMacroLeaves (Ranked)
open BOGainMultiplication (stub)
open Nat.Partrec (Code)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P Q U V W D Z : Pat} {x y z a b d : O} {k m n p : ℕ} {T : ℕ → Pat}
    {F : O → O} {i j : CutAddr} {c : Code}

theorem tree_free (h : TreeTape P) : NoDel P := by
  obtain ⟨U,rfl,u⟩ := h
  have a : Right BN DerivBlock :=
    ((op_base namesC).or (((RoadCrossRoot.NOrdE.op_jump nextP).or op_insert).or op_raise)).cls
  obtain ⟨f,_,s,d⟩ := a.named
  obtain ⟨i,m⟩ := Part.dom_iff_mem.mp (d _ u.deriv)
  obtain ⟨_,b,_⟩ := s _ i m
  exact b.root.free

theorem cutPrime_idle : ¬ NoDel cutPrime := by
  have u := cutPrime_rank
  obtain ⟨Q,m,e,w⟩ := pre_prefix (weak_pre u) ⟨_,u.rank⟩ (by decide)
  exact fun h => h (w.tail ⟨m,e⟩) idleStart_del

theorem cutPrime_prime : Prime cutPrime :=
  prime_of cutPrime_rank.valid cutPrime_out (by decide) (by decide) (by decide)

theorem unsplit_strict : ∃ P, Residual P ∧ ¬ Unsplit P ∧ ¬ NoDel P ∧
    HasRankRaw P (ε_ (ε_ (0:O))) ∧ ε_ (ε_ (0:O)) < height εF :=
  ⟨cutPrime,⟨cutPrime_prime,cutPrime_out,fun h => cutPrime_idle (tree_free h)⟩,
    fun h => h.2 cutPrime_split,cutPrime_idle,cutPrime_rank.rank,testPrime_low⟩

end LogicUnity.CrossRepo.CodexCrossRoot

