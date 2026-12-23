import LogicUnity.CrossRepo.RoadCrossRootOpsSlowEx
import LogicUnity.CrossRepo.RoadCrossRootUniqHalf
/-!
# CROSS-ROOT: at rank ω the bound `|call n| ≤ G n + 2` is not always attained

`rows_omega` gives equality in `rows_call` for one tape of rank `ω`, the ω-pointer of a single leaf. **`rows_omega_strict`**: the ω-pointer of a body with
three rows and rank 4 has rank `ω` too, and there call `n` has `3·2^(n+1)+2` rows against the value `4·2^(n+1)`. So equality depends on the tape, not only
on the rank.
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
local notation "εF" => (fun a : O => ε_ a)
open Order (IsSuccLimit)
open RawFrozenSuffixCopy RawIsolatedProduct
variable {P Q : Pat} {x y : O} {k m n : ℕ}

/-- Two leaves and the row that copies both. -/
def fourD : Pat := RawTransientClosure.copies 3 Above.leaf 2 ++ [againRow 3 4]

theorem four_body : Valid (base++fourD) ∧ Stable (base++fourD) ∧ HasRankRaw (base++fourD) 4 := by
  have two := leaf_body.sum leaf_body
  have e2 : Above.stack Above.leaf Above.leaf = RawTransientClosure.copies 3 Above.leaf 2 := by decide
  rw [e2] at two
  have four := (two.sum two).rank
  have e4 : base ++ Above.stack (RawTransientClosure.copies 3 Above.leaf 2) (RawTransientClosure.copies 3 Above.leaf 2) =
      base ++ RawTransientClosure.copies 3 Above.leaf 2 ++
        liftAt (base.length+1) (RawTransientClosure.copies 3 Above.leaf 2).length (RawTransientClosure.copies 3 Above.leaf 2) := by decide
  rw [e4,show (1:O)+1+(1+1) = 4 by norm_num] at four
  exact again_rank two.valid two.stable (by decide) (by decide) four

/-- **A tape of rank ω whose calls stay below the bound**, for every `n`. -/
theorem rows_omega_strict : Valid (omegaPointer fourD) ∧ ∃ r : HasRankRaw (omegaPointer fourD) ω, ∀ n,
    slowT ⟨_,_,r⟩ n = 4*2^(n+1) ∧ ∃ Q, rawStep (omegaPointer fourD) n = some Q ∧ Q.length = 3*2^(n+1)+2 := by
  obtain ⟨v,s,r⟩ := four_body
  have iso : Isolated fourD := by
    intro r m
    have m : r ∈ [([0,1,2,3,4],2),([0,1,2,4,5],2),([3,5,6],1)] := m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact .root (z:=[3,4]) rfl (by simp [High])
    · exact .root (z:=[4,5]) rfl (by simp [High])
    · exact .high (by simp [High])
  have pos : 0 < fourD.length := by decide
  have p := omega_pointer_rank pos v s iso r
  rw [show (4:O)*ω = ω from Ordinal.natCast_mul_omega0 (n:=4) (by norm_num)] at p
  refine ⟨LogicUnity.CrossRepo.RawBLPWellFormed.valid_iff_syntax.mpr (by decide),p,fun n => ⟨?_,_,by
    simp only [rawStep,show Raw.case (omegaPointer fourD) = .limit by decide]; exact omega_children pos v n,?_⟩⟩
  · have q : Ranked (base++RawTransientClosure.copies 3 Above.leaf 4) := by
      have := four_body.2.2
      exact ⟨4,by
        have t := ((leaf_body.sum leaf_body).sum (leaf_body.sum leaf_body)).rank
        rwa [show (1:O)+1+(1+1) = 4 by norm_num,show Above.stack (Above.stack Above.leaf Above.leaf) (Above.stack Above.leaf Above.leaf) =
          RawTransientClosure.copies 3 Above.leaf 4 by decide] at t⟩
    refine (slow_pointer pos v s iso ⟨_,r⟩ ⟨_,p⟩ n).trans ?_
    rw [slowT_same ⟨_,r⟩ q (by decide) (by decide) (callR_M (by decide) (by decide)),
      slow_copies leaf_body.valid leaf_body.stable leaf_body.isolated ⟨_,leaf_body.rank⟩ 4 q n,leaf_slow]
    ring
  · rw [List.length_append,RawTransientClosure.copies_len,show fourD.length = 3 by decide,show base.length = 2 from rfl]; omega
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
