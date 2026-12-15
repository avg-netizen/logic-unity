import LogicUnity.CrossRepo.RnEffectivePairTailRange

/-! Focused interfaces, transitive-axiom audit, and bounded executable checks
for the original-code one-pair-prefix comparison fragment. -/

open OriginalProblems.Patterns Ordinal
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnFirstPairMinima
open LogicUnity.CrossRepo.RnEffectivePairTail
open Proofs.N27 Proofs.N61

example (m n : ℕ) : pairTailCodeTest (encodePairTail m n) = true :=
  (pairTailCodeTest_spec _).2 (pairTailCode_encodePairTail m n)

example : Computable (fun p : ℕ × ℕ => pairTailLE p.1 p.2) :=
  computable_pairTailLE

example : Primrec₂ pairTailEQ := primrec_pairTailEQ
example : Primrec₂ pairTailLT := primrec_pairTailLT

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c s : ℕ} (hc : pattern 2 c) (hs : PairTailShape c s) :
    valueIs rows 2 c (firstTarget rows + ((size c - (s + 2) : ℕ) : Ord)) :=
  pairTail_valueIs_pure hR hc hs

example : Nonempty ((canonicalValue 2 '' {c | pattern 2 c ∧ PairTailCode c}) ≃o
    Set.Iio (ω : Ord)) :=
  ⟨pairTailValueOrderIso (presents_canon (· ≤ 2) false)⟩

example (m n m' n' : ℕ) :
    pairTailLE (encodeCandidatePairTail m n) (encodeCandidatePairTail m' n') = true ↔
      U.t (candidatePairTail m n) ≤ U.t (candidatePairTail m' n') :=
  candidatePairTail_test m n m' n'

example (m n : ℕ) :
    canonicalValue 2 (encodePairTail m (n + 1)) =
      canonicalValue 2 (encodePairTail m n) + 1 :=
  canonical_encodePairTail_succ m n

#eval pairTailCodeTest (encodePairTail 0 0)
#eval pairTailCodeTest (encodePairTail 1 1)
#eval pairTailCodeTest 0
#eval pairTailLE (encodePairTail 1 0) (encodePairTail 0 1)
#eval pairTailEQ (encodePairTail 0 1) (encodePairTail 1 1)
#eval pairTailLT (encodePairTail 0 1) (encodePairTail 1 0)

#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.PairTailCode
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTail_source_unique
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.strictSecond_of_shape
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.finiteTailMap
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.finiteTailMap_after
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.finiteTailMap_strictMono
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.strictMono_add_offset_le
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTail_attains
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTail_valueIs
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTail_valueIs_pure
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTail_canonical
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTailRowTest
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTailRowTest_spec
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTailTest
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTailTest_spec
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTailCodeTest
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTailCodeTest_spec
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.primrec_pairTailRowTest
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.primrec_pairTailTest
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.primrec_pairTailCodeTest
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.computable_pairTailCodeTest
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTailLE
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTailLE_tail_spec
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.primrec_pairTailLE
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.computable_pairTailLE
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTailLE_spec
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTailEQ
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTailEQ_spec
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.primrec_pairTailEQ
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTailLT
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTailLT_spec
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.primrec_pairTailLT
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.encodePairTail
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.size_encodePairTail
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.rel_encodePairTail_one
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.rel_encodePairTail_two
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pattern_encodePairTail
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.shape_encodePairTail
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTailCode_encodePairTail
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.canonical_encodePairTail
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTail_value_range
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTailRangeIso
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.natOmegaIso
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTailValueOrderIso
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.pairTail_comparison_contract
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.candidatePairTail
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.candidatePairTail_value
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.candidatePairTail_rank
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.encodeCandidatePairTail
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.candidatePairTail_calibration
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.candidatePairTail_compare
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.canonical_pairTail_normalize
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.canonical_encodePairTail_succ
#print axioms LogicUnity.CrossRepo.RnEffectivePairTail.candidatePairTail_test
