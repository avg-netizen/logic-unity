import LogicUnity.CrossRepo.DotWilkenHeightTerminalChainRecursion

/-! A = C stated on the native chain family alone.

`nativeChainIndex n` is the index of the `≤₁`-component that holds the least row-two chain of
length `n + 2`, and `chainValue (n + 2)` is the wall of that component (A-R1566).

* `answer_eq_coreBound_iff_chain_index`: A = C iff every chain wall is at most some chain index.
* `answer_eq_coreBound_of_chain_closed`: A = C if, for every `n`, every wall with index below
  the `(n+1)`-st chain index lies below that index.
* `chain_index_fixed`: under that hypothesis the chain index is a fixed point of `κ`.
* `answer_eq_coreBound_of_chain_fixed`: A = C if cofinally many chain indices are fixed points
  of `κ`.

None of these mentions Wilken's tower. -/

namespace LogicUnity.CrossRepo.AnswerCoreChainFixed

open Ordinal
open scoped Ordinal
open LogicUnity.CrossRepo.DotWilkenHeight OriginalProblems.Patterns
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCanonicalValueLimit RnChainVeblenCube
open Alexander313.Carlson (coreBound)

theorem nativeChainIndex_strictMono : StrictMono nativeChainIndex :=
  strictMono_nat_of_lt_succ fun n =>
    (valueIndex_lt_iff _ _).2 (HeightChainReachUpsilon.chainValue_lt_succ n)

theorem lhVal_nativeChainIndex (n : ℕ) : lhVal (nativeChainIndex n) = chainValue (n + 2) :=
  lhVal_valueIndex _

/-- **A = C iff every chain wall is at most some chain index.** -/
theorem answer_eq_coreBound_iff_chain_index :
    A = coreBound ↔ ∀ n, ∃ m, chainValue (n + 2) ≤ nativeChainIndex m := by
  constructor
  · intro h n
    have lt : chainValue (n + 2) < A := by
      rw [h, HeightChainReachUpsilon.coreBound_eq_iSup_chainValue]
      exact (HeightChainReachUpsilon.chainValue_lt_succ n).trans_le
        (Ordinal.le_iSup (fun d : ℕ => chainValue (d + 2)) (n + 1))
    rw [← iSup_nativeChainIndex] at lt
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 lt
    exact ⟨m, hm.le⟩
  · intro h
    refine le_antisymm RnAnswerCoreReduction.answer_le_coreBound ?_
    rw [HeightChainReachUpsilon.coreBound_eq_iSup_chainValue]
    refine Ordinal.iSup_le fun n => ?_
    obtain ⟨m, hm⟩ := h n
    exact hm.trans (nativeChainIndex_lt_A m).le

/-- **A = C if every chain index bounds the walls of the earlier components.** -/
theorem answer_eq_coreBound_of_chain_closed
    (h : ∀ n, ∀ x < nativeChainIndex (n + 1), lhVal x < nativeChainIndex (n + 1)) :
    A = coreBound := by
  refine answer_eq_coreBound_iff_chain_index.2 fun n => ⟨n + 1, ?_⟩
  rw [← lhVal_nativeChainIndex]
  exact (h n _ (nativeChainIndex_strictMono (Nat.lt_succ_self n))).le

/-- Under the same hypothesis the chain index is a fixed point of `κ`. -/
theorem chain_index_fixed {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ)
    (h : ∀ x < nativeChainIndex (n + 1), lhVal x < nativeChainIndex (n + 1)) :
    kappaVal R (nativeChainIndex (n + 1)) = nativeChainIndex (n + 1) := by
  have ep : (ω : O) ^ nativeChainIndex (n + 1) = nativeChainIndex (n + 1) :=
    (terminal_data_for_native_chain hR n).1
  have pos : 0 < nativeChainIndex (n + 1) :=
    lt_of_le_of_lt (bot_le : (0 : O) ≤ nativeChainIndex 0)
      (nativeChainIndex_strictMono (Nat.succ_pos n))
  have lim : Order.IsSuccLimit (nativeChainIndex (n + 1)) :=
    ep ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow pos
  exact (RnAnswerCoreReduction.kappaVal_eq_self_iff hR lim (nativeChainIndex_lt_A _)).2 h

/-- **A = C if cofinally many chain indices are fixed points of `κ`.** -/
theorem answer_eq_coreBound_of_chain_fixed {R : Rows} (hR : presents (· ≤ 2) false R)
    (h : ∀ n, ∃ m, n ≤ m ∧ kappaVal R (nativeChainIndex m) = nativeChainIndex m) :
    A = coreBound := by
  refine le_antisymm RnAnswerCoreReduction.answer_le_coreBound ?_
  rw [← iSup_nativeChainRoots hR]
  refine Ordinal.iSup_le fun n => ?_
  obtain ⟨m, nm, fx⟩ := h n
  have mono : kappaVal R (nativeChainIndex n) ≤ kappaVal R (nativeChainIndex m) := by
    rcases nm.lt_or_eq with lt | rfl
    · exact (kappaVal_strictMono hR (nativeChainIndex_strictMono lt) (nativeChainIndex_lt_A m)).le
    · exact le_rfl
  rw [fx] at mono
  exact mono.trans (nativeChainIndex_lt_A m).le

end LogicUnity.CrossRepo.AnswerCoreChainFixed

#print axioms LogicUnity.CrossRepo.AnswerCoreChainFixed.answer_eq_coreBound_iff_chain_index
#print axioms LogicUnity.CrossRepo.AnswerCoreChainFixed.answer_eq_coreBound_of_chain_closed
#print axioms LogicUnity.CrossRepo.AnswerCoreChainFixed.chain_index_fixed
#print axioms LogicUnity.CrossRepo.AnswerCoreChainFixed.answer_eq_coreBound_of_chain_fixed
