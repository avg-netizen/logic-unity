import LogicUnity.CrossRepo.RoadCrossRootMainBenchMixed

/-!
# Mixed tapes: the language is a decidable set, and occurrence under total F

* `decode_computable`: the parser `decode` of Mixed tapes, as a function of the block of the base and the tape.
* `mixedOcc : MixedOcc`: with base ε the language is a `ComputablePred`. The same for every base of `Product.Segment`
  (`inLanguage_computable`): only the block at place 5 enters.
* `mixed_occ`: so, under total F, occurrence of Mixed tapes among the dyadic charts is decidable.

Only recognition: nothing is said about names of the recognized tapes in chains, and nothing about least charts.
-/

namespace LogicUnity.CrossRepo.MainBench
open LogicUnity.TrackA.Raw RawBLPWellFormed LogicUnity.CrossRepo.RealizeTapeRecognition
open AppDyadicCritical (Leveled)
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open BOPath.Above BOPath.Above.Product

set_option autoImplicit false

/-- The parser is computable, in the block B of the base and the tape. -/
theorem decode_computable : Computable fun p : Pat × Pat => decode p.1 p.2 :=
  RoadCrossRoot.Comp.c_PointerCover_Stack_Mixed_Parse_decode

/-- **For every base with the shift property the language is a decidable set.** -/
theorem inLanguage_computable {T : ℕ → Pat} (g : Product.Segment T) : ComputablePred (InLanguage T) :=
  computablePred_of (Primrec.option_isSome.to_comp.comp (decode_computable.comp (Computable.pair (Computable.const (T 5)) Computable.id)))
    fun U => decode_spec g U

/-- **The language of Mixed tapes with base ε is a decidable set.** -/
theorem mixedOcc : MixedOcc := inLanguage_computable epsilon_jump.toSegment

/-- A tape of the language is valid. -/
theorem mixed_valid {P : Pat} (h : InLanguage epsStep P) : Valid P := by
  obtain ⟨p, l, rfl⟩ := h
  exact (Mixed.literal epsilon_jump p l).1

/-- **Under total F, occurrence of Mixed tapes among the dyadic charts is decidable**; every tape of the language has a chart. -/
theorem mixed_occ (E : (ℕ → ℕ) → Prop) (H : Leveled) :
    (charts (InLanguage epsStep) E).Occ () ∧ ∀ P, (charts (InLanguage epsStep) E).Occurs P () ↔ InLanguage epsStep P :=
  ⟨charts_occ _ E H mixedOcc, fun P => (charts_occurs _ E H P).trans (and_iff_left_of_imp mixed_valid)⟩

/-- The language is not empty and not everything. -/
theorem mixed_proper : (∃ P, InLanguage epsStep P) ∧ ∃ P, ¬ InLanguage epsStep P :=
  ⟨⟨_, .seed, trivial, rfl⟩, [], by
    rintro ⟨p, -, h⟩
    have r := rows_bound epsStep p
    have e := congrArg List.length h
    rw [Mixed.tape, List.length_append, List.length_nil] at e
    omega⟩

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.mixedOcc
#print axioms LogicUnity.CrossRepo.MainBench.mixed_occ
#print axioms LogicUnity.CrossRepo.MainBench.mixed_proper
