import LogicUnity.CrossRepo.GeminiCrossRootCompareGap
import LogicUnity.CrossRepo.GeminiCrossRootCompareGap2
import LogicUnity.CrossRepo.GeminiCrossRootNamesBridge
/-! Check of `not_compareC`, `not_compareA`: the statements written out, the two tapes, the runs, and what is not refuted. -/
namespace LogicUnity.CrossRepo.CgGap
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
set_option autoImplicit false
local notation "εF" => (fun a : Ordinal.{0} => ε_ a)

/-- The two statements of `RoadCrossRootMainOpen`, with the definitions unfolded. -/
theorem c_literal : ¬ ∀ P Q : Pat, OrdC P → OrdC Q → ∃ f, (cmpC tabS f P Q).isSome = true := GeminiCrossRootCompareGap.not_compareC
theorem a_literal : ¬ ∀ P Q : Pat, Wide.OrdA P → Wide.OrdA Q → ∃ f, (Wide.cmpJ tabS f P Q).isSome = true := GeminiCrossRootCompareGap.not_compareA
/-- The second module: the same two sentences, the same tape. -/
theorem second : ¬ CompareC ∧ ¬ CompareA ∧ GeminiCrossRootCompareGap2.badC = GeminiCrossRootCompareGap.badC := ⟨GeminiCrossRootCompareGap2.not_compareC, GeminiCrossRootCompareGap2.not_compareA, rfl⟩

/-- **The counterexample for `OrdC` in full**: a valid tape with 19 rows and a rank, that both programs compare with no tape at all, not even with itself. -/
theorem c_tape : Valid GeminiCrossRootCompareGap.badC ∧ OrdC GeminiCrossRootCompareGap.badC ∧ GeminiCrossRootCompareGap.badC.length = 19 ∧ HasRankRaw GeminiCrossRootCompareGap.badC (Calc.zr εF 1) ∧
    ∀ f Q, cmpC tabS f GeminiCrossRootCompareGap.badC Q = none ∧ cmpC tabS f Q GeminiCrossRootCompareGap.badC = none ∧ Wide.cmpJ tabS f GeminiCrossRootCompareGap.badC Q = none ∧ Wide.cmpJ tabS f Q GeminiCrossRootCompareGap.badC = none :=
  ⟨valid_iff_syntax.mpr (by decide +kernel), GeminiCrossRootCompareGap.badC_ordC, GeminiCrossRootCompareGap.badC_len, GeminiCrossRootCompareGap.badC_rank, fun f Q => ⟨(GeminiCrossRootCompareGap.cmpC_none_badC f Q).1, (GeminiCrossRootCompareGap.cmpC_none_badC f Q).2, (GeminiCrossRootCompareGap.cmpJ_none_badC f Q).1, (GeminiCrossRootCompareGap.cmpJ_none_badC f Q).2⟩⟩
theorem a_tape : Valid Wide.newA ∧ Wide.OrdA Wide.newA ∧ Wide.newA.length = 24 ∧ HasRankRaw Wide.newA (Calc.zr εF 1) ∧
    ∀ f Q, Wide.cmpJ tabS f Wide.newA Q = none ∧ Wide.cmpJ tabS f Q Wide.newA = none :=
  ⟨valid_iff_syntax.mpr (by decide +kernel), Wide.newA_in, by decide +kernel, Wide.newA_rank, GeminiCrossRootCompareGap.cmpJ_none_newA⟩
/-- The tape of `OrdC` refutes the statement for `OrdA` as well. -/
theorem a_from_c : ¬ CompareA := fun h => by
  obtain ⟨f, hf⟩ := h GeminiCrossRootCompareGap.badC GeminiCrossRootCompareGap.badC (Wide.OrdC.toA GeminiCrossRootCompareGap.badC_ordC) (Wide.OrdC.toA GeminiCrossRootCompareGap.badC_ordC)
  rw [(GeminiCrossRootCompareGap.cmpJ_none_badC f GeminiCrossRootCompareGap.badC).1] at hf; cases hf
/-- **The rank itself has a name**: another tape of `OrdK` has the same rank, and the program names that one. So it is the tape that the program cannot read. -/
theorem same_rank : HasRankRaw (selfT 0) (Calc.zr εF 1) ∧ OrdK (selfT 0) ∧ HasN tabS (selfT 0) :=
  ⟨self_rank, Wide.selfT_outW.1, Wide.selfT_outW.1.named.hasN tabS_ok⟩
/-- **No wrong answer**: on tapes with a rank each answer of either program is right. -/
theorem never_wrong {f : ℕ} {P Q : Pat} {o : Ordering} {x y : Ordinal.{0}} (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    (cmpC tabS f P Q = some o → o.Compares x y) ∧ (Wide.cmpJ tabS f P Q = some o → o.Compares x y) :=
  ⟨fun h => cmpC_spec tabS_ok h hx hy, fun h => Wide.cmpJ_spec tabS_ok h hx hy⟩
/-- **What is not refuted**: that some program compares all pairs is the same as `NamesC`, `NamesA`, which stay open. -/
theorem still_open : (NamesC ↔ GeminiCrossRootNamesBridge.ComparesOn OrdC) ∧ (NamesA ↔ GeminiCrossRootNamesBridge.ComparesOn Wide.OrdA) :=
  ⟨GeminiCrossRootNamesBridge.namesC_iff_comparesOn, GeminiCrossRootNamesBridge.namesA_iff_comparesOn⟩

/-- The mixed pair: one tape of `OrdW` against one of `OrdK`; the first has no name and no term of `OrdP`. -/
theorem mixed : Wide.OrdW Wide.stubP ∧ ¬ HasN tabS Wide.stubP ∧ ¬ HasT Wide.stubP ∧ ¬ OrdC Wide.stubP ∧ ∀ f, Wide.cmpJ tabS f Wide.stubP (selfT 0) = none :=
  ⟨Wide.stubP_out.1.1, GeminiCrossRootCompareGap.stubP_not_hasN, GeminiCrossRootCompareGap.stubP_not_hasT, Wide.stubP_out.2, fun f => (GeminiCrossRootCompareGap.stubP_selfT_silent f).1⟩

#eval GeminiCrossRootCompareGap.badC
#eval (Wide.stubP.length, (selfT 0).length)
#print axioms c_literal
#print axioms a_literal
#print axioms second
#print axioms c_tape
#print axioms a_tape
#print axioms a_from_c
#print axioms same_rank
#print axioms never_wrong
#print axioms still_open
#print axioms mixed
end LogicUnity.CrossRepo.CgGap
