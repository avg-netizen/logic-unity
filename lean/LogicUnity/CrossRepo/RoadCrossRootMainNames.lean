import LogicUnity.CrossRepo.RoadCrossRootBasesPowerRun

/-!
# CROSS-ROOT: the main theorems on names at supported bases

A part of `RoadCrossRootMain`, where the words are explained. Nothing new is proved: the proofs only apply the theorems named in them.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Main
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-! ## 3. Names at supported bases

In every statement of this section `T` is a supported base (`Jumps T F`). Where they occur, `Ss` is a list of supported bases
(`Supported Ss`), `Rs` a list of rules with supported bases and sound tables (`RulesOk T Rs`), and `A` a table of blocks of epsilon rank
whose advances lie in the cone of `T` (`AtomsOk T A`). -/

section
open Compose
variable {T : ℕ → Pat} {F : O → O} {Ss : List (ℕ → Pat)} {Rs Rs' : List Rule} {A A' : ℕ → Pat}
variable {P Q : Pat} {i j : CutAddr} {f f' : ℕ} {x y : O}

/-- **`nameB` is right whenever it answers**, on every tape: at a supported base `T`, for a list `Ss` of supported bases. -/
theorem nameB_right (g : Jumps T F) (hs : Supported Ss) (h : nameB T Ss f P = some i) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE T i x := nameB_sound g hs h

/-- **`nameB` answers on the class `CompositeAt T Ss`**, with one and the same name at all large budgets. No budget is computed. -/
theorem nameB_answers (g : Jumps T F) (hs : Supported Ss) (h : CompositeAt T Ss P) :
    ∃ i x, Settles (fun f => nameB T Ss f P) i ∧ HasRankRaw P x ∧ denotesE T i x := nameB_settles g hs h

/-- **`nameN` is right whenever it answers**, on every tape. It extends `nameB` by a list `Rs` of rules, that is, supported bases
with sound tables (`RulesOk T Rs`). -/
theorem nameN_right (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (h : nameN T Ss Rs f P = some i) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE T i x := nameN_sound g hs hr h

/-- **`nameN` answers on the class `CompositeN T Ss Rs`**, with one and the same name at all large budgets. No budget is
computed. -/
theorem nameN_answers (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (h : CompositeN T Ss Rs P) :
    ∃ i x, Settles (fun f => nameN T Ss Rs f P) i ∧ HasRankRaw P x ∧ denotesE T i x := nameN_settles g hs hr h

/-- **`nameP` is right whenever it answers**, on every tape. It extends `nameN` by products and powers, computed over a table `A` of
blocks of epsilon rank whose advances lie in the cone of `T` (`AtomsOk T A`). -/
theorem nameP_right (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A)
    (h : nameP T Ss Rs A f P = some i) : Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE T i x := nameP_sound g hs hr ok h

/-- **`nameP` answers on the class `CompositeP T Ss Rs A`**, with one and the same name at all large budgets. No budget is
computed. -/
theorem nameP_answers (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (ok : AtomsOk T A) (h : CompositeP T Ss Rs A P) :
    ∃ i x, Settles (fun f => nameP T Ss Rs A f P) i ∧ HasRankRaw P x ∧ denotesE T i x := nameP_settles g hs hr ok h

/-- **Comparison by names.** If `nameP` names two tapes at the same `T` with the same `Ss`, possibly with different rules, tables and
budgets, then `cmpE` on the two names returns the order of the two ranks. -/
theorem nameP_compared (g : Jumps T F) (hs : Supported Ss) (hr : RulesOk T Rs) (hr' : RulesOk T Rs') (ok : AtomsOk T A)
    (ok' : AtomsOk T A') (h : nameP T Ss Rs A f P = some i) (h' : nameP T Ss Rs' A' f' Q = some j)
    (r : HasRankRaw P x) (s : HasRankRaw Q y) : (cmpE T i j).Compares x y := nameP_cmp g hs hr hr' ok ok' h h' r s

/-- **ω^x on names.** From a name of `x` the program `expR` settles on a name of `ω^x` exactly if `x` is in the closure `Cl A` of 0
and the ranks of the table `A` under addition and ω^x. -/
theorem omega_power_named (ok : AtomsOk T A) (g : Jumps T F) (d : denotesE T i x) :
    (∃ k, Settles (fun f => expR T A f i) k ∧ denotesE T k (ω^x)) ↔ Cl A x := expR_iff ok g d

/-- **Every composite input has a name at every supported base.** Existence only. -/
theorem composite_has_name (g : Jumps T F) (h : Calc.CompositeInput P) : ∃ x i, HasRankRaw P x ∧ denotesE T i x := composite_named g h

end
end LogicUnity.CrossRepo.RoadCrossRoot.Main
