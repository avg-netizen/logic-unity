import LogicUnity.CrossRepo.RoadCrossRootWqoNormalEx
import LogicUnity.CrossRepo.RoadCrossRootUniqForm
import LogicUnity.CrossRepo.RoadCrossRootPureAll
import LogicUnity.CrossRepo.RoadCrossRootLeafRest
import LogicUnity.CrossRepo.RoadCrossRootBasesPowerRun

/-!
# CROSS-ROOT: the main theorems in one place

This file imports the modules `Wqo*`, `Uniq*`, `Pure*`, `Leaf*` and `Bases*` together and restates their main theorems.
It proves nothing new: every proof is one application of the theorem named in it.

Words used below. A tape is a `Pat`, a list of rows. `Valid P`: `P` is a legal tape. `HasRankRaw P x`: the rank of `P` is the
ordinal `x`. `stem` is a fixed block of three rows, and a tape "over" a block `U` is `stem ++ U`.

1. **The recursive class** `TreeIn` (for the block after the stem: `TreeBase`). A block is in the class if it is the list of rows
   `Tr.rows` of a tree `Tr` whose description `Tr.desc` is defined. A description `Desc` is a finite term with a rank `Desc.rank`.
2. **The joint class** `OrdZ`: the closure of the recursive class, the assembled blocks and the clear tapes under sums, ω-pointers and
   unary calls backwards. `OrdK` is a larger class, with a program for names.
3. **Names at supported bases**. A base `T` is supported if `Jumps T F` for some function `F`. `denotesE T i x`: the name `i` stands
   for the ordinal `x` at the base `T`. `Settles f i`: `f` gives the answer `i` at all large budgets.

"Existence only" marks a statement that gives no program. A guide to the modules: `lanes/main/cross-root/README.md`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Main
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-! ## 1. The recursive class -/

section
open Calc.Gen
variable {P P' Q Q' U V : Pat} {D D' : Desc} {x y : O}

/-- **Decision.** The program `descT` answers exactly on the blocks of the class. -/
theorem class_decided (U : Pat) : (descT U).isSome = true ↔ TreeBase U := descT_class U

/-- **Meaning of the answer.** The answer of `descT` is a description whose rank is the rank of the tape over `U`. -/
theorem class_rank (h : descT U = some D) : HasRankRaw (stem ++ U) D.rank := (descT_sound h).block.rank

/-- **Comparison.** For two blocks of the class the program `cmpT` answers, with the order of the two ranks. -/
theorem class_compared (hU : TreeBase U) (hV : TreeBase V) (r : HasRankRaw (stem ++ U) x) (s : HasRankRaw (stem ++ V) y) :
    ∃ o, cmpT U V = some o ∧ o.Compares x y := cmpT_spec hU hV r s

/-- **Canonical form: where.** The program `canonF` answers exactly on the tapes of the class. -/
theorem canonical_total (P : Pat) : (canonF P).isSome = true ↔ TreeIn P := canonF_class P

/-- **Canonical form: what.** The canonical tape is again in the class, is valid, and has the same rank. -/
theorem canonical_sound (h : canonF P = some Q) : TreeIn Q ∧ Valid Q ∧ ∃ x, HasRankRaw P x ∧ HasRankRaw Q x := canonF_sound h

/-- **Canonical form: uniqueness.** Two tapes of the class have the same rank exactly if their canonical tapes are equal. -/
theorem canonical_unique (h : canonF P = some Q) (h' : canonF P' = some Q') (hx : HasRankRaw P x) (hy : HasRankRaw P' y) :
    x = y ↔ Q = Q' := canonF_iff h h' hx hy

/-- **Well-quasi-order.** In every infinite sequence of blocks of the class some block is covered by a later one. `cov` is a
decidable relation on blocks: the canonical tree of the first embeds in that of the second. Existence only for the two positions. -/
theorem class_wqo (f : ℕ → Pat) (h : ∀ n, TreeBase (f n)) : ∃ i j, i < j ∧ cov (f i) (f j) = true := cov_wqo f h

/-- **The covering relation respects the ranks**: a covered block has the smaller or an equal rank. -/
theorem cover_rank (h : cov U V = true) (a : HasRankRaw (stem ++ U) x) (b : HasRankRaw (stem ++ V) y) : x ≤ y := cov_rank h a b

/-- **Unique reading of words.** Two words with amounts, each over its own base and step, have the same rows at a slot above 4
exactly if their canonical word forms (`Co.canon` of `Wd.nf`, computed) are equal. -/
theorem words_unique {k k' : SKey} {c c' : PointerCover.Stack.Cnf} {e e' : Calc.Gen.Wd} {j : ℕ} (hj : 4 < j) (h : e.inc D k = some c)
    (h' : e'.inc D' k' = some c') : e.den j = e'.den j ↔ (e.nf j).canon = (e'.nf j).canon := reading_canon hj h h'

/-- **Unique reading of trees.** The normal form `nfT`, computed from the rows alone, is the form `Tr.nf` of every described tree
with these rows. -/
theorem trees_unique (s : Tr) (h : s.desc = some D) : s.nf = nfT s.rows := s.nf_tape h

/-- **The normal form loses nothing**: the rows can be read back from it. This holds for every list of rows. -/
theorem normal_form_rows (U : Pat) : (nfT U).rows = U := nf_rows U

/-- **Needed constructors.** `Enough S`: every described tree has the same rows as some described tree built with the constructors
in `S` only, at every depth. This holds exactly if `S` has `put`, `cat`, `cap`, `ovr`, `hi`, `mk`, and one of `one` and `sm`; so
`inn`, `ptr` and `nst` are never needed. Existence only. -/
theorem constructors_needed (S : Con → Prop) :
    Enough S ↔ S .put ∧ S .cat ∧ S .cap ∧ S .ovr ∧ S .hi ∧ S .mk ∧ (S .one ∨ S .sm) := enough_iff S

end

/-! ## 2. The joint class -/

section
open Calc.Gen
variable {P Q : Pat}

/-- **Decision on `OrdZ`**, for tapes that are valid and have a rank: `decRankedZ` is a program, by a search that halts; no bound
for its running time is proved. -/
theorem ordZ_decided (v : Valid P) (r : Ranked P) : @decide (OrdZ P) (decRankedZ v r) = true ↔ OrdZ P :=
  @decide_eq_true_iff _ (decRankedZ v r)

/-- **Comparison on `OrdZ`.** Two tapes of the class have ranks, and `cmpZL` returns the order of these ranks. -/
theorem ordZ_compared (p : OrdZ P) (q : OrdZ Q) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ (cmpZL P Q p q).Compares x y := cmpZL_spec p q

/-- `OrdZ` is contained in `OrdK`. -/
theorem ordZ_in_ordK (h : OrdZ P) : OrdK P := h.toK

/-- **Decision on `OrdK`**, for tapes that are valid and have a rank, by the program `decOrdK`. -/
theorem ordK_decided (v : Valid P) (r : Ranked P) : @decide (OrdK P) (decOrdK v r) = true ↔ OrdK P :=
  @decide_eq_true_iff _ (decOrdK v r)

/-- **Names on `OrdK`.** A tape of the class has a rank, and `nameOf` returns a name of it at the epsilon base. -/
theorem ordK_named (h : OrdK P) : ∃ x, HasRankRaw P x ∧ denotesE epsStep (nameOf P h) x := nameOf_spec h

/-- **Comparison on `OrdK`.** Two tapes of the class have ranks, and `cmpK` returns the order of these ranks. -/
theorem ordK_compared (p : OrdK P) (q : OrdK Q) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ (cmpK P Q p q).Compares x y := cmpK_spec p q

end

/-! ## 3. Names at supported bases -/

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

/-- **Comparison by names.** If `nameP` names two tapes, possibly with different rules, tables and budgets, then `cmpE` on the two
names returns the order of the two ranks. -/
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
