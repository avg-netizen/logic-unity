import LogicUnity.CrossRepo.RoadCrossRootWqoNormalEx
import LogicUnity.CrossRepo.RoadCrossRootWqoClassEx
import LogicUnity.CrossRepo.RoadCrossRootUniqSrc
import LogicUnity.CrossRepo.RoadCrossRootFastUse
import LogicUnity.CrossRepo.RoadCrossRootPureAll
import LogicUnity.CrossRepo.RoadCrossRootLeafRest
import LogicUnity.CrossRepo.RoadCrossRootBasesPowerRun

/-!
# CROSS-ROOT: the main theorems in one place

This file imports the modules `Wqo*`, `Uniq*`, `Fast*`, `Pure*`, `Leaf*` and `Bases*` together and restates their main theorems.
It proves nothing new: every proof only applies the theorems named in it, in most cases one.

Words used below. A tape is a `Pat`, a list of rows. `Valid P`: `P` is a legal tape. `HasRankRaw P x`: the rank of `P` is the
ordinal `x`. `stem` is a fixed block of three rows, and a tape "over" a block `U` is `stem ++ U`.

1. **The recursive class** `TreeIn` (for the block after the stem: `TreeBase`). A block is in the class if it is the list of rows
   `Tr.rows` of a tree `Tr` whose description `Tr.desc` is defined. A description `Desc` is a finite term with a rank `Desc.rank`.
2. **The joint class** `OrdZ`: the closure of the recursive class, the assembled blocks (`Assembled U x`) and the valid clear tapes
   (`Clear`) under sums of a stable left part and an isolated right part, ω-pointers over non-empty stable isolated bodies, and unary
   calls backwards to valid tapes. `OrdK` is a larger class, with a program for names.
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

/-- **Shortest tape: where.** The program `canonS` answers exactly on the tapes of the class. -/
theorem shortest_total (P : Pat) : (canonS P).isSome = true ↔ TreeIn P := canonS_class P

/-- **Shortest tape: what.** The value of `canonS` is again in the class and has the same rank. -/
theorem shortest_sound (h : canonS P = some Q) : TreeIn Q ∧ ∃ x, HasRankRaw P x ∧ HasRankRaw Q x := canonS_sound h

/-- **Shortest tape: least length.** No tape of the class with the rank of `P` has fewer rows than the value of `canonS`. Tapes outside
the class are not covered: some are shorter (`half_nat` in `UniqHalf`). -/
theorem shortest_in_class (h : canonS P = some Q) (h' : TreeIn P') (hx : HasRankRaw P x) (hy : HasRankRaw P' x) :
    Q.length ≤ P'.length := canonS_shortest h h' hx hy

/-- **A quicker program for the same reader.** `readD` keeps a memory; it gives the answer of `descT` on every tape. -/
theorem reader_same (U : Pat) : readD U = descT U := readD_eq U

/-- **A bound on its calls, not on its time.** `callsD U` is the number of calls in the run of `readD U`; the bound holds on every tape, in the
class or not. One reading of a literal leaf is one call, and the work inside it is not counted. -/
theorem reader_calls (U : Pat) : callsD U ≤ 9251*(U.length+1)^14 := readD_calls U

/-- **Well-quasi-order.** In every infinite sequence of blocks of the class some block is covered by a later one. `cov` is a
decidable relation on blocks: the canonical tree of the first embeds in that of the second. Existence only for the two positions. -/
theorem class_wqo (f : ℕ → Pat) (h : ∀ n, TreeBase (f n)) : ∃ i j, i < j ∧ cov (f i) (f j) = true := cov_wqo f h

/-- **The covering relation respects the ranks**: a covered block has the smaller or an equal rank. -/
theorem cover_rank (h : cov U V = true) (a : HasRankRaw (stem ++ U) x) (b : HasRankRaw (stem ++ V) y) : x ≤ y := cov_rank h a b

/-- **A finer order, also a well-quasi-order.** `covF U V` is decidable; it asks for `cov U V`, for an embedding of the rows, and for one
of the normal forms. In every infinite sequence of blocks of the class some block is below a later one. Existence only for the two
positions. -/
theorem finer_wqo (f : ℕ → Pat) (h : ∀ n, TreeBase (f n)) : ∃ i j, i < j ∧ covF (f i) (f j) = true := covF_wqo f h

/-- **On the class the finer order is a partial order of the blocks themselves**: it is reflexive exactly there, transitive, and two blocks
that are below each other are equal. (By `cover_rank` it respects the ranks, since `covF U V` includes `cov U V`.) -/
theorem finer_order : (∀ U, covF U U = true ↔ TreeBase U) ∧ (∀ U V W, covF U V = true → covF V W = true → covF U W = true) ∧
    ∀ U V, covF U V = true → covF V U = true → U = V :=
  ⟨covF_refl_iff,fun _ _ _ => covF_trans,fun _ _ => covF_antisymm⟩

/-- **Unique reading of words.** Two words with amounts, each over its own base and step, have the same rows at a slot above 4
exactly if their canonical word forms (`Co.canon` of `Wd.nf`, computed) are equal. -/
theorem words_unique {k k' : SKey} {c c' : PointerCover.Stack.Cnf} {e e' : Calc.Gen.Wd} {j : ℕ} (hj : 4 < j) (h : e.inc D k = some c)
    (h' : e'.inc D' k' = some c') : e.den j = e'.den j ↔ (e.nf j).canon = (e'.nf j).canon := reading_canon hj h h'

/-- **Unique reading of trees.** The normal form `nfT`, computed from the rows alone, is the form `Tr.nf` of every described tree
with these rows. -/
theorem trees_unique (s : Tr) (h : s.desc = some D) : s.nf = nfT s.rows := s.nf_tape h

/-- **One normal form for all trees of a tape.** Two described trees have the same normal form exactly if they have the same rows. -/
theorem trees_share_form {s t : Tr} (hs : s.desc = some D) (ht : t.desc = some D') : s.nf = t.nf ↔ s.rows = t.rows :=
  Tr.nf_iff hs ht

/-- **Markers are forced.** Let `V` be a tape with description `D`, `j` a slot above 4, and `k` the key of a step of the class. If the word
`e` has the amount `c`, not empty, in the step `k` over `D`, then `k` is the largest step `Co.top` of the canonical word `C` with the
rows of `e` at `j`. `g` is a pair of exact tests (`ExaR g`); there is one, `descT_exact`. -/
theorem markers_forced {g : Rdr} {V : Pat} {k : SKey} {c : PointerCover.Stack.Cnf} {C : Co} {j : ℕ} (hg : ExaR g) (r : Reads V D)
    {e : Calc.Gen.Wd} (hj : 4 < j) (sk : ∃ s : Sp, s.key = some k) (h : e.inc D k = some c) (ne : c ≠ []) (o : C.Ok j)
    (cc : C.canon = C) (de : C.den j = e.den j) : Co.top (keyG g) C j = some k := marker_forced hg r hj sk h ne o cc de

/-- **The amount does not depend on the choice of the word.** Over the description `D` of a tape `V`, at a slot `j` above 4 and in the step
with the key `k`, two words with the same rows that both have an amount have the same amount. Whether a word has an amount does depend
on its markers. -/
theorem amount_unique {V : Pat} {k : SKey} {c d : PointerCover.Stack.Cnf} {j : ℕ} (r : Reads V D) (hj : 4 < j)
    (sk : ∃ s : Sp, s.key = some k) {e e' : Calc.Gen.Wd} (h : e.inc D k = some c) (h' : e'.inc D k = some d)
    (de : e'.den j = e.den j) : d = c := amount_rows r hj sk h h' de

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

/-- **The search for `OrdZ`: it ends.** `askF k P` is a program; it searches to the depth `k` and answers a term, "no", or "depth not
enough" (`none`). On a valid tape with a rank every large depth is enough. No bound for the depth is computed. -/
theorem ordZ_search_ends (v : Valid P) (r : Ranked P) : ∃ N, ∀ k, N ≤ k → (askF k P).isSome = true := (askF_halts v r).up

/-- **The search for `OrdZ`: yes.** If it answers a term, the tape is in the class and the term is its rank. No hypothesis on `P`. -/
theorem ordZ_search_yes {k : ℕ} {t : Ot} (h : askF k P = some (some t)) : OrdZ P ∧ HasRankRaw P t.val :=
  ⟨ordL_iff.mp (askF_in k h),(askF_sound k h).rank⟩

/-- **The search for `OrdZ`: no.** If it answers "no", the tape is not in the class. No hypothesis on `P`. -/
theorem ordZ_search_no {k : ℕ} (h : askF k P = some none) : ¬ OrdZ P := fun c => askF_ordL c.toL k h

/-- **Comparison on `OrdZ`.** Two tapes of the class have ranks, and `cmpZL` returns the order of these ranks. -/
theorem ordZ_compared (p : OrdZ P) (q : OrdZ Q) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ (cmpZL P Q p q).Compares x y := cmpZL_spec p q

/-- `OrdZ` is contained in `OrdK`. -/
theorem ordZ_in_ordK (h : OrdZ P) : OrdK P := h.toK

/-- **The search for `OrdK`: it ends.** `askB leafK k P` answers yes, no, or "depth not enough" (`none`). On a valid tape with a rank
every large depth is enough. No bound for the depth is computed. -/
theorem ordK_search_ends (v : Valid P) (r : Ranked P) : ∃ N, ∀ k, N ≤ k → (askB leafK k P).isSome = true := (askB_halts v r).up

/-- **The search for `OrdK`: yes and no are right**, on every tape. -/
theorem ordK_search_right {k : ℕ} {b : Bool} (h : askB leafK k P = some b) : b = true ↔ OrdK P := by
  cases b with
  | true => exact ⟨fun _ => cls_iff.mp (askB_in k h),fun _ => rfl⟩
  | false => exact ⟨(fun c => Bool.noConfusion c),fun c => absurd h (askB_cls (cls_iff.mpr c) k)⟩

/-- **Names on `OrdK`.** A tape of the class has a rank, and `nameOf` returns a name of it at the epsilon base. -/
theorem ordK_named (h : OrdK P) : ∃ x, HasRankRaw P x ∧ denotesE epsStep (nameOf P h) x := nameOf_spec h

/-- **Comparison on `OrdK`.** Two tapes of the class have ranks, and `cmpK` returns the order of these ranks. -/
theorem ordK_compared (p : OrdK P) (q : OrdK Q) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ (cmpK P Q p q).Compares x y := cmpK_spec p q

end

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
budgets, then `cmpE` on the two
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
