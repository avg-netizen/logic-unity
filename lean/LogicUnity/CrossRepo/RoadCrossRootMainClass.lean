import LogicUnity.CrossRepo.RoadCrossRootWqoNormalEx
import LogicUnity.CrossRepo.RoadCrossRootWqoClassEx
import LogicUnity.CrossRepo.RoadCrossRootWqoTrb
import LogicUnity.CrossRepo.RoadCrossRootFastUse
import LogicUnity.CrossRepo.RoadCrossRootFastAll
import LogicUnity.CrossRepo.RoadCrossRootUniqFar
import LogicUnity.CrossRepo.RoadCrossRootUniqGap
import LogicUnity.CrossRepo.RoadCrossRootPureAll

/-!
# CROSS-ROOT: the main theorems on the recursive class

A part of `RoadCrossRootMain`, where the words are explained. Nothing new is proved: the proofs only apply the theorems named in them.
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
the class are not covered, and some are shorter: `shorter_both`. -/
theorem shortest_in_class (h : canonS P = some Q) (h' : TreeIn P') (hx : HasRankRaw P x) (hy : HasRankRaw P' x) :
    Q.length ≤ P'.length := canonS_shortest h h' hx hy

/-- **Tapes outside the class can be shorter.** For `m > 0` there is a valid tape of rank `ε_(2m)` with `2m+7` rows that is not in the
recursive class, and every tape of the class with this rank has at least `4m+6` rows. That the class has a tape of this rank is not said here; it is
in `shorter_both`. It is not said that the short tapes are shortest among all tapes. -/
theorem shorter_outside {m : ℕ} (hm : 0 < m) :
    (∃ P, Valid P ∧ HasRankRaw P (ε_ ((2*m : ℕ):O)) ∧ P.length = 2*m+7 ∧ ¬ TreeIn P) ∧
    ∀ P', TreeIn P' → HasRankRaw P' (ε_ ((2*m : ℕ):O)) → 4*m+6 ≤ P'.length := by
  obtain ⟨P,v,_,r,e,o⟩ := half_not_class hm
  refine ⟨⟨P,v,r,e,o⟩,fun P' i r' => ?_⟩
  by_contra c
  have q : (NONote.ofNat (2*m)).repr = ((2*m : ℕ):O) := nat_repr _
  refine short_not_class (f:=NONote.ofNat (2*m)) ?_ (by rw [q]; exact r') (by rw [(half_nat hm).2]; omega) i
  rw [q]
  exact (natCast_lt_omega0 _).trans_le (left_le_opow _ omega0_pos)

/-- **The least length in the class and a shorter tape outside, at the same rank.** For `m > 0` there is a valid tape of rank `ε_(2m)` with `2m+7` rows
that is not in the recursive class, and there is a tape of the class with this rank and `4m+6` rows, and no tape of the class with this rank has
fewer. So the difference `2m-1` has no bound. It is not said that `2m+7` is the least length among all tapes. -/
theorem shorter_both {m : ℕ} (hm : 0 < m) :
    ∃ P Q, (Valid P ∧ HasRankRaw P (ε_ ((2*m : ℕ):O)) ∧ P.length = 2*m+7 ∧ ¬ TreeIn P) ∧
      (TreeIn Q ∧ HasRankRaw Q (ε_ ((2*m : ℕ):O)) ∧ Q.length = 4*m+6) ∧
      ∀ Q', TreeIn Q' → HasRankRaw Q' (ε_ ((2*m : ℕ):O)) → 4*m+6 ≤ Q'.length := Calc.Gen.shorter_both hm

/-- **A quicker program for the same reader.** `readD` keeps a memory; it gives the answer of `descT` on every tape. -/
theorem reader_same (U : Pat) : readD U = descT U := readD_eq U

/-- **A bound on its calls, not on its time.** `callsD U` is the number of calls in the run of `readD U`; the bound holds on every tape, in the
class or not. One reading of a literal leaf is one call, and the work inside it is not counted. -/
theorem reader_calls (U : Pat) : callsD U ≤ 9251*(U.length+1)^14 := readD_calls U

/-- **The same reader with a memory in the leaves too.** `readD'` gives the answer of `descT` on every tape. `totalE U` adds to the calls of the
reader, for each tape and each block in its two final tables, the calls in one reading of it. No bound on time. -/
theorem reader_all_calls (U : Pat) : readD' U = descT U ∧ totalE U ≤ 508805*(U.length+3)^21 := ⟨readD'_eq U,totalE_calls U⟩

/-- **The reader with tables**, `rdB`: the test on the normal form with tables. It was the quickest so far on the tapes tried [computation]. It gives the answer of `descT` on every tape. The first bound is
for the number of its tests of small blocks and literal leaves; `litAll U` adds the calls inside them, one test for each entry of the two final
tables. No bound on time. -/
theorem reader_tables (U : Pat) : rdB U = descT U ∧ (tbsOf U).tk ≤ 4*(U.length+1)^3 ∧ litAll U ≤ 216*(U.length+3)^10 :=
  ⟨(rdB_eq U).trans (readD_eq U),tbsOf_calls U,litAll_calls U⟩

/-- **The tree of a tape.** The program `treeB` answers exactly on the blocks of the class, with a tree that has these rows and the description that
`descT` gives. Which of several trees it returns is not said. (`treeOf` in `WqoMkt` is an earlier program with the same properties, `treeOf_iff`.) -/
theorem tree_of_tape (U : Pat) : ((treeB U).isSome = true ↔ TreeBase U) ∧
    ∀ s, treeB U = some s → s.rows = U ∧ s.desc = descT U :=
  ⟨treeB_iff U,fun _ h => ⟨(treeB_desc h).1,(treeB_desc h).2.trans (readD_eq U)⟩⟩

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

end LogicUnity.CrossRepo.RoadCrossRoot.Main
