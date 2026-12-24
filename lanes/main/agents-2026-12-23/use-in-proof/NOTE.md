# A use of a finite calculus in an actual proof (`use-in-proof`)

24 December 2026, Claude (Opus 5.6). Grades: [Lean] in the library, official build; [hand] argued here only; [source] quoted, "from memory" if not looked up; [conj]; [open].

## 1. What counts, written before the search

Written 01:14 CST, after reading the notes of the levels and of the two earlier uses, before looking for candidates in the library and before any proof. Later changes are listed at the end of this section.

**A use** is a theorem T with a proof such that

- **U1 (outside).** The statement of T mentions no pattern, copy, least copy, name, or closure of the calculus. Iterates, their maps, ordinals and definability may occur.
- **U2 (not a restatement).** T is not a part of the calculus in other words. Test: replace each notion in T by its definition; if the result is one of the five parts or the representation theorem for one level, T does not count.
- **U3 (used).** The proof cites a theorem of the level (occurrence, least copies, comparison, agreement, recovery, representation), not only its definitions or the normal form of the points.
- **U4 (needed).** A proof of T without the calculus would have to build it again.

**How to test U4.** No test is complete, so three are used.

- **Reversal.** Over a weak theory, T implies a statement C of the calculus. This counts only if (a) C is not provable in the weak theory, otherwise every T implies it; and (b) the implication goes from the instance of T to the instance of C in a direct way, otherwise every theorem of the same strength passes.
- **Bypass.** Look for a proof of T that imports nothing from the level. If there is one of similar length, or one that proves more, T fails. In Lean this can be checked: the module with the bypass must not import a module of the level.
- **Known theory.** If T follows from a known general theorem (normal forms, Büchi's theorem, supports in iterated ultrapowers, Higman or Kruskal), T fails.

T fails U4 if one of the last two finds a way round. It passes only with a reversal that satisfies (a) and (b).

**Later changes:** none so far.

## 2. Answer, weak points first

**Requirement 5 is still not met by any level.** I found one new theorem that uses a level (`clos`) and has a statement without patterns, but it does not need the level: I also proved it in Lean from Cantor normal forms, importing only mathlib and Ramsey's theorem. For the other candidates the same outcome is argued by hand. Section 6 says what a level would need.

1. **"Needed" is a judgement.** The tests of section 1 can refute it, as here. They cannot prove that no needed use of the present levels exists. The negative answer is about the candidates in section 4 and about the reversal test in section 5.
2. **The direct proof does rebuild two pieces**: the maps given by increasing index maps (`emb_act`), and that there are no others (`emb_eq`), which is recovery for this one structure. It does not rebuild patterns, occurrence, least copies, comparison or representation. Someone who counts recovery alone as "the calculus" could call this a needed use. I do not, because 331 lines from mathlib do it, including the normal forms.
3. The two versions of the theorem are about the same structure only by hand: `ramsey_nor` speaks about the names `Nor ℕ`, `ramsey_ord` about ordinals below W^ω. The translation of the maps is not in Lean.
4. The strength of the new theorem is that of Ramsey's theorem, not of the calculus (section 5).
5. Section 5 rests on the notes `closed-strength` and `named-strength`, which are by hand and have no second reader for most rows. For `enx` no strength analysis exists, so its row is a guess by analogy.
6. I did not search the literature for the partition property. No claim of novelty.

## 3. The theorem

W = ω^(ω^ω), so W^ω = ω^(ω^(ω+1)). A **map** (`Emb`) is an increasing g : W^ω → W^ω with g(1) = 1, g(x+y) = g(x) + g(y), g(x·ω^(ω^j)) = g(x)·ω^(ω^j) for every number j, that takes powers W^i (i a number) to such powers.

| Statement | Where | Grade |
|---|---|---|
| **Partition property.** For every finite tuple p below W^ω and every colouring of tuples with finitely many colours there is a map h such that all tuples h(g(p)), g a map, have the same colour | `ramsey_ord` | [Lean], mathlib and Ramsey only |
| The maps are exactly those given by increasing σ : ℕ → ℕ with σ(0) = 0, through W^i ↦ W^σ(i) | `emb_act`, `emb_eq` | [Lean], the same |
| The same property for the points along ℕ of the iterate, with the embeddings (increasing, all relations kept and reflected) | `ramsey_nor` | [Lean], from the level |
| These embeddings are exactly the shifts | `embN_iff` | [Lean], from `rec_nor`, `rep_nor`, `in_hull` |
| **Without the products and the condition on powers the property fails**, for the pair (ω, ω²) and two colours | `plain_fails` | [Lean] |
| Ramsey's theorem for increasing N-tuples of numbers | `ramsey` | [Lean]; I found it neither in mathlib nor in the library |

*Proof.* A tuple p involves finitely many powers of W, so g(p) depends on finitely many values of σ. Ramsey's theorem for these values gives h.

*Why it fails with order, 1 and sums alone.* Then any 0 < a < b below ω^(ω+1) can be the exponents of the images of ω and ω² (`plain_two`). Colour a pair by whether the order of its leading exponents agrees with an enumeration of the countably many exponents. One colour would give an increasing map of an ordinal above ω + 1 into ℕ, or a descending sequence in ℕ. So the products matter: they leave only ω many places free.

*Against section 1.* U1 yes. U2 yes: it is no part of the level. U3 yes: `ramsey_nor` cites recovery and representation. **U4 no**: bypass.

## 4. Candidates

| Candidate | Level | Verdict |
|---|---|---|
| Partition property (section 3) | `clos` | best one; uses the level, not needed [Lean] |
| A program decides which finite partial maps of W^ω extend to a map | `clos` | the same bypass: `emb_eq` reduces it to finitely many pairs of indices [hand] |
| A property of m-tuples of ordinals that the embeddings keep and reflect holds below ω^ω if it holds anywhere (first part of `ceiling`; below ω^(ω²) for `enx`, `ceilingN`) | `mrp`, `enx` | no patterns in the statement, already in the library; direct: write the tuple in normal form and replace its finitely many exponents [hand] |
| Each set of m-tuples of ordinals has finitely many members below all members (the restriction theorem without patterns) | `mrp`, `rep S` | known: Dickson's lemma for ordinals |
| For every well-order X, ω^(ω^ω·(1+X)) is a well-order | `clos` | ⇔ ACA₀, but known (Girard, Hirst) and proved without patterns |
| Existential theory of the iterates decidable; elementary shifts (`she_iff`) | `clos` | inside the level; and `she_iff` itself uses only names and supports |
| Solvable systems of facts about ordinals, also with parameters | `clos` | not needed: `pull_down`, Büchi (`ordinal-systems`, `ordinal-parameters`) |
| Points fixed by all iteration maps are the names without indices | all | supports in iterated ultrapowers, known |
| A common lower bound of two embeddings | `clos` | restates least copies (fails U2). The pointwise minimum itself need not be an embedding: with σ(1) < τ(1), σ(0) > τ(0) it already differs at a sum of two terms [hand] |

## 5. Why no reversal can succeed at the present levels

A reversal needs a statement C of the calculus that the weak theory does not prove. By `closed-strength` and `named-strength` the parts of `clos`, and of `rep S` for ω·ξ and for S absent, are provable in RCA₀ [hand; least copies of `clos` in Lean in all models of RCA₀]. So for them (a) of section 1 fails. The statements above RCA₀ are these, and each has its strength from a source outside the calculus:

| Statement | Equivalent to | Where the strength comes from |
|---|---|---|
| one function to all least copies | ACA₀ | finding the first elements of X; for X = ω the function is primitive recursive |
| minimal elements in sets of copies | BΣ⁰₂ | colourings with finitely many colours |
| the names form a well-order | ACA₀ | X ↦ ω^X |
| restriction theorem | WO(ω^ω), WO(ω^(ω²)) | Dickson's lemma |
| least copies, comparison for β + ξ, all β | BΣ⁰₂, IΣ⁰₂ | β may have a nonstandard number of terms |

A theorem T of one of these strengths can be equivalent to a statement of the calculus. But then it also follows from the principle in the middle column, and those have proofs without the calculus. This violates (b). The same holds for the theorem of section 3: applied to p = (W, W², …, W^N) it gives Ramsey's theorem for N-tuples [hand], and that is all its strength beyond normal forms.

The common reason: in all four levels a point is a normal form over X, the order of normal forms is known beforehand by a primitive recursive rule, and every relation of the level is read off the normal form. So a statement about points turns into a statement about finitely many elements of X. The calculus describes this translation but is not needed to carry it out.

## 6. What a level would have to express

1. **The comparison of names must not be known beforehand.** To decide which of two names is smaller, one would have to use a theorem of the level (least copies, or comparison under iteration), not a normal form that exists without it.
2. **One statement about finite data must be stronger than the theory that proves the normal forms.** The quick test for a new level: is "each pattern with a copy has a least copy" unprovable there, with no nonstandard constants in the worlds that explain it (as for β + ξ)?
3. **A relation must depend on the measure and not only on the order of the indices.** For `mmp` and `nmv` the patterns on the points of the iterates see only the indices (`named-iterates`).

A level with 1 and 3 is close to the blocked rows 21 and 22; I did not try it. Until such a level exists I suggest no further search for uses at `clos`, `mrp`, `rep S`, `enx`.

## 7. Checks

Modules `RoadCrossRootMainBenchUip{Ram,Dir,Lev,No}`. `UipDir` and `UipNo` import only mathlib and `UipRam`. Official build exit 0, 4064 jobs (`scratch/build-summary.log`). Nine theorems printed, only propext, Classical.choice, Quot.sound (`scratch/Axioms.log`). `leanchecker` exit 0 for all four (`scratch/replay.log`). No `sorry`, no `native_decide`. Hypotheses: p below W^ω; the bound is a restriction on p only. `Emb` is not empty: `emb_act` with σ = id. No large cardinal is used in `UipDir` and `UipNo`; `UipLev` uses the iterates of `clos` on the first uncountable successor, as `rec_nor` does.

## 8. Suggested texts

**ROADMAP.md**, in the row "One measure: calculi", in place of "A use in a proof that needs the calculus":

> A use in a proof that needs the calculus: none for the present levels. The best candidate, a partition property of ordinals with sums and products, has a direct proof from normal forms [Lean, N:use-in-proof]; a use would need a level whose comparison of names is not known beforehand

**ROADMAP-DETAILS.md**, after the paragraph on `shift-elementary`:

> **Use in a proof: negative for the present levels** [Lean for the theorems, hand for the verdict, no second reader; `lanes/main/agents-2026-12-23/use-in-proof/NOTE.md`]. What counts was fixed before the search: a statement without patterns, a proof that cites the level, and no way round it. Best candidate: let W = ω^(ω^ω) and consider the increasing maps of W^ω that respect 1, sums, the products x·ω^(ω^j), and powers of W. For each finite tuple p and each finite colouring there is a map h such that h(g(p)) has the same colour for all maps g. With order, 1 and sums alone this fails (`plain_fails`). It can be proved from recovery and representation (`ramsey_nor`, for the points along ℕ), but also from Cantor normal forms with mathlib and Ramsey's theorem only (`ramsey_ord`), so the level is not needed. A reversal is not available either: the parts of `clos` and of `rep S` for ω·ξ are provable in RCA₀ [hand], and each stronger statement has its strength from a known principle (first elements of X, colourings, Dickson's lemma, X ↦ ω^X, a nonstandard number of constants). In `clos`, `mrp`, `rep S` and `enx` points are normal forms whose order is known beforehand. A needed use would ask for a level where comparing names takes a theorem of the level, and where some statement about finite data is stronger than the theory of the normal forms.
