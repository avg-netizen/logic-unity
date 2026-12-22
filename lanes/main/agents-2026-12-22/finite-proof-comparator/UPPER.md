# FINITE PROOF, upper bound — the covering of recognized tapes is, by its definition, the pullback of a term embedding along a primitive recursive map, so "tree WQO ⇒ tape WQO" needs one Δ⁰₁ comprehension and no induction; the tree principle is Kruskal's theorem for a finite ranked signature (4 constants, 4 ternary symbols), not Higman and not a gap condition; print-then-compile (8b) is a syntactic identity on chain-sorted expressions

22 December 2026 · Claude lane finite-proof-comparator, fourth round (Fable 5.2) · [Lean] §2–§3 maps of sequences, ordinal-free; [hand] codes, bounds, base-theory reading; [test] §4 · Candidate A · Components 5, 8 · Roadmap Queue FINITE PROOF

Nothing here is a derivation in the formal theory RCA₀. No independence or consistency-strength statement is made. "In RCA₀" below means: an argument on paper whose steps are labelled with the induction and comprehension they use. No step was found that leaves the base theory; §6 lists what was not examined.

Both blocks are fixed at `epsStep 5`. `Recognized U` is `(Parse.decode (epsStep 5) U).isSome`, `Covers U V` is `Parse.covers (epsStep 5) (epsStep 5) U V = true`. "WQO" always means the sequence form: every infinite sequence has i < j with xᵢ ≤ xⱼ. Other forms of WQO are not equivalent over RCA₀ and are not addressed.

## 1. Codes (i)

Fix a primitive recursive pairing and finite-sequence coding in which a code bounds its length and its entries.
- **Tape.** `Pat = List (Row × ℕ)`, `Row = List ℕ`. ⌜U⌝ = ⟨⌜r₀⌝, …, ⌜r_{ℓ−1}⌝⟩ with ⌜(xs, m)⌝ = ⟨⌜xs⌝, m⟩: the full row data. |U| = ℓ is the number of rows. (In Lean: `Encodable Pat`, `Reduce.tape`.)
- **Source.** ⌜seed⌝ = ⟨0⟩, ⌜raise t⌝ = ⟨1, ⌜t⌝⟩, ⌜move p q d kids w⌝ = ⟨2, ⌜p⌝, ⌜q⌝, d, ⟨⌜kids 0⌝, …, ⌜kids (d−1)⌝⟩, ⌜w⌝⟩. A number is a source code if the kid sequence has length d, recursively (a primitive recursive test). Size |p|: seed 1, raise 1+|t|, move 1+|p|+|q|+Σ|kids|+length of w.
- **Tree.** ⌜atom i⌝ = ⟨0, i⟩ and ⌜branch i x y z⌝ = ⟨1, i, ⌜x⌝, ⌜y⌝, ⌜z⌝⟩, i < 4.
- **Script.** ⌜nil⌝ = ⟨0⟩, ⌜say p⌝ = ⟨1, p⟩, ⌜seq s t⌝ = ⟨2, ⌜s⌝, ⌜t⌝⟩, ⌜loop s a⌝ = ⟨3, ⌜s⌝, ⌜a⌝⟩.

## 2. (U1) tree WQO ⇒ WQO of sources under `Mixed.Cover`

**The tree principle, exactly.** Signature Σ: constants a₀, a₁, a₂, a₃ (`atom`) and ternary symbols b₀, b₁, b₂, b₃ (`branch`). ⊴ (`Four.Emb`) is the least relation on closed Σ-terms with
- `atom`: aᵢ ⊴ aᵢ;
- `one`, `two`, `three`: s ⊴ t_k ⇒ s ⊴ bᵢ(t₁,t₂,t₃), for k = 1, 2, 3, any s, any i;
- `match3`: s₁ ⊴ t₁, s₂ ⊴ t₂, s₃ ⊴ t₃ ⇒ bᵢ(s₁,s₂,s₃) ⊴ bᵢ(t₁,t₂,t₃), same i.

KT(Σ): for every sequence (tₙ) of closed Σ-terms there are i < j with tᵢ ⊴ tⱼ. In arithmetic ⊴ is the primitive recursive test `Four.check` (`Four.check_iff`; a derivation of s ⊴ t is bounded by the sizes of s and t).

**Identification** [checked against `PointerCoverFour.lean`: `Emb` lines 35–40, `triple` 60, `Emb.of_gap` 75, `wqo` 98, `check` 104, `check_iff` 113]:
- It is the homeomorphic embedding of first-order terms over a finite signature. Equivalently it is Kruskal's embedding of finite ordered trees with labels from a finite set compared by equality, restricted to trees in which the label fixes the number of children (0 or 3). Kruskal's node rule embeds the children of s into a subsequence of the children of t; for two lists of length 3 that is the position-wise matching (Lean: `triple`). The dive rule has no condition on labels.
- So KT(Σ) is **an instance (a restriction to a subset of trees) of Kruskal's theorem for finite trees with finitely many labels and branching ≤ 3**.
- It is **not Higman's lemma**: nesting depth is unbounded.
- It is **not a gap-condition statement**: `Four.Emb` puts no label condition on dives. The repository proves `Four.wqo` *from* `gTree_wqo` (its "finite-label gap-condition Kruskal theorem", k = 4) through `Emb.of_gap : GEmb Eq s.tree t.tree → Emb s t`. The gap embedding is a subrelation of ⊴, so that proof uses a stronger principle than the statement. The benchmark of the chain is the statement KT(Σ), not that proof.
- Shapes use only a₀, a₁, a₂ and all four bᵢ; the sub-signature without a₃ suffices.
- **Strength of KT(Σ): not determined here.** It follows from Kruskal's theorem with finite labels. [recalled, not checked, no web access] Bounded-arity term embeddings are weaker than full Kruskal; binary trees (which embed here as b₀(x, y, a₀)) already have maximal order type ε₀, so KT(Σ) would not be provable in ACA₀. Neither recollection is used anywhere below.

**The map (ii).** p ↦ `p.shape`: seed ↦ a₂; raise t ↦ b₃(a₀, a₀, shape t); move p q d kids w ↦ b₂(shape p, shape q, A), with A = `plug (expand … (read d w))`: the word is compiled to a script by `read` (recursion on the word, `process` on the script), a script node becomes a b₀ or b₁ node with third child a₀, a letter below d becomes the kid's shape, other letters a₁, `nil` and dead loops a₀. Primitive recursive on codes by recursion on the source.

Bounds [hand; tested]:
- (B1) |process i x t| ≤ |x| + 2|t| + 1 in script nodes (by cases of `process`; `select` keeps the node count), hence |read d w| ≤ 3·2^{|w|} − 2. [test: all 6 788 scoped words with d ≤ 2, length ≤ 6; observed maximum for length 8 is 73 against the bound 766]
- (B2) |shape p| ≤ 8^{|p|} in tree nodes (induction on p from (B1): a move contributes at most 1 + |shape p| + |shape q| + 3·2^{|w|}(1 + largest kid shape)). [test: all 16 712 legal sources of size ≤ 10 and all 9 841 sources of size ≤ 9 with letters up to one beyond scope; the largest observed shape has 49 nodes at size 10]
- Labels are below 4, so ⌜shape p⌝ is bounded by a primitive recursive function of |p| alone.

**Statement, induction (iii).** None is needed. `Mixed.Cover p q` is *defined* as `Four.Emb p.shape q.shape`. Only the totality of the primitive recursive function `shape` is used, which RCA₀ has. (If ⊴ is read as "a derivation exists" rather than as `check`, one uses `check_iff`: induction on t with s universally quantified, a Π⁰₁ formula with primitive recursive matrix.)

**Comprehension (iv).** Given a sequence g of source codes, h(n) = ⌜shape (g n)⌝. Its graph is Σ⁰₁ in g and, the function being total, so is the complement: one instance of Δ⁰₁-comprehension.

**Conclusion (v).** KT(Σ) gives i < j with `check (h i) (h j)`, which is `Cover (g i) (g j)`. This holds for all sources; legality plays no part.

[Lean, ordinal-free] `RoadFiniteProofUpChain.source_wqo_of_tree_wqo`: the same as a map of sequences relative to classes G, H of sequences with `closed : ∀ g ∈ G, (fun n => (g n).shape) ∈ H`. Axioms: [propext]. `Four.wqo` and `Four.check_iff` have no `Ordinal` constant in their closure (`audit-up.log`).

## 3. (U2) WQO of legal sources ⇒ WQO of recognized tapes under `Parse.covers`

**The definition decides everything.** `Parse.covers B D U V = (decode B U).isSome && (decode D V).isSome && Mixed.test (source B U) (source D V)` and `Mixed.test p q = Four.check p.shape q.shape`. So on recognized tapes
`Covers U V ↔ Four.Emb (tree U) (tree V)`, with `tree U = (Parse.source (epsStep 5) U).shape`
[Lean: `covers_iff_emb`]. The tape relation has no definition independent of the parse. U2 is therefore the pullback of a WQO along a total function, and its only content in a weak theory is that the function is primitive recursive.

**The map (ii).** U ↦ `source U`: `decode` checks the three stem rows, then runs `descend n T P` on the remaining rows P with fuel n = |P| − 20 and base T = `extendBase (epsStep 5)`; `source` returns seed on failure. `descend (n+1) T P` answers seed if P = `factorRows`, and otherwise tries `readMove T (descend n T) P` and then `descend n (nextBase T) P` under a `raise`. `readMove` searches the split points i < |P| (`findSome?` over a range), parses the prefix as p, the next placed block as q (a second bounded search), and reads the remaining rows as a stream of lines by `readStream` with fuel the number of rows; a line is one link row or one placed child block, again found by bounded search, with the continuation parsing the rest (so the parser backtracks). All recursion is on the fuel and all searches are bounded by the number of rows: primitive recursive. The bases met are T_k = `nextBase`^k (`extendBase (epsStep 5)`), k ≤ n, with |T_k 5| = 2 + 6k (`large_length`).

Bounds [hand, from the Lean lemmas named; one check in Lean]:
- **Value.** |source U| ≤ 3·|U|. From `decoded` (the tape of the parse is U), `start_len` (a move owns its two operands' rows, 4 + |P| more, and a copy of the base step), `line_kid_len` and `line_pos` (every event owns at least one row; a child event owns the child's rows), `large_length` and `beyond` (k raises above a move force 6k + 21 rows). The parse has d = number of events ≤ |U| and letters below d + |w| ≤ 2|U|. So ⌜source U⌝ ≤ g(|U|) for a primitive recursive g that does not depend on the entries of U. [checked by `#eval` of the repository's parser on the printed tapes of 12 legal diagrams, 24 to 87 rows: parse sizes 3 to 9, each parse comparator-equal to the printed diagram; `ParseSize.lean`, `ParseSize.out`]
- **Running length.** With ℓ = |U|: `readStream` on m lines costs D(m) ≤ (2ℓ+1)(C(n−1) + D(m−1)) plus list operations, and `descend` with fuel n costs C(n) ≤ (2ℓ+2)^{ℓ+4}·(C(n−1) + list operations). Hence at most (2ℓ+2)^{(ℓ+4)(ℓ+1)} calls, each a list operation polynomial in ⌜U⌝: elementary recursive. [hand, not tested; the 12 tapes parse in 3.6 s together]
- **Composite.** |tree U| ≤ 8^{3|U|}.

**Statement, induction (iii).**
- For the composite with U1 (tree WQO ⇒ tape WQO): none. Only totality of U ↦ ⌜tree U⌝.
- For U2 exactly as worded, the image sequence must consist of *legal* sources: `source_legal`. Statement: ∀U (decode U = some p → p legal), Π⁰₁ with primitive recursive matrix. Its proof is read in the next paragraph.

**Comprehension (iv).** One instance of Δ⁰₁-comprehension forms n ↦ ⌜source (f n)⌝ (or directly n ↦ ⌜tree (f n)⌝) from a sequence f of tape codes.

**Conclusion (v).** A good pair i < j of the image sequence gives `Covers (f i) (f j)` by evaluating the definition of `covers`; the two `isSome` conjuncts are the hypothesis that the tapes are recognized.

**The Lean counterpart read as arithmetic** (`RoadFiniteProofReduce`, modules `PointerCoverParse*`, `PointerCoverFour`; closure audit: 0 `Ordinal`/`Cardinal` constants for `cover_iff_covers`, `source_legal`, `converse`, `tape_wqo_of_struct_wqo`, `Parse.decoded`, `readRows_sound`, `readRows_spec`, `Four.check_iff`, and for the new `tape_wqo_of_tree_wqo`):
- `cover_iff_covers` is `Parse.covers_iff`: Boolean unfolding and `Mixed.test_iff = Four.check_iff`. `check_iff` is an induction on the tree t with s universally quantified; with ⊴ as "a derivation exists" the derivation is bounded, so the formula is Π⁰₁ (bounded matrix). Within the base theory. This was the unexamined proof; it has no further content.
- `source_legal` is `Parse.decoded` restricted to its first conjunct: `readRows_sound` → `descend_sound` (induction on the fuel, base T generalized) → `readMove_sound` (`found`: a bounded search returns an index below its bound), `Placement.read_sound`, `readStream_sound` (induction on the fuel, with the list of emitted lengths and the remaining rows generalized), `readLine_sound`, `pack_legal` ← `proper_zero` ← `proper_iff` (induction on a list), `events_low`, `events_spell` (two lists are equal if equal at every index).
  Two features are higher-type in Lean and first-order in arithmetic: `Sound T R` quantifies over a base T : ℕ → Pat and a reader R : Pat → Option Mixed. The proof only ever instantiates T with T_k and R with `descend n T_k`, k and n bounded by the number of rows, so the quantifiers become bounded number quantifiers. All other quantifiers range over sublists of the input tape and over the parse, whose code is bounded by g. Every induction formula is then bounded: within the base theory.
- The second conjunct of `decoded` (the tape of the parse is U) and `decode_spec` in the other direction (every legal tape is recognized: `descend_complete`, `readMove_complete`, `Agree.rows`, `eps_segment`) are not needed for the bound. By reading they are of the same kind (inductions on fuel, on the source, and computations by cases); I did not go through `descend_complete` line by line.
- `converse`, `tape_wqo_of_struct_wqo`: logic; the hypothesis `closed` is the comprehension instance.
- `#print axioms` lists `Classical.choice` for these theorems. I did not trace which library lemma brings it in; the arguments as read are bounded inductions with decidable case splits.

[Lean, ordinal-free] `RoadFiniteProofUpChain`: `tree`, `covers_iff_emb`, `tape_wqo_of_tree_wqo (S) (H) (closed : ∀ f ∈ S, (fun n => tree (f n)) ∈ H) (w : ∀ h ∈ H, ∃ i j, i < j ∧ Four.Emb (h i) (h j)) : ∀ f ∈ S, (∀ n, Recognized (f n)) → ∃ i j, i < j ∧ Covers (f i) (f j)`, and `wo_of_tree_wqo` (composed with the lower bound of `RoadFiniteProofReduce`, which is through ranks).

## 4. (8b) print-then-compile

**Statement found by test, sharper than asked.** Call an expression *hereditarily chain-sorted* if in every sum occurring in it, at any depth, consecutive heads do not increase under `cmpOptExp`. Then for e `Printable i` and hereditarily chain-sorted:
**`(realize i e).toExpr i = e`, syntactic equality.** On printable expressions that are not hereditarily chain-sorted it fails, and not only syntactically: the result is not even comparator-equal.

Tests (Python port; `step8b-9-9.log`, `step8c-5-10.log`, `step8d-10.log`):

| statement | universe | result |
|---|---|---|
| (8b) at stage 0 | all 4 871 raw `Printable 0` expressions of weight ≤ 9, stages < 2, nine exponents (0, 1, ω, 2, ω+1, ω·2, ω², ω^ω, ω^ω+ω) | sorted 2 996: identity in all; unsorted 1 875: identity in none, comparator-equal in none |
| (8b) at stage 1 | the 980 sorted ones printable at 1 | identity in all |
| `realize 0 e` legal | all 4 871 | all |
| (8) decomposed on sources | all 16 712 legal Mixed of size ≤ 10, e = `toExpr 0 p`, f = `tidy e` | e and f printable and hereditarily chain-sorted; f ≡ e; `(realize 0 f).toExpr 0 = f`: 0 failures each |
| (S2) one printed term | 283 notations of size ≤ 5 with coefficients ≤ 2, d ≤ 3, every k < d: 1 698 | 0 failures |
| (S3) script of a concatenation | scoped words, d ≤ 2, |w| from 1 to 4, |z| ≤ 4: 24 378 | 0 failures |
| (S4) fold of `cnfAdd` | raw sums of cnfWt ≤ 6: 176 chain-sorted, 505 not | sorted: 0 failures; unsorted: fails in all 505 |

**Proof [hand].** Induction on the weight of e with the stage i universally quantified.
- (R0) `(raises m k).toExpr i = m.toExpr (i+k)`. Induction on k. [not tested separately; inside (8b)]
- e = move j a b s with i ≤ j (from `Printable`): by (R0) the left side is `move j ((realize j a).toExpr j) ((realize j b).toExpr j) (scriptToCnf d K (read d (digits d 0 s)))`, d the length of s, K_k = `(realize j u_k).toExpr j` for s = [(some u_k, f_k)]. The induction hypothesis at stage j gives a, b and K_k = u_k. It remains to show **(S\*)** `scriptToCnf d K (read d (digits d 0 s)) = s`.
- **(S3)** For scoped words w ≠ [] and z: `read d (plus d w z) = app (read d w) (shift (read d z))`, where shift adds |w| to the letters ≥ d and `app x nil = x`, `app x (say p) = seq x (say p)`, `app x (seq s t) = app (app x s) t`, `app x (loop s a) = seq x (loop s a)` if a is live and `app x s` otherwise. Induction on w, from two facts about `process`: if the letter i does not occur in Z then `process i x Z = app x Z` (`select i true` is dead and `select i false` is the identity), and `process i x (app S Z) = app (process i x S) Z` [both tested: 23 760 and 62 208 instances on small scripts, `step8e.log`]; and `read` commutes with an injective renaming of addresses (the repository's `rename_out` is the value-level form of this; the script-level form is inside the test of (S3)). [test of (S3) as an exact script identity]
- **(S2)** `scriptToCnf d K (read d (digit d k f)) = [(some K_k, f)]`: the script of one printed term is `say k` when f = 0 and otherwise a live loop whose base compiles to [(some K_k, 0)] and whose exponent script a has `cnf a = f`. [test] **Not proved here.** It is a statement about `read`/`process` on the words built by `powerWord` (`copies`, `join`, `rise`, `target`) with values in notations. The repository proves the corresponding value statements with ordinals below ε₀ (`powerWord_val`, `term_value`, `digit_value`, through `process_eval` and `measured`); `cnf_exact` and the injectivity of `repr` translate them. No rank of a diagram is involved, only Cantor normal forms. A weak-base proof would redo those lemmas with notations in place of ordinals, by induction on the notation and on words; I did not write it.
- **(S4)** The left fold of `cnfAdd` over the one-term sums of a chain-sorted sum returns the sum. Induction on the length; `cnfAddOnto` scans from the head, so it uses transitivity (T) of `cmpOptExp` to see that no earlier term is below the new last term. [test; fails on every unsorted sum tried]
- (S\*) from these: by (S3) and the definition of `digits`, the script is `app` iterated over the scripts of the terms, each of which is one component by (S2); `scriptToCnf` of `app x Z` is `cnfAdd` folded over the components of Z; shifting letters ≥ d does not change `scriptToCnf` of a term script (they occur only in exponents); (S4) concludes.

**Use in L2.** For legal p, e = `p.toExpr 0` is printable [Lean `toExpr_printable`] and hereditarily chain-sorted [hand: `scriptToCnf` is chain-sorted, NOTE.md; tested]; f = `tidy e` is printable [Lean `Printable.tidy_ok`] and hereditarily chain-sorted [hand: `tidy` replaces atoms by comparator-equal ones; tested], f ≡ e (8a), and `(realize 0 f).toExpr 0 = f` (8b). So `cmp (canonical p) p = eq`.

**Induction and comprehension.** Π⁰₁ formulas with primitive recursive matrix; induction on the weight (8b), the word (S3), the notation and the word (S2), the list (S4). No comprehension.

## 5. Assembly: the chain, arrow by arrow

KT(Σ) ⇒(U1) WQO of sources under `Mixed.Cover` ⇒(U2) WQO of recognized tapes under `Parse.covers` ⇒(L) no infinite descent in the canonical `QiCode` order.

| arrow | grade | base-theory resources |
|---|---|---|
| U1: map `shape` | [Lean, ordinal-free] `source_wqo_of_tree_wqo`; [hand] codes and bound |shape p| ≤ 8^{|p|}, tested on 16 712 + 9 841 sources | totality of a primitive recursive function; one Δ⁰₁-comprehension; no induction |
| U2: map `source` | [Lean, ordinal-free] `converse`, `tape_wqo_of_struct_wqo`, `cover_iff_covers`, `source_legal`; [hand] bound |source U| ≤ 3|U| (checked on 12 tapes), running length elementary (untested) | totality; one Δ⁰₁-comprehension; bounded induction for legality of the parse |
| U1 and U2 together: map `tree` | [Lean, ordinal-free] `tape_wqo_of_tree_wqo` | totality; one Δ⁰₁-comprehension; no induction; legality not needed |
| L: identity map | [Lean through ranks] `forward`, `wo_of_tape_wqo`; reduction `chain`, `bad_of_descending` [Lean, ordinal-free] | induction on j − i for a formula Δ⁰₁ in the sequence; no comprehension |
| L, lemma L1 (transitivity of `before`) | [hand, tested: total preorder on all raw terms of weight ≤ 9 and on 3 811 legal sources] NOTE.md §5 | Π⁰₁-induction on weights; needs only the linear order of notations below ε₀ |
| L, lemma L2 (`Covers u v → ¬ before v u`) | [hand, tested on all legal sources of size ≤ 9 and on all pairs of subterms of their shapes] NOTE.md §6 | Π⁰₁-induction on weights, sizes, lists; Cantor-normal-form arithmetic below ε₀ without well-foundedness |
| inside L2: obligations (6), (7) | [Lean through ranks] `exponent_below`, `stage_step`; [hand] rank-free sketch; [test] | — |
| inside L2: (8a) `tidy e ≡ e` | [hand, tested on 16 712 legal sources] | Π⁰₁-induction on weight |
| inside L2: (8b) print-then-compile | [hand, tested: identity on 2 996 sorted printable expressions]; **(S2) [test only, proof not translated from ordinals to notations]** | Π⁰₁-induction; no comprehension |
| inside L2: `Covers` ⇒ `Cover` of the parses, legality of the parse | [Lean, ordinal-free], read in §3 | bounded induction |

**Not claimed.** No formal derivation in RCA₀ (the repository has no object theory, no arithmetization of these relations, no `Primrec` certificates). No independence, no consistency strength, no proof-theoretic ordinal for any of the three principles. The strength of KT(Σ) is not determined. Both ends are true statements, so in ω-models every arrow is vacuous; the content is the labelled resources.

## 6. Not done, not examined

- (S2) has no proof here, only the enumeration and the pointer to the repository's ordinal-valued proof. It is the one step of the lower bound that still passes through ordinal arithmetic, and only below ε₀.
- `descend_complete` and `decode_spec` (recognized ⇔ legal tape) were not read line by line; they are not used by any arrow as stated.
- The running-length bound of the parser is a hand recurrence, not measured.
- The coding of §1 was not implemented; (B2) and the 3|U| bound are in node counts, and the passage to code magnitudes is the routine composition with the sequence coding.
- The literature on the strength of KT(Σ) was not consulted (no web access).

## Checks

`lake build LogicUnity.CrossRepo.RoadFiniteProofUpChain`: `Built LogicUnity.CrossRepo.RoadFiniteProofUpChain (3.7s)`, `Build completed successfully (5837 jobs).` (`build-upchain.tail.log`). `#print axioms`: `source_wqo_of_tree_wqo` [propext]; `covers_iff_emb`, `tape_wqo_of_tree_wqo`, `wo_of_tree_wqo` [propext, Classical.choice, Quot.sound]. No `sorry`, no `native_decide`. Closure audit (`AuditUp.lean`, `audit-up.log`): `tree`, `covers_iff_emb`, `source_wqo_of_tree_wqo`, `tape_wqo_of_tree_wqo`, `Four.check_iff`, `Four.wqo`, `Parse.decoded`, `readRows_sound`, `readRows_spec` reach 0 `Ordinal`/`Cardinal` constants with proof bodies included; `wo_of_tree_wqo` reaches 884 (the lower bound through ranks).

---

Added 22 December 2026, 01:24 CST (fifth round). [CLOSE.md](CLOSE.md) proves (S2) on paper at the notation level, writes the number coding out with bounds on codes, analyses the distance between the two ends, and replaces the assembly table of §5.
