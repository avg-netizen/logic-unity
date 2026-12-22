# FINITE PROOF, round 3 — obligations 6 and 7 pass (and hold for all terms, through ranks); the comparator is a total preorder on every raw expression enumerated, with no normal-form hypothesis; a paper argument for L1 and L2 whose key step is a scan lemma that needs no transitivity

22 December 2026 · Claude lane finite-proof-comparator (Fable 5.2) · [Lean] for §4 only, everything else [test] or [hand] · Candidate A · Components 5, 8, 10 · Roadmap Queue FINITE PROOF

Scope was changed by the coordinating thread during the round: Step A in full, the enumerations of Step B, enumerations of L1 and L2, and a written argument in place of the Lean proofs of Steps B and C. No rank-free Lean was written. Nothing here is a derivation in the formal theory RCA₀, and no independence or strength result is claimed.

## 1. The statements, against the real definitions

`cmp u v` abbreviates `cmpExpr u v`; `cmpCnfExpr c v` and `cmpCnf c c'` are `cmpCnfExprFuel` and `cmpCnfFuel` with fuel above the sum of the weights. "x ≤ y" means the comparator does not return `gt`, "x < y" that it returns `lt`, "x ≡ y" that it returns `eq`.

- **(7)** for every `t : Mixed` and `n`: `cmpExpr (t.toExpr n) (t.toExpr (n+1)) ≠ .gt`.
- **(6)** for scripts `s`, `t` with `s.live`, every `d`, kids and stage: `cmpCnf (scriptToCnf 0 Fin.elim0 t) (cnfMulPow (scriptToCnf d kids s) (cnf t)) ≠ .gt`. The left side is the exponent read as a sum: `expand` gives every letter of the exponent the leaf 1, which is what `scriptToCnf` with `d = 0` does.
- **(1)** skew-symmetry of `cmpExpr` and `cmpCnf`; transitivity of the three comparators over every mixed chain. Since `cmpCnfExpr` has no reverse, the test is: the relation on the disjoint union of `Expr` and `Cnf` given by the three comparators is a total preorder.
- **L1** `before` is transitive on canonical codes. **L2** `Covers u v → ¬ before v u`. At the level of sources: `Mixed.Cover p q → cmp q p ≠ .lt`, and `cmp (canonical p) p = .eq` for legal `p`.

## 2. Tests (halting enumerations; all counts are complete enumerations up to the bound unless "sampled")

Tool: a Python port of the definitions (`port.py`, `port2.py`): `cmpExprFuel`/`cmpCnfExprFuel`/`cmpCnfFuel`, `cnfAdd`, `cnfMulPow`, `scriptToCnf`, `Script.read`/`process`/`select`, `cnf`, `toExpr`, `tidy`/`collapse`/`realize`/`digits`/`canonical`, `shape`, `Four.Emb`. One process, memory capped at 2 GB.
**Validation against Lean** (`Validate.lean`, `#eval` of the repository's own definitions, `Validate.out`): 440 values on 14 diagrams agree — 196 `Mixed.cmp`, 196 `Mixed.test`, 12 canonical forms (shape equality by covering both ways), 28 instances of (7), 8 of (6). The fuelled comparator equals the unfuelled recursion the enumerations use on all 8 281 pairs of raw expressions of weight ≤ 6 (`stepF`).
Sizes. Mixed: seed 1, raise 1+|t|, move 1+|p|+|q|+Σ|kids|+length of the word. Script: nil, say 1; seq, loop 1+|s|+|t|. Raw `Expr`/`Cnf`: the repository's `wt`/`cnfWt`, stages < 2 or < 3, exponents from {0, 1} or {0, 1, ω}.

| statement | universe and bound | instances | failures |
|---|---|---|---|
| (7) | all legal Mixed of size ≤ 10 (16 712), stages n = 0, 1, 2 | 50 136 (30 `eq`) | 0 |
| (7) | all Mixed of size ≤ 9 with letters up to one beyond scope (9 841), n = 0, 1, 2 | 29 523 | 0 |
| (6) | all scripts of size ≤ 5 over 3 letters (548); live s × any t = 263 040 pairs; d ≤ 3, kids from 6 expressions (259 choices) | 68 127 360 (0 `eq`) | 0 |
| (6) without liveness | same scripts, dead base | 32 640 pairs give `gt` | (liveness is needed) |
| (1) total preorder on Expr ⊔ Cnf, **raw** | weight ≤ 9, stages < 2, exponents {0,1}: 5 251 Expr + 681 Cnf (cnfWt ≤ 6) | 35 188 624 pairs = all triples | 0 skew, 0 transitivity |
| (1) the same | weight ≤ 8, stages < 3, exponents {0,1,ω}: 7 897 Expr + 970 Cnf | 78 623 689 pairs = all triples | 0, 0 |
| L1 on canonical codes | the 219 distinct `canonical p`, p legal of size ≤ 9 | 47 961 pairs = all 10 503 459 triples | 0, 0 |
| `cmp` on all legal sources | 3 811 legal Mixed of size ≤ 9 | 14 523 721 pairs = all triples | 0, 0 |
| L2 on canonical codes | 219 codes, 47 961 ordered pairs, 1 852 covered | 1 852 | 0 |
| L2 on legal sources | 3 811², 1 501 928 covered | 1 501 928 | 0 |
| L2 on illegal sources | 1 060 illegal Mixed of size ≤ 8, 62 725 covered pairs | 62 725 | 0 |
| (8) `cmp (canonical p) p = eq`, `canonical` idempotent and legal | 3 811 legal Mixed of size ≤ 9 | 3 811 | 0 |
| distinct canonical codes are never `eq` | 219 codes | 47 742 pairs | 0 |

A pair matrix decides all triples: with L(x) the number of elements below x, a skew-symmetric comparison is a total preorder exactly when it equals the comparison of L-values on every pair; that is what was checked.
The parser and the tape encoding were not ported. "L2 on canonical codes" is therefore tested on the diagrams `canonical p`, and "L2 on legal sources" on every legal diagram of the size, which covers whatever `Parse.source` returns within the bound.

Lemmas of the paper argument (§5, §6), same tool:

| lemma | universe | instances | failures |
|---|---|---|---|
| (A) scan lemma | raw Expr weight ≤ 8, stages < 3: 3 024 moves × 3 025 | 9 147 600 (scan `gt` 2 394 351, `eq` 2 850) | 0 |
| (D) inside the proof of (A) | moves of weight ≤ 7 | 125 316 pairs | 0 |
| (M) scan monotone in the target | weight ≤ 6 | 377 010 triples | 0 |
| parts: p < u, q ≤ u, q ≡ u only if c = [], c ≤ u | 3 024 raw moves | 3 024 | 0 |
| embedding `cmpCnfExpr c v = cmpCnf c [(some v,0)]` | 231 Cnf × 3 025 Expr | 698 775 | 0 |
| (Mono) move monotone, same stage | raw; 300 ≤-pairs of Expr sampled from 13 873 (weight ≤ 6), 200 ≤-pairs of Cnf, 3 stages | 54 000 000 (sampled) | 0 |
| (Mono) with n < n′ | raw; 150 sampled ≤-pairs of Expr (weight ≤ 5) and of Cnf, 3 stage pairs | 10 125 000 (sampled) | 0 |
| `cnfAdd`: both arguments ≤ sum, monotone both sides, result chain-sorted | the 36 chain-sorted Cnf of cnfWt ≤ 4 | 1 296 pairs, all monotonicity triples | 0 |
| `cnfAdd`, same laws | **raw** Cnf (75 of cnfWt ≤ 4) | 5 625 pairs | **fails**: ys ≤ xs+ys in 452 pairs, monotone left in 6 664 triples, result unsorted in 3 217; xs ≤ xs+ys and monotone right never fail |
| `cnfMulPow`: xs ≤ xs·ω^f, monotone in xs and f | the 75 raw Cnf, exponents {0,1} | all pairs | 0 |
| `scriptToCnf` is chain-sorted; monotone in the kids | 548 scripts, d ≤ 2, kids from 7 raw Expr | 31 236; 445 524 | 0 |
| (C0) `val_n (shape p) = [(some (toExpr n p), 0)]` | 3 811 legal Mixed, n = 0, 1 | 7 622 | 0 |
| (b*) induction statement of L2 on all subterms | 1 635 subterms of those shapes, 2 673 225 ordered pairs, n = 0, 1 | 62 260 embedded | 0 |
| (C3) pure sum = Cantor normal form of `cnf t` | 7 882 scripts of size ≤ 9 | 7 882 | 0 |

## 3. Where a law needs a subclass

- **The order laws need none.** Skew-symmetry and transitivity over all mixed chains held on every raw expression and raw sum enumerated, including sums that are not sorted. So L1 does not depend on canonical codes, legality, or normal forms.
- **Sum laws need sorted sums.** `ys ≤ cnfAdd xs ys` and monotonicity of `cnfAdd` in its left argument fail on unsorted sums and hold on chain-sorted ones (consecutive heads not increasing under `cmpOptExp`). `scriptToCnf` always returned a chain-sorted sum.
- (6) needs the base script live. L2 held on illegal diagrams as well as legal ones.

## 4. [Lean] `RoadFiniteProofCmpFacts` (through ranks; 75 lines)

[RoadFiniteProofCmpFacts](../../../../lean/LogicUnity/CrossRepo/RoadFiniteProofCmpFacts.lean)
- `stage_step (t : Mixed) (n : ℕ) : cmpExpr (t.toExpr n) (t.toExpr (n+1)) ≠ .gt` — (7) for every diagram and stage.
- `exponent_below (d) (kids : Fin d → Mixed) (n) (s t : Script) (l : s.live = true) (k) (fuel : … < k) : cmpCnfFuel k (scriptToCnf 0 Fin.elim0 t) (cnfMulPow (scriptToCnf d (fun i => (kids i).toExpr n) s) (cnf t)) ≠ .gt` — (6) for every script, with kids that are compiled diagrams.

Both are corollaries of the exactness of the comparator for ranks (`cmpExpr_spec`, `cmpFuel_correct`), `toExpr_spec`, `scriptToCnf_spec`, `Four.base` and `right_le_opow`. **They are proved through ordinal ranks**: they settle that (6) and (7) are true for all terms, so the enumerations of §2 could not have refuted the plan; they are not the rank-free proofs the plan needs.

## 5. Paper argument for L1 [hand]

For `u = move n p q c` and any `x` define the scans
s₃(u;x) = `cmpCnfExpr c x`; s₂(u;x) = `gt` if q > x, (`eq` if c = [] else `gt`) if q ≡ x, s₃(u;x) if q < x; s₁(u;x) = s₂(u;x) if p < x, else `gt`.

- **(E0) Unfolding.** With fuel above the weights the fuelled functions satisfy their recursion equations without fuel. For two moves: n < n′ gives s₁(u;v); n > n′ gives the swap of s₁(v;u); n = n′ gives s₂(u;v) if p < p′, the swap of s₂(v;u) if p > p′, and if p ≡ p′: s₃(u;v) if q < q′, the swap of s₃(v;u) if q > q′, `cmpCnf c c′` if q ≡ q′. Induction on the fuel. [test: 8 281 pairs; the 440 Lean values compare Lean's fuelled functions with the unfuelled port]
- **(E1) Skew-symmetry, (E2) reflexivity** of `cmpExpr` and `cmpCnf`. Induction on the sum of weights; the three branches of (E0) are mirror images. Uses that `NONote` is linearly ordered. [test]
- **(P)** s₁ ≠ gt ⇒ s₂ ≠ gt ⇒ s₃ ≠ gt, and the same with "= lt". Immediate.
- **(A) Scan lemma.** For every move u and every x: s₁(u;x) = gt ⇒ cmp u x = gt, and s₁(u;x) = eq ⇒ cmp u x ≠ lt. Read backwards: u ≤ x ⇒ s₁(u;x) ≠ gt (every component of u is below x), u < x ⇒ s₁(u;x) = lt. Corollary with (E2): parts (p < u, q ≤ u, q ≡ u only if c = [], c ≤ u).
  *Proof*, induction on wt u + wt x; x a move (against the seed the comparator answers gt). **It uses (A) at smaller measure, (E0), (E1) and nothing else: no transitivity.** [test: statement (A), and the intermediate (D)]
  1. A witness: the hypothesis gives a component y of u (p, q, or the head atom a of c) with y ≥ x; in the `gt` case y > x, or y ≡ x and y is not the last non-zero component (y = p; or y = q and c ≠ []; or y = a and the exponent of a is positive or the tail is non-empty); in the `eq` case y ≡ x and y is the last non-zero component.
  2. (A) for (x, y), backwards: the components z of x satisfy z < y, except that when x ≡ y the last non-zero component of x may be ≡ y. Measure wt x + wt y.
  3. (A) for (u, z): scanning u against z meets y, with z < y or z ≡ y. If z < y the scan is `gt`, so z < u. If z ≡ y and y is not last, the scan is `gt`, so z < u. If z ≡ y and y is last, the scan is `eq` or `gt`, so z ≤ u. Measure wt u + wt z.
  4. Hence (D): s₁(u;x) = gt ⇒ s₁(x;u) = lt, and s₁(u;x) = eq ⇒ s₁(x;u) ≠ gt.
  5. Conclusion by the branch of (E0). n < n′: cmp u x is s₁(u;x). n > n′, or n = n′ with p > p′, or p ≡ p′ with q > q′: cmp u x is the swap of a scan of x against u, which (D) and (P) give. n = n′ and p < p′: (A) for (x, p) gives p < x, so s₂(u;x) = s₁(u;x). p ≡ p′ and q < q′: (A) for (x, p) and for (x, q) give p < x and q < x, so s₃(u;x) = s₁(u;x). p ≡ p′ and q ≡ q′: (A) for (x, p) gives p < x; (A) for (x, q) excludes q > x, and excludes q ≡ x unless c′ = []; in the remaining cases the claim about `cmpCnf c c′` is read off from (A) for (x, a) backwards, which bounds the head of c′ by a (here one uses that 0 is the least `NONote`).
- **(T) Transitivity.** u ≤ v and v ≤ w give u ≤ w; strict if one premise is strict. Induction on wt u + wt v + wt w; the strict forms follow from the non-strict form at the same weight by (E1). Write key(u) = (n, p, q), ordered lexicographically (transitive by the induction hypothesis on the p's and q's).
  1. key(v) below key(u): cmp u v is the swap of a scan of v against u, so some component y of v has u ≤ y. By (A) for (v, w), y ≤ w. Induction hypothesis on (u, y, w).
  2. key(w) below key(v): some component y of w has v ≤ y. Induction hypothesis on (u, v, y) gives u ≤ y, so s₁(w;u) ≠ lt, and (A) for (w, u) gives cmp w u ≠ lt.
  3. Otherwise key(u) ≤ key(v) ≤ key(w). If key(u) is strictly below key(w): (A) for (u, v) gives s₁(u;v) ≠ gt; **(M)** (if v ≤ w then s₁(u;v) ≠ gt ⇒ s₁(u;w) ≠ gt, by the induction hypothesis on (component, v, w)) gives s₁(u;w) ≠ gt; (P) and (E0) give cmp u w ≠ gt. If the three keys are equivalent: all three comparisons are `cmpCnf` on the sums, which is the lexicographic order of lists over heads compared by `cmpOptExp`; transitive by the induction hypothesis on atoms and the linear order of `NONote`.
  [test: the total-preorder enumerations; (M); the key order]
- **Mixed chains.** `cmpCnfExpr c v = cmpCnf c [(some v, 0)]` and `cmpExpr u v = cmpCnf [(some u,0)] [(some v,0)]` (by (E0) and 0 least). So every mixed chain is a chain of `cmpCnf`. [test]
- **L1.** `before u v` is `cmpExpr ((unpack u).toExpr 0) ((unpack v).toExpr 0) = .lt`; (T) on these three expressions. Nothing about `canonical`, `standard` or legality is used.

## 6. Paper argument for L2 [hand]

Chain: `Covers u v` ⇒ `Mixed.Cover (source u) (source v)` [Lean, `cover_iff_covers`, no `Ordinal` constant in its closure] ⇒ source u ≤ source v [(b) below] ⇒ unpack u ≤ unpack v [`unpack = canonical ∘ source`, (8) and (T)] ⇒ ¬ `before v u` [(E1)].

**(b)** For legal p, q: `Four.Emb p.shape q.shape` ⇒ cmp p q ≠ gt. The induction needs all subterms of shapes, so interpret every such `Four` term as a sum at a stage n:
val_n(atom 0) = [], val_n(atom 1) = [(none,0)], val_n(atom 2) = [(some seed,0)], val_n(branch 0 x y _) = `cnfAdd` (val_n x) (val_n y), val_n(branch 1 x y _) = `cnfMulPow` (val_n x) (ord y), val_n(branch 2 x y z) = [(some (move n eₓ e_y (val_n z)), 0)] where val_n x = [(some eₓ,0)], val_n(branch 3 _ _ z) = val_{n+1} z; and ord(atom 0) = 0, ord(atom 1) = 1, ord(branch 0 x y _) = ord x + ord y, ord(branch 1 x y _) = ord x · ω^(ord y).
- **(C0)** val_n(p.shape) = [(some (p.toExpr n), 0)]; the amount subtree of a move is `scriptToCnf` of its script; an exponent subtree is `scriptToCnf 0` of its script and its ord is `cnf`. Induction on the diagram and on the script. [test]
- **(b\*)** For subterms x, y of shapes and every n: `Emb x y` ⇒ `cmpCnf` (val_n x) (val_n y) ≠ gt. Induction on the derivation of `Emb` (on the size of y), with n universally quantified. [test: all 2 673 225 pairs of subterms]
  - `atom`: (E2).
  - `match3`, label 0: `cnfAdd` monotone in both arguments on chain-sorted sums (5). Label 1: `cnfMulPow` monotone in the sum and in the exponent (6); the exponent premise is (b\*) for the two exponent subtrees, moved to `NONote` by (C3). Label 2: (Mono). Label 3: the induction hypothesis at stage n+1.
  - dives into `branch i a b c`: the induction hypothesis, then "child ≤ node", then (T). Label 0: each summand ≤ the sum (5). Label 1: a ≤ a·ω^f (6); the exponent as a sum ≤ the product, which is **obligation (6)** and needs the base live (`expand` produces the node only then). Label 2: parts, the corollary of (A). Label 3: val_n z ≤ val_{n+1} z, which is **obligation (7)**. The third child of labels 0 and 1 and the first two of label 3 are `atom 0`, and only `atom 0` embeds in it.
- **(Mono)** n ≤ n′, p ≤ p′, q ≤ q′, c ≤ c′ ⇒ move n p q c ≤ move n′ p′ q′ c′. From parts of the right side, (T) and (E0): every component of the left side is below the right side. [test, raw]
- **(7)** by induction on the diagram with n universally quantified: raise is the hypothesis at n+1; move is (Mono) with n < n+1, the hypothesis on p, q and the kids, and monotonicity of `scriptToCnf` in the kids (from (5), (6)). [test; Lean through ranks]
- **(5), (6)** list computations on chain-sorted sums using (T) and (E0); `scriptToCnf` is chain-sorted by induction on the script. **Obligation (6)**: if `cnf t` = 0 the left side is []; otherwise the product is one term whose exponent is e + `cnf t`, and the head of the left side is (none, e₁) with e₁ the leading exponent of `cnf t` (C3); `none` is below `some`, and e₁ < `cnf t` ≤ e + `cnf t`. [test; Lean through ranks] These steps use arithmetic of Cantor normal forms below ε₀: order laws, monotonicity of addition, leading exponent below the number. No well-foundedness.
- **(8)** `cmp (canonical p) p = .eq` for legal p. (8a) `tidy e ≡ e`: `collapse` replaces a term only when the comparator itself returns `eq`; congruence is (Mono) both ways. (8b) `(realize 0 e).toExpr 0 ≡ e` for printable e: needs that `Script.read` of the word written by `digits` compiles back to the same sum. **(8b) was not analysed**; in the repository it is proved through ordinal values (`digits_value`, `term_value`). [test of (8) as a whole only]

## 7. Induction and comprehension [hand; nothing here was formalized in any object theory]

Every statement of §5 and §6 is a universal statement about codes of finite terms with a primitive recursive matrix: the comparators (recursion on fuel), `toExpr`, `read`/`process`, `cnfAdd`, `cnfMulPow`, `tidy`, `realize`, `Four.check` are primitive recursive on codes of `Expr`, `Cnf`, `Script`, `Mixed` (kids as a finite sequence), notations below ε₀ in Cantor normal form.

| step | induction on | hypothesis used at | form |
|---|---|---|---|
| (E0) | fuel | fuel − 1 | Π⁰₁ |
| (E1), (E2) | wt u + wt v | components | Π⁰₁ |
| (A) | wt u + wt x | (x, component of u), (u, component of x) | Π⁰₁ |
| (T) | wt u + wt v + wt w | one term replaced by a component; the three p's, q's, atoms | Π⁰₁ |
| (5), (6), sortedness | length of the lists, script | tails, subscripts | Π⁰₁ |
| (C0), (7), (8a) | the diagram, the script | subterms, with the stage universally quantified | Π⁰₁ |
| (b\*) | size of the `Four` term y | subterms of y, all x and n | Π⁰₁ |
| forward reduction (`chain`) | j − i | — | Δ⁰₁ in the sequence |

Each induction is induction on a Π⁰₁ formula, which RCA₀ has (Σ⁰₁-induction gives Π⁰₁-induction). If terms are coded so that components have smaller codes, each hypothesis is used only at smaller codes and the induction formula can be bounded by the code; I did not check the coding in detail. **No comprehension** is used for L1 or L2: they are statements about numbers. The forward map on sequences is the identity; Δ⁰₁-comprehension enters only in the converse reduction, to form `source ∘ f` (previous round). No step uses well-foundedness of the comparator order or of ε₀.
**Where more might be needed: none found, with two parts not examined**: (8b), and the proof of `cover_iff_covers` (Lean, ordinal-free, not analysed for the induction it uses). The parser `Parse.source` and `Parse.decode` were not analysed either.

## 8. Not done

- No rank-free Lean proof of any comparator law, of L1 or of L2. §5 and §6 are arguments on paper; each bullet is marked with what was tested. Steps 1–5 of the proof of (A) and steps 1–3 of (T) were not tested individually beyond (A), (D), (M), (P is immediate) and the key order.
- (8b) and the two Lean-only links (`cover_iff_covers`, `source_legal`) are taken as given.
- No derivation in RCA₀ or PRA as a formal theory; no coding was written out; no `Primrec` certificates.
- `RoadFiniteProofOrder.lean` was not compiled, edited or imported. Read only for its statements: its scheme is an induction on the largest weight in five stages, in which the absorption step (`rightAbsorb_step`) takes transitivity as a hypothesis. Lemma (A) plays the part of its `RightAbsorb` and `SubBounds` and is proved before transitivity, by an induction of its own.

## Checks

`lake build LogicUnity.CrossRepo.RoadFiniteProofCmpFacts`: `Built LogicUnity.CrossRepo.RoadFiniteProofCmpFacts (4.3s)`, `Build completed successfully (5836 jobs).` (`build-facts.tail.log`; full log in `archive/`). `#print axioms`: `stage_step` and `exponent_below` depend on [propext, Classical.choice, Quot.sound]. No `sorry`, no `native_decide`. Logs of every enumeration: `stepA-*.log`, `enum_raw-*.log`, `stepB-9.log`, `stepC-*.log`, `stepD-9-5.log`, `stepE-7-6.log`, `stepF-6-9.log`.

---

Added 22 December 2026, 01:10 CST (fourth round). The upper bound, the reading of `cover_iff_covers` and `source_legal`, and (8b) are in [UPPER.md](UPPER.md). (8b) turned out to be a syntactic identity on hereditarily chain-sorted printable expressions; `cover_iff_covers` is the definition of `Parse.covers` unfolded.
