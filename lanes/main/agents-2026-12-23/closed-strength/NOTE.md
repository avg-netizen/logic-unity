# What the level of closed sets costs

23 December 2026, Claude lane (Opus 5.6). Grades: [Lean] is in a library module, [hand] is argued here only, [source] is cited, "recalled" means cited from memory, [open] is not known to me. No existing module and not ROADMAP.md is changed. Not audited.

N(X) is `Nor X`, the normal names over the linear order X. A pattern is a D with `Ax D`. "Good" means: for every m, if X has m elements, it has first m elements. All statements on strength are over RCA₀, for countable X given as a set, and "well-order" means: no infinite descending sequence.

## 1. Result

| Statement, for every well-order X | Strength over RCA₀ | Grade |
|---|---|---|
| Representation, uniqueness, occurrence, recovery of the shifts (these for every linear order X) | provable | [Lean] for truth, [hand] for RCA₀ |
| Each pattern with a copy has a least copy; the names compare by one program; agreement | provable | the same |
| Every nonempty set of copies of one pattern has a **minimal** element | equivalent to BΣ⁰₂ | [hand], construction in Lean (`pig`, `blk_wf`), [source] for BΣ⁰₂ |
| There is one function that maps every pattern to its least copy | equivalent to ACA₀ | [hand], construction in Lean (`least_first`, `rng_read`) |
| N(X) is a well-order | equivalent to ACA₀ | [source] + [hand], known since `names-order-type` |
| Every nonempty set of copies has a **least** element | **false**, already along ω | [Lean] `no_least` |

## 2. Weak points

1. **No proof in RCA₀ is formalized.** Lean proves the statements with a regular uncountable cardinal and a filter in the background. The step "provable in RCA₀" is by hand, and for the cores of section 4 I name the inductions but do not write the proofs out. This is the weakest point.
2. The equivalences with BΣ⁰₂ and ACA₀ are also [hand]. In Lean both sides are true, so Lean can only certify the constructions, not the implications.
3. The guess "the only strong statement is that N(X) is a well-order" is nearly right. Two more statements have strength, but **neither is a part of the level as defined**: the level asks for a least copy for each pattern, not for one function, and never speaks of arbitrary sets of copies.
4. The ACA₀ in the row on one function comes from how X is given, not from sums or marks. Finding the first ω elements of an arbitrary X costs the same. For X = ω with its usual order the function is primitive recursive (`nmC`).
5. The new theorems in Lean for all linear orders are proved from the old ones for finite orders. They do not make the old modules shorter.
6. I claim nothing below RCA₀. Elementary arithmetic plus Δ⁰₁-comprehension looks enough for the cores, but I did not check it [open].
7. Reverse mathematics only; nothing on large cardinals or consistency strength.

## 3. Question 1: the level over N(X) alone

The statements below mention names, finite lists and X, and neither θ nor a filter (`fsN`, `ClN`, `CopN`, `LeaN`, `Nor.map`).

| Part | Holds for | Theorem | Counterexample outside |
|---|---|---|---|
| Finite closed sets = copies of the patterns | every linear order | `rep_nor` | none |
| One pattern for each closed set; same pattern iff isomorphic | every linear order | `uniq_nor`, `iso_nor` | none |
| D has a copy iff X has at least `sdN D` elements | every linear order | `occ_nor` | none |
| Recovery: maps that keep copies are the shifts | every pair of linear orders | `rec_nor` | none |
| Least copies of all patterns with a copy | exactly the good orders | `least_nor` | ℤ (`int_not_good`) |
| Comparison of least copies by one program | the good orders; elsewhere some least copies are missing | `cmp_nor_good`, `cmpT_primrec` | ℤ |
| Agreement of two orders | any two good orders | `agree_nor` | ℤ |
| Sets of copies have minimal elements | exactly the well-orders | `minimal_nor` | ω + ω* |
| N(X) is a well-order | exactly the well-orders | `wo_nor` | ω + ω* |

- Good means finite or beginning with ω (`good_iff`). ω + ω* is good and not a well-order (`good_not_wf`). So **no part of the level needs a well-order**; well-orders are only a convenient class of good orders.
- The reason is `le_all`: a copy is determined by its seeds and marks, in an increasing way. So the least copy is the one with the first seeds and the smallest marks (`rx_least`), and no minimum over N(X) is taken.
- Patterns without seeds have a least copy along every X, by the same argument [hand].

## 4. Question 2: upper bounds

**The cores** are in `RoadCrossRootMainBenchStrCore`. Each says that a primitive recursive check succeeds for all finite lists. No X occurs.

| Core | Content | Induction used by a direct proof [hand] |
|---|---|---|
| `core_cmp` | comparison is a linear order of the names | on the length of the lists |
| `core_cov` | the closure of a list satisfies `Ax` and contains the list | on the length of a name; then finitely many cases for each condition |
| `core_real` | D is the pattern of its own names | on the places of D, as in `rx_main` |
| `core_rec` | the names follow a recursion on the places | none beyond the recursion |
| `core_mono`, `core_seed` | seeds and marks determine a copy, in an increasing way | on the places of D |
| `core_least` | the names are the least ones | from `core_mono`; on the places for the marks (`nu_low`) |
| `core_ren` | renaming the seeds keeps the pattern | on the length of the lists |

All these inductions are for primitive recursive statements, so Σ⁰₁-induction is more than enough. The facts about sums and products that they need are the usual ones for Cantor normal forms: a name is a normal form, the sum is ordinal addition, the product with a mark raises the first exponent.

**From the cores to a given X** [hand]. A finite tuple of names has finitely many seeds. Number them in the order of X and apply `core_ren`. This gives representation, uniqueness, occurrence, and recovery: σ is read off from g at the seeds, and `core_mono` in both directions gives the rest.

**Least copies in RCA₀** [hand]. By `rx_least` it is enough that X has first m elements, for a given m. List X as x₀, x₁, … and let aₙ be the m-th smallest of the first n elements. The sequence aₙ does not increase. If it dropped again after every stage, a search would give an infinite descending sequence in X. So it is constant from some stage on. After that no new element lies below it, and the m elements up to it are the first ones. This works inside RCA₀ for every m, also for nonstandard m.

**Where the Lean proofs use more than needed**

| Place | What it uses | What is enough |
|---|---|---|
| `below_min`, `least_cp` | a minimum in N(X), which is WO(N(X)) | first seeds (`least_good`) |
| `minY_iff` | the well-order of N(ω) | the recursion `core_rec` |
| `exists_first`, in `clos_uniform` | one sequence of first elements, which is ACA₀ (section 5) | first m elements for each m |
| `good_wf` | a minimal m-tuple of X | the stage argument above |
| `cp_of_copy`, `cp_typ`, `in_hull`, `iso_iff` | X a well-order | finite support (`pull_tuple`) |
| all cores | regular uncountable θ, a filter | inductions on lists |

## 5. Question 3: lower bounds

**From the parts of the level nothing beyond RCA₀ follows**, since RCA₀ proves them (section 4, [hand]). The two proposed statements:

**"Every pattern with a copy along X has a least copy, for every well-order X."** Provable in RCA₀, as above. The version with **one function** for all patterns is equivalent to ACA₀.
- *From the function to ACA₀.* `least_first` gives a pattern for each m whose least copy shows the first m elements of X. So the function gives the sequence of the first elements of every infinite X. Let f be injective, and let `Rng f` consist of (n, 0) for all n and (n, s+1) when f(s) = n, in lexicographic order. RCA₀ proves that this set exists and is a well-order. In the sequence of its first elements, n is a value of f iff the element after (n, 0) has first part n (`rng_read`). So the range of f exists, and that is ACA₀ (Friedman, Simpson's book, recalled).
- *Back.* With ACA₀ the first m elements are found uniformly in m.

**"Every nonempty set of copies has a least one."** False: over ω the copies with seeds (0,3) and (1,2) of one pattern have no least one (`no_least`). With **minimal** in place of least it is true for well-orders. It is not the well-ordering of N(X) again, but much weaker: equivalent to BΣ⁰₂.
- *Reformulation.* Over RCA₀ it says that no pattern has an infinite descending sequence of copies along a well-order: from a set without minimal element one searches a sequence; from a sequence one takes a part with increasing codes, whose members form a set.
- *Upper bound.* Let (cₙ) descend. For each place of a seed or a mark the value is constant from some stage on, since X and ℕ have no descending sequences. By BΣ⁰₂ there is a common stage. After it all copies are equal, by `core_mono`. For one fixed pattern, that is a standard number of places, RCA₀ is enough.
- *Lower bound.* Let c : ℕ → m use every colour only finitely often. `Blk c` is the sum over i < m of the numbers of colour i, larger ones first, with one element on top. A descending sequence in it stays in one block from some point on, and then shows infinitely many numbers of that colour. So it is a well-order (`blk_wf` is the same fact in Lean). The m-tuples "last number of colour i before n" descend at every step (`pgt_desc`), and give a descending sequence of copies (`pig`). So the statement implies that every colouring of ℕ with finitely many colours has an infinite class. That is equivalent to BΣ⁰₂ over RCA₀: Hirst, thesis 1987, Theorem 6.4, as quoted in the local texts `2026-the-first-order-part-of-the-ordered-variable-word-theorem` (line 63) and `2026-some-ramsey-like-statements` (line 1789).

**Why sets of points are stronger than sets of copies.** One point with no conditions is a pattern of the label level, and its copies are all points. For it the statement is the well-ordering of N(X), so ACA₀. A closed copy carries all its seeds, and pointwise comparison then sees only finitely many elements of X.

**N(X) itself.** WO(X → N(X)) is equivalent to ACA₀, by `Nor.iso` and the theorem on X → ω^X (Girard; Hirst 1994, quoted in the note `names-order-type`). Even N(∅), of type ω^(ω^ω), is not provably a well-order in RCA₀ (recalled).

## 6. Question 4: for a reader

The level of closed sets gives finite descriptions of all finite closed sets of names, a check of which descriptions are right, a least realization with computable names, and a proof that the shifts are the only maps that respect the descriptions. All this is finite combinatorics of Cantor normal forms. It holds along every linear order, except that least realizations need an order whose first elements exist. It costs no more than RCA₀. Strength appears only when one asks for something infinite at once: one function that realizes all descriptions along an arbitrary well-order (ACA₀), minimal elements in arbitrary sets of realizations (BΣ⁰₂), or that the whole order of names is a well-order (ACA₀).

**Is "strength bounds from both sides, for the theorems and not only for the names" settled for `clos`?** Yes at the level of proofs by hand: each statement has an upper bound, and each statement above RCA₀ has a matching lower bound. No if formal proofs in RCA₀ are required. "Use in a proof" is a separate requirement and is untouched; this result makes it harder, since the theorems of the level are weak.

## 7. Modules

| Module | Content |
|---|---|
| `RoadCrossRootMainMeasStrCopy` | copies along any linear order; `le_all`, `rx_least`, `good_iff`, `least_iff`, `least_ini`, `rec_lin` |
| `RoadCrossRootMainMeasStrName` | the restatement over `Nor X` |
| `RoadCrossRootMainMeasStrSeq` | `tup_pat`, `Blk`, `pig` |
| `RoadCrossRootMainMeasStrVal` | `Rng`, `rng_read`, `least_first` |
| `RoadCrossRootMainBenchStrCore` | the arithmetical cores |
| `RoadCrossRootMainBenchStrTab` | `every_order`, `good_order`, `well_order`, the counterexamples |

171 declarations, only the three standard axioms, no clash with the other benchmark modules (`scratch/Ax.log`). Official builds with exit 0: `scratch/build-summary-1.log` to `-4.log`.

## 8. Open

- Write out the cores as proofs in RCA₀, or check them in a weaker base theory.
- Is there a natural statement about closed sets, not about sets of copies or whole functions, with strength above RCA₀? I found none.

## 9. Proposed text for ROADMAP.md

> **Strength of the level of closed sets** (`closed-strength`). Over N(X) alone, without θ: representation, uniqueness, occurrence and recovery hold for every linear order X; least copies exist exactly for good orders (finite or beginning with ω); only the well-ordering of N(X) and minimal elements of sets of copies need a well-order [Lean]. All parts of the level are provable in RCA₀ [hand; arithmetical cores in Lean]. Beyond the level: one function to all least copies is equivalent to ACA₀, minimal elements of sets of copies to BΣ⁰₂, WO(N(X)) for all well-orders X to ACA₀ [hand, constructions in Lean]. So the bounds from both sides are known for `clos`, by hand; formal proofs in RCA₀ are missing.
