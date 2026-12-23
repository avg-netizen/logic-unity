# Stage 3: iterates of one measure that decides only the sets of a structure

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-partial-measure`. No existing module and not ROADMAP.md was changed.

**Status.** The comparison at a regular θ now holds for measures that decide only the sets of their structure, if the iterates are well-ordered. There is a structure with all the hypotheses in ZFC: the ordinals below a regular uncountable cardinal with the relations of their order and the club filter. At ω₁ no total normal measure exists, so this case was outside the earlier theorem.

Modules, all with the prefix `RoadCrossRootMainCoitPart`: `Filter`, `Structure`, `Iterate`, `Compare`, `Club`, `Gap`, `Order`, `Total`, `Examples`. Build `scratch/build-summary.log`, audit `scratch/AxP.lean`: 224 declarations, at most `propext`, `Classical.choice`, `Quot.sound`.

## 1. Wrong, empty or missing, first

- **The earlier `compare` is not a special case for every frame.** `compare_total` gives it for frames that contain the coordinates and are closed under composition and pressing down (`Closed`). The earlier theorem asks only for the identity, because a total measure decides everything. For frames without closure the earlier theorem is still needed.
- **The example is weak.** Its relations are those that respect differences of ordinals up to ω^k, for some k, with finitely many parameters. It shows that the theorems are not empty. It is not a structure of the kind J_α[U], and none of that kind is given here.
- **Well-foundedness is a hypothesis of the comparison**, as iterability is in the sources. It is proved from `Common`: countably many sets of the measure have a common point. It can fail: `linear_not_wellFounded`.
  **Remark (audit 19):** The example `linear` lies on the natural numbers and has no definable choice, and no structure on ℕ has (`no_choice_on_nat`): with `Choice` almost all points are limits (`limits_large`). So it shows that the fields of `Measured` do not give well-foundedness; whether they do together with `Choice`, as in the theorem of Łoś, is not settled by it. [Lean, `audit-19/scratch/VacPart.lean`]
- **The theorem of Łoś needs definable choice** (`Choice`). Without it the relations of the structure are still decided (`dich`), but formulas with quantifiers are not treated. The second example has no such theorem here.
- **Not proved:** that the iterate with its image measure is again a structure of this kind, and that an iterate along I + J is an iterate of an iterate. The iterate along I is built in one step by finite supports, so neither is used.
- **Not proved: the initial part.** Nothing new was done on it.

## 2. What is asked of a structure, and the sources

Read by me: V. Gitman and P. D. Welch, *Ramsey-like cardinals II*, arXiv 1104.4448v1, section 2 and Lemma 3.8. Definition 2.1: U ⊆ P(κ)^M is an M-ultrafilter if (M, ∈, U) satisfies that U is a κ-complete normal ultrafilter. Countably complete means there: every countable collection of sets in U has a nonempty intersection; the collection need not be in M, and the intersection need not be in U (footnote 3). Definition 2.4: U is weakly amenable if U ∩ A ∈ M for every A ∈ M of size κ in M. Lemma 2.8: with weak amenability the measure of the ultrapower is {[f] : {α : f(α) ∈ U} ∈ U}. The introduction quotes Kunen 1970 for: countable completeness suffices for all iterates to be well-founded. Theorem 2.10 quotes Gaifman 1974: if the iteration can be carried through all countable ordinals, it can be carried through all ordinals. Kunen, Gaifman and Kanamori were not read.

`Measured Ω` in Lean, with the condition of the source that it replaces:

| Field | Content | Source |
|---|---|---|
| `fn`, `coord`, `comp` | functions Ωⁿ → Ω with the coordinates, closed under composition | the functions in M |
| `rel`, `lt`, `compl`, `inter`, `pull` | relations with f < g, closed under Boolean operations and substitution | the sets in M |
| `tail`, `decide` | a proper filter D with the tails; every section of a relation is decided | U is an ultrafilter on P(κ)^M |
| `amen` | {s : {x : R(s,x)} ∈ D} is a relation | weak amenability, for families given by one relation |
| `press` | if f(s,x) < x for almost all x, then f(s,x) = h(s) for almost all x, with one h of the structure for all s | normality in M, and the choice of the constant in M |

This is a form for functions and relations, not for models of set theory. That a weakly amenable M-ultrafilter gives such a structure is plausible for M a model of ZFC⁻ and was not checked.

**Remark (audit 19):** Definition 2.1 asks in addition for κ-completeness, which has no field in the table. With `Choice` it follows for families given by one relation (`complete`); without `Choice` it is not claimed. [Lean, `audit-19/scratch/VacPart.lean`]

## 3. What is proved [Lean]

| Theorem | Statement | Hypotheses besides `Measured` |
|---|---|---|
| `dich` | each relation at finitely many indices is decided by the product | none |
| `below_seed` | an element below the seed i has a name with indices below i | none |
| `ext_strict`, `ext_seed` | an increasing map of index sets gives an increasing map of the iterates, seeds to seeds | none |
| `los` | a formula holds in the iterate iff it holds for almost all sample points | `Choice` |
| `ext_formula`, `const_formula` | the maps between the stages, and Ω into each stage, preserve and reflect all formulas | `Choice`; for Ω also `Constants` |
| `wellFounded` | the iterate along I is well-ordered | Ω and I well-ordered, `Common D` |
| `wellFounded_of_countable` | the iterate along I is well-ordered if those along the countable subsets of I are | none |
| `height_eq` | the iterate along θ has order type θ | iterate well-ordered; ℵ₀ < θ; fewer than θ functions |
| `large_iff_club` | a set of the iterate is large iff it contains a club of θ | the same, θ regular |
| **`compare`** | both iterates have height θ, and their measures agree on the common sets | the same for both structures |
| `iso`, `compare_total` | for a total measure the iterate is that of `RoadCrossRootMainCoitIterate`; the earlier comparison follows | frames closed as in `Closed` |

The language of `los` has a symbol for each function and each relation of the structure. `sect_general`: sets with arbitrary parameters from the iterate have names at indices, so the theorems speak about all of them.

## 4. The examples [Lean]

**With all hypotheses.** `Decided` (module `Club`): a family of relations on a regular uncountable θ, closed under Boolean operations, change of variables and projection, with sections decided by the club filter and closed under "for club many x". `Decided.measured` makes it a structure with `Choice` and `Common`: normality is Fodor's lemma, choice is the least element. `orderDecided` proves these conditions for the order. The main step (`extend`): if all differences in two finite tuples agree up to ω^(k+1), each new point on one side has a partner on the other with agreement up to ω^k. `order_compare`, `order_compare_stage`: the comparison applies, and suitable κ exist. **Remark (audit 19):** its hypothesis on common sets is met by two different structures: for any regular uncountable θ, θ' the set of limit ordinals below κ has a name in both iterates and is large in both (`common_occurs`) [Lean, `audit-19/scratch/VacPart.lean`]. `no_total_measure`: ω₁ has no normal measure on all its subsets.

**Without well-foundedness.** `linear`: the natural numbers with the cofinite filter and the functions of at most one variable that are from some point on constant, the identity, or a·x + b with a ≥ 2. All fields of `Measured` hold. The elements 2x, 2x − 1, 2x − 2, … decrease in every iterate with at least one index. `Common` fails.

`Common` is not necessary: on the natural numbers with the identity and the constants only, the iterate along I is ω + I [hand].

## 5. Next

The iterate with its image measure as a structure of the same kind (the analogue of Lemma 2.8), and the iterate along I + J as an iterate of the iterate. Then a structure with membership, for the initial part.
