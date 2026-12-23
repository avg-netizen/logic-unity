# Stage 3: names that are right over all measures above W, and membership in the ultrapower

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-measure-names-2`. Continues `../measure-names/NOTE.md`. No existing module and not ROADMAP.md was changed.

**Status.** For W of rank at most the successor cardinal of #Ω, W has a name for all measures above it if at most #Ω normal measures have its rank. If more than 2^#Ω have it, any two below a common one, some measure of that rank has none. By published models both cases occur at rank zero, so the rank alone does not decide the question. **Remark (audit 22):** these models are relative consistency results, from a strong and from a supercompact cardinal. For a measure that is alone in its rank there is an exact condition.

Modules, prefix `RoadCrossRootMainMeasTwo`: `Ult`, `Rank`, `Abs`; namespace `LogicUnity.CrossRepo.MainMeas`. Official build passed, 3674 jobs (`scratch/build-summary.log`). Audit `scratch/AxTwo.lean`: 52 declarations, at most `propext`, `Classical.choice`, `Quot.sound`.

## 1. Empty, weak or missing, first

- **Everything is conditional on normal measures.** If no measure lies above W, every name is absolute for W, and the statements are empty. A measure above another needs a large cardinal hypothesis; none is proved.
- **No exact criterion for all W.** `absolute_iff_compatible` is exact but close to the definition: it says that the local choices can be made compatible. The exact condition `absolute_iff_rank` is for W alone in its rank.
- **Open between the two bounds:** more than #Ω and at most 2^#Ω measures of the rank of W. Also open: a rank above the successor cardinal of #Ω, except through `AbsRank`.
- **The set in `absolute_of_set` is sufficient.** I did not show that it is necessary, and do not expect it: with only one measure above W a name always exists.
- **Part 2 of the target mostly repeats earlier theorems**; see section 4 for what is new and what was dropped.
- No claim of novelty. Functions for ordinals below the successor cardinal are the well-known canonical functions; I give proofs for the library's rank, not a source.

## 2. Which W have a name for all measures above them [Lean]

`Absolute W w`: w represents W over every U with W ◁ U. `AbsRank W f`: over every U above W, the names of W have rank f x at almost all x. "Low" means o(W) ≤ the successor cardinal of #Ω. Ω is a well-order except in the first and last row.

| Theorem | Statement |
|---|---|
| `absolute_iff_compatible` | such a name exists iff names over the measures above W can be chosen that agree wherever two are defined |
| `absolute_rank` | necessary: `AbsRank W f` for some f, namely the ranks of the name |
| `exists_absRank` | the necessary condition holds for every W of low rank |
| `absolute_of_set` | sufficient: `AbsRank W f`, and a set A in W such that W is the only measure of its rank that contains A, among those that share an upper bound with W |
| `absolute_iff_rank` | if W is the only measure of its rank in this sense: a name exists iff some f has `AbsRank W f` |
| `absolute_of_few` | a name exists if W has low rank and at most #Ω normal measures have the rank of W |
| `no_absolute_of_rank` | if more than 2^#Ω normal measures have rank α, any two below a common one, then one of them has no such name |
| `absolute_linear` | Mitchell's order linear: every W of low rank has such a name |
| `no_absolute_high` | Mitchell's order linear, more than 2^#Ω normal measures: some W has no such name; its rank is above the successor cardinal of #Ω, and no f has `AbsRank W f` |
| `exists_set_apart` | a measure outside a family of at most #Ω measures has a set that is in none of them |

The case asked for, rank below the order type of Ω, is contained in "low". For it the rank is never an obstacle; only the number of measures of that rank is.

**Rank zero depends on the universe** [hand, from the cited theorems]. In the minimal model with a strong cardinal κ the order is linear (Apter and Cummings, Remark 1.8), so the one measure of rank zero has a name for all measures above it. In the model of their Theorem 2.10 a supercompact κ has 2^κ = κ^(++) and carries 2^(κ^(++)) normal measures of order zero. A supercompact κ is (κ+2)-strong, so by their Fact 1.4 any two normal measures lie below a common one, and `no_absolute_of_rank` applies with α = 0. The library cannot decide this case and no attempt was made.

`no_absolute_high` has its hypotheses in the first model: the order is linear and there are 2^(2^κ) normal measures (Fact 1.4) [hand].

## 3. One function for an ordinal over all normal measures [Lean]

`Canon α f`: for every normal U on Ω and every name w over U, o(value U w) ≥ α iff o(w x) ≥ f x for almost all x. The function f does not depend on U.

| Theorem | Statement |
|---|---|
| `Canon.lt_iff`, `Canon.eq_iff` | the same with > and with = |
| `Canon.sup` | from functions for α_b, b in Ω, one for the supremum of the α_b + 1, by normality |
| `canon_rank` | for a well-founded relation R on Ω: the rank of a in R has the function x ↦ rank of a when only points below x may come before others |
| `exists_canon` | every α with at most #Ω elements has a function |
| `canon_succ` | the successor cardinal of #Ω has the function x ↦ successor cardinal of the number of points below x |

The earlier `const_le_rank_iff` had constant functions and α below the order type of Ω. `canon_succ` shows that ranks below the successor cardinal are not the exact range.

## 4. What the ultrapower sees [Lean]

**New.** An element of the ultrapower by U that is a set of subsets of Ω is given by a function D, with D x a set of subsets of the points below x. A subset A of Ω belongs to it iff A cut down to the points below x is in D x for almost all x (`classOf`). This is the reading of membership used here; the ultrapower as a structure for set theory is not in the library.
- `class_normal_iff`: the class of D is a normal measure on Ω iff D x is a normal measure for almost all x. So "normal measure" means the same inside and outside.
- `mitchell_iff_mem`: W ◁ U iff W is the class of some D, with no condition on D. This is the textbook definition, W ∈ Ult(V,U); the library's definition asks for normal measures D x from the start.

**Dropped as repetition.** That the normal measures of the ultrapower at the identity are the measures below U is then `value_surjective` with `same_iff`; that they have the same order is `below_iff`; that their height is o(U) is `rankIso`. No new theorem was written for these.

## 5. Source

Read by me: A. W. Apter and J. Cummings, *Normal measures on large cardinals* (par.nsf.gov, 10431202): introduction, Fact 1.4, Remark 1.8, the start of section 2, and the statements of Theorems 1.31, 2.8 and 2.10; their long proofs were not checked.

## 6. For the roadmap

Has: "W ◁ U iff W belongs to the ultrapower (`mitchell_iff_mem`); a name of W for all measures above it exists for rank at most the successor cardinal of #Ω and at most #Ω measures of that rank (`absolute_of_few`), and fails for some W when more than 2^#Ω share a rank and any two lie below a common one (`no_absolute_of_rank`)". Lacks: "the case of more than #Ω and at most 2^#Ω measures of one rank".

## 7. Next

The row "One measure" has little left that needs only a single measure. In the gap, a first question is whether #Ω⁺ measures of one rank below a common measure can all have such names. I would expect set-theoretic hypotheses to enter, so I suggest leaving it.
