# Stage 3: names for the measures below a normal measure

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-1237-claude-opus56-measure-names`. No existing module and not ROADMAP.md was changed.

**Status.** Two names give the same measure below U iff they agree on a set in U. Mitchell's order below U is the order of the names at almost all points, and the rank of U is the class of one function. No class has a least name in a sense that needs no choice. A name that is computed from W alone, and is right for all measures above W, does not exist in general.

Modules, prefix `RoadCrossRootMainMeas`: `Names`, `Canon`, `Rank`, `Count`; namespace `LogicUnity.CrossRepo.MainMeas`. Official build passed, 3671 jobs (`scratch/build-summary.log`). Audit `scratch/AxMeas.lean`: 88 declarations, at most `propext`, `Classical.choice`, `Quot.sound`.

## 1. Empty, weak or missing, first

- **Everything is conditional on a normal measure U.** With no measure below U, the statements on names over U are true and empty. A measure below U exists iff almost all segments carry a normal measure (known, `exists_mitchellLT_iff_concentrates_on_measurables`). These are large cardinal hypotheses; none is proved to hold.
- **The refutation of canonical names has a stronger hypothesis**: more than 2^#Ω normal measures, any two below a common one (`no_absolute_name`), or a linear order with more than 2^#Ω measures (`no_absolute_name_linear`). By Fact 1.4 of Apter and Cummings (section 5) the first holds at every (κ+2)-strong κ: there are 2^(2^κ) normal measures, and every A in V_(κ+2) is in Ult(V,U) for some normal U; take for A a code of two measures [hand, from the cited fact]. Below that, for example with few measures, absolute names may exist.
- **Between #Ω and 2^#Ω measures above W nothing is decided** about a common name.
- **`exists_order` uses choice.** It gives a well-order of the measures below every U that contains Mitchell's order, but it depends on chosen well-orders at the points.
- These are close to textbook facts. No claim of novelty is made.

## 2. When two names represent the same measure [Lean]

| Theorem | Statement |
|---|---|
| `same_iff` | for names w, v with domain in U: the measures are equal iff {x : w and v are defined at x and w x = v x} ∈ U |
| `represented_agree` | if w represents W over U, then v does iff w and v agree on a set in U |
| `predEquiv` | the measures below U correspond one to one to the classes of names |
| `set_of_family` | subsets A x of the points below x come from one set B: B cut down to x is A x for almost all x |

Ω is any linear order here. Proof: if the names differ almost everywhere, choose sets that tell them apart at each point; one set B gives almost all of them, and B tells the two measures apart.

## 3. Least and canonical names [Lean]

| Meaning of "least" or "canonical" | Answer | Theorem |
|---|---|---|
| W cut down to the points below x | never a normal measure, for any W and x, in both readings: no subset of a segment is in W, and every subset of a segment is the part of a set in W | `trace_small`, `trace_large`, `no_trace` |
| least or minimal domain | does not exist; every name has a proper restriction in its class | `smaller_domain` |
| greatest name, which extends all others in its class | exists iff no segment carries two normal measures; then U has at most one measure below it | `greatest_iff`, `pred_unique` |
| least at every point, for given well-orders of the measures on each segment | exists only in one class, that of the name with the least measure everywhere | `pointwise_least_iff` |
| least class of a set of classes, for such well-orders | exists: the measures below U are well-ordered; the order can contain Mitchell's order | `nameLT_wellOrder`, `exists_order` (Ω well-ordered) |
| one name for W over many measures above W | exists for at most #Ω of them, Ω any linear order | `common_name`, `common_name_of`, `common_name_card` |
| one name for W over all measures above W ("from W alone") | fails for some W in every directed set of more than 2^#Ω measures | `no_absolute_name`, `no_absolute_name_linear` (Ω well-ordered) |

The last row settles the question for a formula: a rule that computes a name from W, right for all U above W, would give each W an absolute name. The reason is a count. Two measures with a common upper bound have different absolute names, and there are only 2^#Ω names. So the canonical object is the class, and the class depends on U.

## 4. Order, rank, number [Lean]

`value U w` is the measure of the name w; o is the Mitchell rank; `height x` is the least ordinal above the ranks of all normal measures on the points below x.

| Theorem | Statement | Ω |
|---|---|---|
| `below_iff` | for W₁, W₂ below U with names w₁, w₂: W₁ ◁ W₂ iff w₁ x ◁ w₂ x for almost all x | linear order |
| `name_of_family` | names on the segments come from one name w: for each A, the pullbacks of A agree below almost all x | linear order |
| `rank_le_iff`, `rank_lt_iff` | o(W₁) ≤ o(W₂) iff o(w₁ x) ≤ o(w₂ x) for almost all x; the same for <. No bound on the ranks | well-order |
| `const_le_rank_iff` | for α below the order type of Ω: α ≤ o(W) iff α ≤ o(w x) for almost all x | well-order |
| `const_le_height_iff` | for such α: α ≤ o(U) iff α ≤ height x for almost all x | well-order |
| `rankIso` | the ordinals below o(U) are isomorphic to the classes modulo U of functions below `height`; o(W) goes to the class of x ↦ o(w x) | well-order |
| `exists_rank_eq` | every ordinal below o(U) is the rank of a measure below U | well-order |
| `two_pow_segment_lt` | 2^#(points below x) < #Ω | linear order |
| `card_measures_lt` | fewer than #Ω normal measures on the points below x | well-order |
| `card_names_le`, `card_pred_le` | at most 2^#Ω names, so at most 2^#Ω measures below U | well-order |
| `card_rank_le`, `rank_lt` | #o(U) ≤ 2^#Ω, so o(U) is below the successor cardinal of 2^#Ω | well-order |

`rankIso` has no bound on o(U). The earlier `rank_at_least` and `rank_exactly` read the rank from sets only below the order type of Ω; above it, functions take the place of sets. The proof of `below_iff` from right to left takes limits of ultrafilters at each point and needs no count of measures.

## 5. Sources

Read by me: A. W. Apter and J. Cummings, *Normal measures on large cardinals* (par.nsf.gov, 10431202), introduction and section 1.1 with Fact 1.4 and Remark 1.8. The introduction lists as standard: the order is well-founded of height at most (2^κ)^+; for any normal U there are at most 2^κ normal measures below it; rank zero means that U concentrates on non-measurable cardinals. Fact 1.4: for κ (κ+2)-strong the height is exactly (2^κ)^+ and there are exactly 2^(2^κ) normal measures. J. Witzany, *Any behaviour of the Mitchell ordering of normal measures is possible* (arXiv math/9312203), first page only. Seen only as search results: O. Ben-Neria, *The structure of the Mitchell order* I and II. Kanamori, Jech and Mitchell were not read. I found no source for the statement on names from W alone and searched little for one.

## 6. For the roadmap

Suggested for the column Has: "names of the measures below U: two names give the same measure iff they agree on a set in U; order and rank below U are those of the names at almost all points (`below_iff`, `rankIso`); at most 2^#Ω measures below U". Suggested for Lacks: replace "least names" by nothing, or by: "a common name of W over more than #Ω measures above it (over all of them it fails in general, `no_absolute_name`)".

## 7. Next

For which W an absolute name exists; first case: W of rank below the order type of Ω. The step from #Ω to 2^#Ω measures above W belongs to the same question.
