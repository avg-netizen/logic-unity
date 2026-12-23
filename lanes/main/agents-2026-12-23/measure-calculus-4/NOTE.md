# Patterns with sums and the maps x ↦ x·ω^(ω^j): closed patterns have least copies

Agent: Claude (Opus 5.6), subagent, 23 December 2026. Modules `RoadCrossRootMainMeasExp{Ind,Min,Pow,Press,Low,Agree,Prog,Clo,Comp}.lean`, namespace `MainMeasExp`.

**Status.** The third way of audit 26 works. A pattern that is closed under sums and decides the order of its indecomposable points has a least copy along every well-order that carries a copy, also with the facts x·ω^(ω^j) = y. The least copy has the same names along all these orders, and is a primitive recursive function of the pattern. Every copy of any pattern is part of a copy of a closed pattern that contains it. For the full language all infinite orders carry the same patterns, and occurrence and the finite list of minimal copies are primitive recursive.

## 1. Wrong, weak or missing, first

- **The least copy is not the pointwise minimum.** For c = a + b the copies (ω^5, 1, ω^5 + 1) and (ω^3, ω^2, ω^3 + ω^2) have the pointwise minimum (ω^3, 1, ω^3 + ω^2), which is no copy (evaluated in `SanityExp.lean`). The minimum must be taken on the indecomposable points, and the sums formed afterwards. With this change the argument of the audit is right.
- **Closed under sums alone is not enough.** The order of the indecomposable points must be decided (`order_needed`: p < a + b with p, a, b indecomposable, p ≠ 1). Other facts may stay open; "all facts are fixed" is more than is needed.
- **A given pattern still has no least copy in general.** It lies in closed patterns, but these are not unique, and different copies can need different ones. `three_no_least` stays.
- **Two uses of "closed".** A closed point (`Ft.closed`) is 0, 1 or a seed; a closed pattern (`Full`) is one whose points are decomposed. As audit 29 proposes, a text that uses both should say "decomposed pattern".
- **Changed after audit 29 read `Min` (f234531):** `Full` asks for the order of two *different* indecomposable points only. Before, it also asked for the trivial fact that x a < x a is false. The theorems keep their form, the hypothesis is weaker. The module now also has "every pattern lies in a closed one" (`in_closed`), which the audit missed there.
- **The programs are not practical.** They search a finite set of names whose size grows very fast with the number n of points and the bound N on j. `leastOf` was not run; the examples use small candidate lists chosen by hand.
- **Comparison goes through the least copies.** No rule is given that compares two closed patterns directly, by embeddings. A point has many patterns, and no normal form of a pattern is chosen.
- **Finite orders.** A copy along every order with at least rb n = 2(n² + n³ + n) elements is proved (`alk_orders`). That n elements suffice, as in `same_patterns` without the maps, is only argued by hand (section 6). `occFin_iff` decides the matter for each finite order.
- **No finite pattern covers all j.** See section 2.
- `least_names` for J asks for an enumeration of the first elements of J; it exists for every nonempty well-order (`exists_first`). The empty order is covered by `least_full`.
- No hypothesis needs a large cardinal: θ is any regular uncountable cardinal, with the club filter. One normal filter only; no membership, no statement on strength.

## 2. What a pattern is

n points and a finite list of signed facts (`Fx n`): x a < x b; x a + x b = x c; x a closed; x a = 1; x a indecomposable (`Ind`: not 0, and smaller points have smaller sums); x a·ω^(ω^j) = x b.

**j is a fixed number written in the fact, not a variable.** Reasons: `recover_plus` uses each map for itself; with j as part of the code the programs treat all j uniformly, j is an input; and "y = x·ω^(ω^j) for some j" is a weaker fact that does not recover the exponents.

**What this means for `recover_plus`**: a map between iterates is a shift iff it keeps the true facts of all finite tuples (`recover_facts`). The family of all finite patterns covers all j, but one pattern has only finitely many, and no bound N is enough for the whole iterate: for each N there is a map that is no shift and keeps all facts with j < N, true and false (`bounded_facts`). For one tuple finitely many j are enough, namely those that occur in the exponents (`rigid`).

**Closed** (`Full P`): every point is 0, or indecomposable, or a sum of two such points, by true facts of P (`Built`), and for any two different points marked as indecomposable P has a fact about their order.

## 3. Closed patterns [Lean]

| Theorem | Content |
|---|---|
| `ind_iff` | the indecomposable points are those with a name of one term |
| `sum_lt`, `sum_eq` | sums of indecomposable points compare as the order of the summands says, also between different iterates |
| `meet` | two copies of a closed pattern have a copy below both: the minimum on the indecomposable points, then the sums |
| `least_full`, `least_nat`, `least_unique` | a least copy exists along every well-order that carries a copy, and is unique |
| `least_names`, `least_agree`, `exists_first` | the least copy has the same names along all well-orders, with the k-th element for the seed k |
| `order_needed`, `mul_order_needed` | without the order of the indecomposable points this fails; also for x·ω ≠ y alone |
| `least_mul` | without sums, with the maps: a least copy exists if the order is decided where a fact about a map occurs |
| `in_closed` | every copy of a pattern, along every order, is part of a copy of a closed pattern that contains the pattern; no new j are used, so patterns of order and sums stay in that language |
| `closings_spec`, `closings_primrec` | for each pattern a finite, computable list of closed patterns; below each copy along ω lies the restriction of the least copy of one of them |
| `clo_primrec`, `tyN_eq`, `tyN_full` | the closure of a tuple of names, and the pattern of all its facts, are primitive recursive |
| `isFull_iff`, `isFull_primrec` | whether a pattern is closed is primitive recursive |
| `leastOf_iff`, `leastOf_full`, `leastOf_primrec` | the program for the least copy |
| `cmpName_iff`, `cmpName_primrec` | the comparison of names, a name being a pattern and one of its points |

**What order and sums alone reach.** In a least copy of a pattern without the maps all exponents are j or seed + j with a number j (`least_places`); ω^ω is in none of them (`no_reach`). With the maps every point is reached whose seeds are the first ones (`reach`), and the other points come from these by shifts.

**Closed also under exponents.** `clo` adds to a tuple all end pieces of the names and all terms with shorter exponents. With j up to the powers that occur its pattern is rigid: its copies along J are exactly given by an increasing choice of seeds in J (`rigid`; that shifts give copies is `ext_alk`). If the seeds are the first ones, the closure is its own least copy (`closure_least`). For leastness alone this second closure is not needed.

## 4. The full language [Lean]

| Theorem | Content |
|---|---|
| `alk_orders`, `alk_infinite` | an n-tuple has a copy with the same facts, for all j at once, along every order with at least rb n elements; so all infinite orders carry the same patterns, for all θ |
| `low_pow` | finitely many exponents below ω^ω can be lowered to bounded ones that keep order, 0 and all sums δ + ω^j = δ' with j < N |
| `lower`, `lower_nat` | a copy with bounded names below each tuple, for j < N |
| `occ_iff`, `occ_infinite`, `occ_primrec` | occurrence along ω, equivalently along each infinite order, is primitive recursive |
| `occFin_iff`, `occFin_primrec` | the same along an order with m elements |
| `minimal_finite'`, `minCop_iff`, `minCop_primrec` | along ω finitely many minimal copies, one below each copy, as a primitive recursive list |

That the list is finite is no surprise: [hand] in a finite power of a well-order every set has finitely many minimal elements, with one below each element. The content is the bound, which makes the list computable.

A least copy fails in general, already without the maps (`three_no_least` of `measure-calculus-3`), and exists for closed patterns.

The case of one map (j = 0) was not needed as a first step.

## 5. How the proof goes

1. *Meet.* All copies of a closed pattern write a point as the same sum of indecomposable points. So all facts of order and sums follow from the order of the indecomposable points, which is kept by the minimum. "Closed", "= 1" and "indecomposable" hold only of 0 or of single summands, and the minimum of two points is one of them.
2. *The maps.* f(x) = x·ω^(ω^j) of a sum is f of its largest summand. f is monotone, and constant from u up to f(u) (`mul_catch`). Hence, if two pairs have the same order, a fact f(u) = v, true or false, is kept by the minimum (`mul_min`). This is why no closure under exponents is needed.
3. *Low copies.* A tuple is a table, as in `measure-calculus-3`. The fact f(x) = y looks only at the first row of x and the one row of y, and the thinning keeps both (`thin_head`). The exponents are a tuple of ordinals below ω^ω, so they have a table of their own. The numbers ω^j, j < N, are added as columns; they fix the rows below N, and the rows above are thinned and moved down (`low_pow`).
4. *Agreement.* A copy along J is lowered to ω; there the least copy lies below it, so it uses no more seeds, and its names can be read in J.

## 6. By hand only

- *n elements suffice for n points.* Only a closed point needs its seed. Another block of exponents seed + δ can be put on top of the block before it as ω^K·2m + δ, with K above all powers that occur; no sum δ + ω^j = δ' then appears or is lost, for any j.
- *Order and sums reach every exponent seed + j whose smaller exponents of the same kind are points of the pattern.*

## 7. Evaluated examples

`scratch/SanityExp.lean`: products of names; the closure of seed 0·ω^ω + 1; the closure of seed 0 is closed, the pattern of `order_needed` is not; among names with exponents up to 2 its minimal copies are (ω, 1, ω^2) and (ω, ω, 1), as proved; the pointwise minimum of section 1; for a < b indecomposable, different from 1, with a·ω ≠ b the least copy is (ω, ω^3) among exponents up to 5.

## 8. Kernel check

Official build: 3694 jobs, EXIT 0 (`scratch/build-summary-{1,2,3}.log`). Audit `scratch/AxExp.lean`: 365 declarations, at most `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.

`leanchecker` through `tools/bigrun.sh`: all nine modules exit 0, peak 2621 MB (`scratch/kernel.log`). `Comp` was changed after that run (`bounded_facts` made stronger), built again and checked again: exit 0, peak 1944 MB (`scratch/kernel2.log`).

## 9. For the roadmap

- Row "One measure", Has: "patterns closed under sums, with the order of the indecomposable points decided, have a least copy along every well-order, with the same names along all of them, also with the facts x·ω^(ω^j) = y (`least_full`, `least_names`); least copy and comparison of names are primitive recursive (`leastOf_iff`, `cmpName_iff`); every pattern lies in a closed one (`in_closed`) [Lean]".
- Same row: "in the full language all infinite orders carry the same patterns; occurrence and minimal copies are primitive recursive (`alk_infinite`, `occ_iff`, `minCop_iff`) [Lean]".
- Same row: "copies of a pattern that is closed also under exponents are exactly the shifts (`rigid`)".
- Replace "leastness refuted for patterns with sums" by "fails for patterns that are not closed (`three_no_least`), holds for closed ones". The sentence in section 9 of `measure-calculus-3/NOTE.md` is corrected.
- Lacks: "a direct comparison of closed patterns, a normal form for them; moving maps together with sums; a structure with membership".

## 10. Next

A direct calculus on closed patterns: a comparison of two of them by embeddings instead of the search for least copies, and one normal pattern for each point (the smallest closure that has it as a point). For order and sums alone the least copy goes up through the exponents and takes the next possible one of its kind each time (`greedy`), so a short program without a search should exist there. With the maps the next exponent has to respect the facts δ + ω^j = δ'; the question is whether this can still be done from below without going back.
