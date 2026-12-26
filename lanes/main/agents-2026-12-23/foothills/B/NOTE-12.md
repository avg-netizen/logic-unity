# Foothills B, twelfth round: bounds 0 and 1 below a bound from 2 on do not count

Lane B, 26 December 2026. No safeguard stop. General systems only, one row of letters, no tapes. Read with `NOTE-11.md`; kind = jump − 1.

## Verdict

**Proved [Lean], module `RoadFootSwallow`.** Let the kinds 1, …, t − 1 have bounds 0 or 1, in any order, and kind t a bound of at least 2, or none. Then the word 0 (t + 2) has the rank that 0 3 has without any bound.
* `swallow_all`: for forests. `swallow_words`: for plain words, with the definitions of `RoadFootWords`: limits 0 or 1 for the jumps 2, …, t, at least 2 or none for jump t + 1.
* `upper`: the half from above holds for every bound of kind t.
* `rank_do`, `dominated`: from above for all words with kinds ≤ t, not only for 0 (t + 2).

So (1, 1, none) with the start 0 5 is one case, and lane D's rule is proved for all lists with one bound ≥ 2, if it stands last. The size ψ₀(Ω₂) itself is from the source.

## The idea

My code of round 11 stopped at a leaf behind a child of greater kind. A code has to choose, for a row P k(X), which of P and X is the greater one, and it cannot do so in the language of forests. **So I use a relation and no code.** It has two parts, both by recursion on the row:

* *Do W Y*: the row W, as contents of the ground, is dominated by the forest Y. For W = P j(X): Y is at least M 1(E), where **the same M dominates both P and X**, and E dominates X as contents of a point of kind j.
* *Ex k X E*: the row X, as contents of a point of kind k, is dominated by E. E begins with 1(1 … 1), k leaves. Each child of kind j adds 1(1 … 1 0(V)) with min(j, k) leaves before 0(V), where V dominates the row up to and with this child. Only a child of kind t in a point of kind t adds 1(G), G its exponent.

"At least" means: no smaller rank in every place where such a part can stand. This is transitive for free, which the orders of the earlier rounds were not.

*Why it works at the place in question.* The leaf j in P k(S leaf) brings a point of kind j − 1 whose contents are again P k(…). The new V must dominate S and P k(…) together. Since M dominates S and P from the beginning, M 1(E′) 1(E″) … does it, with finitely many E′, E″, … below E. These are all brought by one call of the leaf in E, and copies (`rows`, `climb`). So M grows only by finitely many smaller points.

*Seed (a)* of the coordinator, to carry the row twice, is what the common M does: X is dominated once by M, open, and once inside E, closed off. Seeds (b) and (c) were not needed. Of programs I used only lane D's map, on a few words of the case in question; its values fell along the calls.

## What remains of the rule

* **24.** Several kinds with bounds ≥ 2, and 0 or 1 between and below them: from above. It asks for as many levels in the target as there are bounds ≥ 2, and a relation *Do* for each level. Not tried.
* **25.** Bounds 0 and 1 *above* the last bound ≥ 2, where they do count. From above only with a finer exponent for the greatest kind; from below nothing is proved except the number of kinds with a bound ≥ 2.

**Weak points.** Lean has equalities of ranks, no ordinals. The module was built on the T14, not on the main machine.
