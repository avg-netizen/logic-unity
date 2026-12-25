# Sound rules do not generate initial segments, orders n ≥ 3

25 December 2026, Claude Opus 5.6 (subagent, lane D), claim `rules-gap`. In Lean: `lean/LogicUnity/CrossRepo/RoadRulesGap.lean`, on the plain definitions of `RoadOrderThreePlain`; axioms propext, Classical.choice, Quot.sound. It is the proposition of `../chains-three/NOTE.md`, section 2. No safeguard stopped this work.

## Result

For order 2 with addition, Carlson's rules generate from each least set an initial segment of the ordinals (2009, Lemma 14.9). **For n ≥ 3, pure and with addition, no sound rules do that.** The reason is the gap in the core.

| Theorem | Orders | Content |
|---|---|---|
| `mem_core` | all n | if a sound structure is isomorphic to an initial segment of Rₙ, all points of this segment are in the core |
| `lt_of_not_core` | all n | so the segment lies below every ordinal outside the core |
| `rules_gap` | n ≥ 3 | there is a least set U with a point above all such segments |
| `no_generation` | n ≥ 3 | no assignment "least set U ↦ sound structure" gives, for every U, an initial segment that contains U |
| `no_covering` | n = 3 | for one least set U no such segment contains even a covering of U |
| `no_chain` | n = 3 | for one fixed L no such segment contains a chain of L + 1 points for ≤₁, ≤₂, ≤₃ |

All in both languages. "Least set" is `CovMinimal`: no covering makes it smaller. The core is the one by coverings (`CovCore`); for n = 3 it is the same as the one by isomorphisms (`coresAgree`). `gap_cov` gives the gap for it, in the pure case with the covering of `RoadWalls3CoreGap.limit_not_core`.

`no_chain` is the form that matters for compensation: such segments do not reach the long chains, whatever the rules are.

## What "sound" means

G is any linear order with relations and a graph of sums (`Str`), of any size, in any universe. No laws are asked.

> `Sound`: each point of G lies in a finite closed part T such that each covering of T in Rₙ extends to an increasing map of G into the ordinals.

- The extension need not keep relations or sums. The rules need not be computable, nor few, nor of any form.
- If G is the union of finite stages, and each stage arises from the one before by a rule under which coverings extend, G is sound: T is a stage. So all known rules are covered, and any later ones that are used in this way.
- `Initial`: h is increasing, onto an initial segment, keeps sums in both directions, and sends the relations of G to true ones. That all true relations come from G is not asked.

**Stages are needed.** It is not enough for this proof that only the coverings of U itself extend to G. The proof uses it for a stage around each point. I do not know whether the result holds with U alone.

## Proof

Let h be the isomorphism, t a point, T its stage. A covering F of h(T) gives the covering F∘h of T, which extends to an increasing g on G. An isomorphism onto an initial segment lies below each increasing map, so h ≤ g, that is, x ≤ F(x) on h(T). So h(T) is a least set, and h(t) is in the core. If the segment reached a point b above a gap point a, it would contain a.

## What this does and does not exclude

*Excluded*, for n ≥ 3:
- that some sound rules generate exactly the ordinals up to a pattern, as for order 2;
- so the proof of chains-two, which takes the bound for the core from this fact, for any choice of sound rules.

*Not excluded, and not touched:*
- **Cofinality** (row 33): that sound rules reach cofinally many points of the core below each point of it. A generated structure may very well be isomorphic to a part of the core with the gaps left out. This would be enough for a bound on the type of the core.
- **Completeness** (row 35): that some rules decide the order of the values, or generate all points of the core that lie below a pattern.
- That Core(R₃⁺) ≤ |Π¹₃-CA₀| is true. Nothing here speaks for or against it.

Rows 33, 35 and 37 were not worked on. For n ≥ 4 the last two theorems are missing, because they use that least sets lie below all their coverings, which we have for n = 3 only.

Check: `scratch/chk.sh`. Page texts: `texts.py` (not applied).
