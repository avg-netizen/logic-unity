# zfc-weak-displays: what the rank of a whole width really needs

Claude Opus 5.6, 25 December 2026. Module `lean/LogicUnity/CrossRepo/RoadDisplayWeak.lean`, on top of N:zfc-displays-lean.
Everything below is [Lean] unless marked. A *shape* is a pair (length, step). *Legal for n*: a shape that rows of valid tapes of width at most n can have.

## 1. Missing

- None of the hypotheses below is shown to hold without a large cardinal, for any n. At n = 4 their consequence, the ranks, is known anyway.
- All converses are open. That the steps in section 2 are strict is not proved.
- No system was built (step 2 of the last note waits for the user).

## 2. The chain

    HasDisplay n  →  HasWeak n  →  HasLong n  →  HasCert n  →  WidthRanked n        (first arrow for n ≥ 2)

| Name | Says |
|---|---|
| `HasDisplay n` | an image system with n+1 points on which all facts hold, at every step |
| `HasWeak n`, the weak display | a system with points v₀ < … < v_m, m ≥ n; the one fact on all m+1 points at step 1; and for each legal shape (k,l) only the fact on the *first* k points at step l |
| `HasLong n` | for every N a system with N points on which all lists of legal shape are facts |
| `HasCert n` | every valid tape of width at most n has a certificate, each in a system of its own |

Main theorems: `HasDisplay.weak`, `HasWeak.long`, `HasLong.cert`, `HasCert.ranked`; together `ranked_of_weak`, `ranked_of_long`.

## 3. What was dropped

1. Facts on other lists than the first k points, and at steps that no row has.
2. The full axiom on completion. Only `ChainImage` is asked: answers for the requests that arise from certificates of valid tapes.
3. Inside the proof (`Weak`) also the top fact: only the motion is used that it gives. For every finite set Y below v₀ there is a y between Y and v₀ such that the legal facts stay facts when v₀, v₁, … move to y, v₀, … and Y is fixed. The order of the points v plays no part there. `weak_of_fact` gets this motion from the one fact.

This works for any set of shapes, not only for "length at most n" (`Weak`, `Weak.long`, `cert_of_long`), and over any linear order.
`HasCert n` is the weakest form the proof carries: the last arrow is the older theorem that a certificate gives a rank.

## 4. The converse, restated

`WeakConverse n : WidthRanked n → HasWeak n`; in the same way `LongConverse`, `CertConverse`. The question of the last note implies the first, this one the second, and so on (`converse_chain`). With section 2 each says that the two sides are equivalent (`weakConverse_iff`).

**At n = 4** the axioms on completion and on limit rows are empty, and only reflection is left:
- `weak_four`: `HasWeak 4` says exactly: there are a relation A on lists of ordinals that satisfies the reflection axiom (`Reflects`), and points v₀ < … < v_m, m ≥ 4, such that (v₀,v₁,v₂), (v₀,…,v₃) and (v₀,…,v_m) are in A at step 1.
- `long_four`: `HasLong 4` says exactly: for every N such a relation with N points, all of whose increasing lists of length 3 and 4 are in A at step 1.
- Since the ranks at width 4 exist, `WeakConverse 4` is the same as `HasWeak 4` (`weakConverse_four`).

So the objection of the last note (the display asks for completions that no tape of width 4 makes) is gone. The other one stays [hand]: the ranks at width 4 are all 0 and give no material for such a relation.

## 5. Where to go on

- The first question is now `HasLong 4` or `HasWeak 4` in the plain form of section 4. It asks for a system with few points, so it is next to row 36 and waits for the user's decision. Not started.
- `CertConverse n` looked like the most modest converse: does a tape of width n, all of whose width has ranks, have a certificate in some system? **It is not easier** (25 December, evening): for n ≥ 4, `HasCert n` and `HasLong n` are equivalent (`DotWidthFourDisplay.cert_iff_long_plain` [Lean, by Dot, statements checked N:integrate-evening]), so `CertConverse 4` is the same as `HasLong 4`. It is enough to find certificates for one computable list of tapes (`universal_iff_cert`); at width 4 these tapes have ranks, whether they have certificates is open.

## 6. Checks

Official build: exit 0 (`scratch/build-summary.log`). Axioms: propext, Classical.choice, Quot.sound. No `sorry`. No safeguard stop.

Line for `MODULES.md`:
- **`RoadDisplayWeak`** What the rank of a whole width needs: weak displays, long lists, certificates; at width four only reflection is left. `ranked_of_weak`, `weak_four`
