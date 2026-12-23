# WITNESSES (R): the uniform square replacement fails, even at just two observations

Claim 2026-12-21-1809-dot-witness-reverse. This is a follow-up to the 20:50 interchange memo, not a counterexample to reverse projection itself. Inbox only.

## Lean-checked

At table height 17, the numeral word 13 and the generator have the same critical pair 0 → 1. Their mixed product is numeral 14 and sends 1 → 4 → 16. No word with pair 0 → 1 has a square that agrees with the mixed product on inputs 1 and 4. Thus it is not enough to weaken exact mixed-product equality to equality on those two inputs, if the principle is still claimed uniformly over all caps and pairs.

The proof does not enumerate the table at height 17. Exact residue equality would force the square root below numeral 14; a height-four check leaves 13, and the row-period test rules it out. For the stronger action-only conclusion, a hypothetical square root would have orbit 0 → 1 → 4 → 16. Its column-2 action forces residue 13 mod 16, and reaching 16 forces its numeral below 65536. The existing general Four.small_period bound excludes every larger such numeral from reaching 16 in column 16; the exact action of 13 at input 4 excludes 13 itself (its image is 256 at the larger checked cap, so it saturates at 17).

## Scope and next branch

The example lies at a later cap for the pair 0 → 1, not at that pair's first fourth point. It neither establishes nor refutes the least-roof-only interchange law for 4 → 256, and it is not a valid completed tape with a dominated projection. A general proof of (R) cannot use an unrestricted mixed-to-diagonal substitution. Focus now on the least-roof restriction or a different chart-descent mechanism. For the checked source behind the 13 calculation, see the repo's RoadStem256 and Dougherty, *Critical points in an algebra of elementary embeddings, II*, §8 (https://arxiv.org/abs/math/9503204).

## Absolute inbox check

`/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/DotWitnessReverseMixedSquareFail.lean`, with checked inbox imports on LEAN_PATH.

```text
'LogicUnity.CrossRepo.DotWitnessReverseMixedSquareFail.fails_at_17' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseMixedSquareFail.no_short_orbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseMixedSquareFail.observation_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
```
