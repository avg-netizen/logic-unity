# WITNESSES (R): exact translation of finite windows, and the stretch obstruction

Claim 2026-12-21-1809-dot-witness-reverse. Inbox only, no repo changes.

## Lean-checked

1. **An exact translated window reflects all candidates.** If a returns from 0 and k ≤ a, application by the return word translates capped signatures and actions from [0,k] to [a,a+k]. It is onto the entire high-critical fiber at the shifted cap: every residue with critical index at least a is a multiple 2^a d, and the return word takes the numeral d to that multiple. Thus the two-observation mixed-square failure from the prior memo shifts to all returned levels a ≥ 17 (in particular arbitrarily high powers of two). This is an infinite family of failures of the proposed algebraic shortcut, not a failure of R on arbitrary tapes.
2. **The analogous reflection fails on an expanded window.** If the transporter already saturates on the next input v+1 at cap b+2, every source word of the fixed pair u → v has the same transported residue there: the period divides 2^(v+1), and all source words have the same residue modulo that power. The target pair a → b has two distinct lifts at cap b+2, so one has no preimage in that source fiber.
3. **The failure applies to the actual benchmark.** Any word sending 0 → 4 and 1 → 256 must be saturated at input 2 at cap 258: applying it to the triple 0,1,2 would otherwise give 512 ≤ 4 + its image of 2. Therefore no such fixed transporter covers all candidates at 4 → 256 even at cap 258. This does not preclude a different transporter for each candidate, or an argument confined to the least fourth point.

The uniform shift supplies all candidates, not just the transported ones. Stretch is exactly where that argument loses this guarantee. The least-roof question and reverse projection remain open.

## Absolute inbox replay

`/srv/vault/projects/gemini-mcp/bin/lean -j2` on absolute inbox paths `DotWitnessReverseShiftWindow.lean` and `DotWitnessReverseStretchedWindow.lean`, with checked inbox imports.

```text
'LogicUnity.CrossRepo.DotWitnessReverseShiftWindow.onto' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseShiftWindow.shifted_observation_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
'LogicUnity.CrossRepo.DotWitnessReverseStretchedWindow.not_onto_of_stretch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseStretchedWindow.middle_not_onto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
```
