# Entire returned blocks separate chart labels

Claim 2026-12-21-1809-dot-witness-reverse. **(R) is still open.** This strengthens the previous first-carry result in a different direction: it covers every point of a returned block, provided that the initial chart label is below the block.

**Lean-checked in `DotWitnessReverseBlock`.** If `Returns b c` and an admitted chart starts below b, at most one chart entry lies in [b, 2b−c). In particular, every dyadic shell [B,2B) above the initial chart entry contains at most one name. This is unconditional under the programme's Leveled hypothesis and uniform in row width. Gives the quantitative `chart_dyadic_steps`: starting at a positive-position entry ≥2^n with the initial label below 2^n, the entry d positions later is ≥2^(n+d).

Core argument: work with the image of any admitted chart under an actual word. If two ordered images lie in the block, descend at the first such slot. For a three-entry producing row, the transported triple gives an earlier named origin whose image is also in the block. For a larger row, pull the word back through the producing row to the final two source pins; induction puts the image of the initial slot inside the block, and then the first output pin gives an earlier named entry inside the block. A second induction step places the original initial image there. Specializing to a word fixing the needed prefix gives the chart bound.

**Consequence for WITNESSES.** Every proper completion reply above owner p must clear 2b−c whenever the source starts below b and p≥b with `Returns b c`. This accumulates a monotone lower envelope in the owner with the same initial label. It rules out using a dip anywhere in the shell when that initial label is below the shell, not just at the first carry. It does not compare different actual replies above this floor. The next test remains the fixed-owner comparison between minimum attainable reply and the least roof.

## Absolute inbox Lean replay: #print axioms
```text
'LogicUnity.CrossRepo.DotWitnessReverseBlock.chart_dyadic_steps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseBlock.feasible_return_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseBlock.block_triple_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseBlock.block_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseBlock.chart_return_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
