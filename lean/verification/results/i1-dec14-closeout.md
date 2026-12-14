# December 14 afternoon I-1 closeout audit

The pinned Lean 4.32.0-rc1 toolchain checked the combined
dependency closure for `Dec14ReflectionHandoffAudit`,
`Dec14AfternoonAudit`, and `Dec14CloseoutAudit`: 809/809
project modules built or reused, 51 external dependencies
available, no failed or blocked module. Changed-source and
newer-dependency outputs were rebuilt; matching artifacts
were reused. This is a targeted dependency closure, not
an assertion about every repository target or GitHub CI.

| Driver | Axiom prints | SHA-256 of output |
|---|---:|---|
| Dec14ReflectionHandoffAudit | 259 | 2ffbf48f3fb49499d5e03736686af433466d55ec6db4b2e0634d768a20eb4784 |
| Dec14AfternoonAudit | 29 | 813afa2bd62765369ae38acdd9f3068bf33f7e6e4d6b2ceb3a14058103e0cb72 |
| Dec14CloseoutAudit | 45 | 2e6d59924044b41c093e1a33c85af9c3f2172cea0e48ac3d49a5d2759479e6cc |

The 333 declaration checks (counted across drivers) print
only subsets of propext, Classical.choice and Quot.sound,
with no sorryAx or native-decision axiom. The central
handoff output is byte-identical to its earlier replay.
These checks do not formalize the linked paper arguments
for virtual height, the pure and arithmetic wave
classifications, or the chart interpretation of block
coverings.
