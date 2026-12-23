# WITNESSES (R): exact localization to one requested input

Active claim 2026-12-21-1809-dot-witness-reverse. Inbox only, no repository changes.

## Lean-checked, general valid tapes

- A sorted completion is the sequence of its singleton insertions into the successive odd faces: the previous even faces stay in place, and composition of the tail shifts agrees literally with the one-shot shift. Every partial prefix is valid, and projecting its admitted charts to the previous tape preserves admission.
- At an arbitrary permitted partial cut every minimal old chart has at least one minimal lift. This uses an actual realizing row word, followed by minimization, not an arbitrary invented reply.
- **Exact obstruction:** a full (R) failure is equivalent to failure at one singleton insertion along that completion's actual sorted request chain, with the additional condition that its witness still projects to a nonminimal chart of the original tape. For a given full counterexample one can choose this bad singleton by following its actual projected charts backwards, without replacing its original chart. Conversely a counterexample at such a singleton lifts through the rest of the chain to a minimal full completion with the same bad original projection.
- A singleton *within* a partial prefix is not generally an ordinary full completion with one request. Also, bad projection solely in already inserted coordinates does not by itself imply a failure on the original tape. The extra condition cannot be dropped from the exact test.

## Lean-checked geometric filter

The earlier exact-translation row reversal cannot be repaired merely by choosing a non-dyadic owner b. Let L=2^n divide b but not 2L, with the initial chart label below L. If the old chart contains b followed by b+y and contains source labels y<u, the chart's returned-block spacing forces y≥L and u≥2L. For a chosen word sending 0 to b and with a visible image at u, the aligned-triple law then forces image(u)≥b+u+L. Thus zero slack, and any slack below a whole L, is impossible on this geometry. This rules out the proposed forcing mechanism, not all possible reverse failures.

## Remaining problem

Find or exclude a genuine singleton escape on a valid prefix with a nonminimal original projection. At the locked middle face this remains the least-roof comparison in the 21:35 memo. Neither the bounded chart geometry nor the singleton reduction decides it.

## Absolute inbox replays

```text
'LogicUnity.CrossRepo.DotWitnessReverseAtomicRaw.block_snoc' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseAtomicRaw.splice_snoc' depends on axioms: [propext, Quot.sound]
ABSOLUTE_CHECK_OK
'LogicUnity.CrossRepo.DotWitnessReversePartialCut.cut_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReversePartialCut.cut_projected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
'LogicUnity.CrossRepo.DotWitnessReversePartialSnoc.cut_prefix' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReversePartialSnoc.next_atomic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
'LogicUnity.CrossRepo.DotWitnessReverseAtomicVerdict.local_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseAtomicVerdict.project_snoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseAtomicVerdict.along_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseAtomicVerdict.failure_localizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
'LogicUnity.CrossRepo.DotWitnessReversePartialOnto.lift_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReversePartialOnto.cut_front_onto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
'LogicUnity.CrossRepo.DotWitnessReverseAtomicExact.extend_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseAtomicExact.full_failure_iff_atomic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
'LogicUnity.CrossRepo.DotWitnessReverseSlackBarrier.forced_slack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
```
