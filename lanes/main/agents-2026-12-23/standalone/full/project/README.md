# Patterns of resemblance and Bashicu matrices, in Lean 4: the complete version

The five theorems with every part of their statements. There is a smaller version (129 files) that leaves out one theorem and three parts of two others; **read that one first**. Its README explains the notions, and its four statement files are the same as here, apart from a remark at the head of two of them.
This version has 793 files and about 165,000 lines; apart from mathlib nothing else is used. **No outside reader has checked it so far.** Lean checks the proofs, not whether the statements say what the literature means.

## What is proved

| Theorem | Statement, in `LogicUnity/CrossRepo/` | Proof, in the same directory |
|---|---|---|
| `LogicUnity.OrderThree.orderThree` | `RoadOrderThreePlain` | `RoadOrderThreePlainProof` |
| `LogicUnity.Strength.strength` | `RoadStrengthPlain` | `RoadStrengthPlainProof` |
| `LogicUnity.Romega.romega` | `RoadRomegaPlain` | `RoadRomegaPlainProof` |
| `LogicUnity.CoreTwo.coreTwo` | `RoadCoreTwoPlain` | `RoadCoreTwoPlainProof` |
| `LogicUnity.CompensOne.compensOne` | `RoadCompensOnePlain` | `RoadCompensOnePlainProof` |

Also `LogicUnity.CoreTwo.points_wf` in `RoadCoreTwoPlainCount`: the points that one fixed program makes from a chain of k points are well-ordered.

What the smaller version does not prove:

- `TwoRows`, in `strength`: the standard Bashicu matrices with at most two rows have order type 1^∞, Wilken's ordinal.
- `WallsEnumerated`, in `orderThree`: the hard walls of R₃ can be enumerated in one way only, and there are more than Γ₀ of them.
- `WallLaw`, in `orderThree`: a law for the wall with number i, for every i > 0 that is not strongly critical; it is explicit below Γ₀. For strongly critical i there is no law here.
- `compensOne`: the core of order 1 with addition is the set of all ordinals below 1^∞, and 1^∞ is the least ordinal that is ≤₁ every later one. The core of order 2 without addition has the same order type, so the two cores are isomorphic as orders (the case n = 1 of Carlson's compensation conjecture).

## Build and check

    lake exe cache get     # compiled mathlib; without it mathlib is compiled too, which takes long
    lake build

Then `#print axioms` for the theorems above, after `import` of the files with the proofs; it should name `propext`, `Classical.choice` and `Quot.sound` only.

## How the files were made, and by whom

By the same script as the smaller version: declarations unchanged and under their old names, a new head for each cut file, the five statement files whole. `Origin:` in a head names one of four private repositories. All files were written by language models:

| Author | Files |
|---|---|
| Dot | 150 |
| AI systems, by the README of `alexander-open-problems-results` | 125 |
| Claude Opus 5.6 | 106 |
| Claude and GPT Sol (`logic-lineages`) | 73 |
| Codex | 70 |
| Claude Fable 5.2 | 58 |
| Claude Opus 5.5 | 54 |
| Gemini Web | 37 |
| Astra 6.3 medium | 1: `Wilken2021MuNormal` |
| GPT-6.3 Astra in Codex | 1: `LevelCore` |
| no record | 103 |
| no record (`logic-lineages-papers`) | 15 |

The names come from the notes, commits and logs of the repositories. For some files the name is that of the first note that presents the file. "No record" means that none of these names an author.

## Licence

None has been chosen yet.
