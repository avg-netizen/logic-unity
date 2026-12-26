# Four theorems on patterns of resemblance and Bashicu matrices, in Lean 4

An extract of a larger private development: the definitions, the statements and exactly what their proofs need. 129 files, about 32,000 lines; apart from mathlib nothing else is used.
**No outside reader has checked this so far**, neither the statements nor whether they say what the literature means. Lean checks the proofs only.

## What is proved

≤ₖ is Carlson's relation on the ordinals: α ≤ₖ β if the structure below α is a Σₖ-elementary substructure of the one below β, where the structure has ≤, ≤₁, …, ≤ₙ (Rₙ), with addition as well (Rₙ⁺), or all ≤₁, ≤₂, … (R_ω). The core is the union of the finite closed sets that have no other copy pointwise below them.
The statements are in four files under `LogicUnity/CrossRepo/`, in definitions from the ground up. To know what is claimed, read these files; the sentences here are shorter than the statements.

| Theorem | In words | Statement |
|---|---|---|
| `LogicUnity.OrderThree.` `orderThree_without_wallsEnumerated_wallLaw` | Order 3, without and with addition: every finite pattern has an exact copy in the ordinals that lies pointwise below all its coverings, and the patterns are exactly the finite configurations that occur. The hard walls of R₃ (points that no relation ≤₁ crosses) are the largest points of minimal coverings; with addition this fails for every order n ≥ 3. The core has gaps for every n ≥ 3 (with addition and n ≥ 4: the core defined by coverings), and the supremum of the core of R₃ is the least ordinal that is ≤₁ every later one. | `RoadOrderThreePlain` |
| `LogicUnity.Strength.` `strength_without_twoRows` | For n ≥ 1 the standard Bashicu matrices with at most n + 1 rows are well-ordered, with an order type at most that of the core of Rₙ⁺. Chains of each finite length in a set of ordinals suffice for this bound; for n = 2 and 3 the core lies below such chains. | `RoadStrengthPlain` |
| `LogicUnity.Romega.romega` | The order type of all standard matrices, with any number of rows, is smaller than that of the core of R_ω, with and without addition. | `RoadRomegaPlain` |
| `LogicUnity.CoreTwo.coreTwo` | The orders that arise from a chain of k points by three generating rules after Carlson (2009) are well-ordered, computable uniformly in k, and isomorphic to initial segments of the core of R₂⁺; the core is the union of these segments. | `RoadCoreTwoPlain` |
| `LogicUnity.CoreTwo.points_wf` | The points that one fixed program makes from a chain of k points are a well-ordered set of rational numbers. | in `RoadCoreTwoPlainCount`; the program is `prog` in `RoadCoreTwoPlain` |

The first two theorems are in `Selected/OrderThree.lean` and `Selected/Strength.lean`, the others in the files `…PlainProof` and `…PlainCount`.

## What is stated but not proved here

- `TwoRows` in `RoadStrengthPlain`: the standard matrices with at most two rows have order type 1^∞ (Wilken's ordinal).
- `WallsEnumerated` and `WallLaw` in `RoadOrderThreePlain`: the enumeration of the hard walls of R₃, longer than Γ₀, and a law for it.

They were proved in the larger development and left out here because of their length. A complete version, with these three and a fifth theorem (793 files), is in `full/project` beside this directory. The introductions of these two files still say that everything is proved; that refers to the larger development. `results_iff_twoRows` and `results_iff_wallsEnumerated_wallLaw` show that nothing else is missing.

## Build and check

Lean and mathlib are fixed by `lean-toolchain` and `lake-manifest.json`.

    lake exe cache get     # compiled mathlib; without it mathlib is compiled too, which takes long
    lake build

Then, in a file `Check.lean` run with `lake env lean Check.lean`:

    import Selected.OrderThree
    import Selected.Strength
    import LogicUnity.CrossRepo.RoadRomegaPlainProof
    import LogicUnity.CrossRepo.RoadCoreTwoPlainProof
    import LogicUnity.CrossRepo.RoadCoreTwoPlainCount
    #print axioms LogicUnity.OrderThree.orderThree_without_wallsEnumerated_wallLaw
    #print axioms LogicUnity.Strength.strength_without_twoRows
    #print axioms LogicUnity.Romega.romega
    #print axioms LogicUnity.CoreTwo.coreTwo
    #print axioms LogicUnity.CoreTwo.points_wf

Each line should name `propext`, `Classical.choice` and `Quot.sound` only. `lake env leanchecker <module>` checks the compiled proofs of a module once more with the kernel.

## How the files were made, and by whom

A script cut the files out of the larger development. It keeps each declaration that the theorems need, unchanged and under its old name, and writes a new head: origin, author, main declarations. The four statement files are whole; the two files in `Selected/` are new. `Origin:` in a head refers to the private repositories `logic-unity` and `logic-lineages`.

All files were written by language models:

| Author | Files |
|---|---|
| Claude Opus 5.6 | 78 |
| Claude and GPT Sol (`logic-lineages`) | 22 |
| Gemini Web | 11 |
| Claude Opus 5.5 | 7 |
| Claude Fable 5.2 | 5 |
| Codex | 1: `Walls3CoverRepair` |
| Dot | 1: `DotWallsPositiveCode` |
| GPT-6.3 Astra in Codex | 1: `LevelCore` |
| no record | 1: `RnFiniteDiagramCap` |
| Claude Opus 5.6, new files | 2 |

The names come from the notes, commits and logs of the larger development; each file names its source.

## Licence

None has been chosen yet.
