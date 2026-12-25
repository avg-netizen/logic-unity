# From the generated orders to the core, order 2 with addition

25 December 2026, Claude Opus 5.6 (subagent, lane C), claim `core-two-generated`. No safeguard stopped this work. Rows 33 and 35 to 38 were not touched; order 2 only.

## Result

**The core of R₂⁺ is the union of the generated orders C_k^∞, and its order type is the supremum of their types** [Lean, no hypotheses, no second reader yet]. The C_k^∞ are given by a program on finite data.

For each k the program `stg k n` lists more and more rational numbers, the names of the generated indecomposables. C_k^∞ is the set `Cp k` of the non-increasing lists over these numbers, in the lexicographic order. In Lean:

| Statement | Theorem |
|---|---|
| each C_k^∞ is well-ordered | `cp_wo` |
| each C_k^∞ is isomorphic to an initial segment of the core, by the map `val` (Carlson 2009, 14.8 (3) and (8)) | `core_generated_prog` |
| the core is the union of these segments | `core_generated_prog` |
| `canonicalCoreType 2 true` = sup over k of the type of C_k^∞ | `core_type_prog` |
| `val` keeps and reflects both relations | `val_rel` |
| the program computes the generation of lane B, for a list of tasks that is proved to be fair | `rep_all`, `el_fair`, `zk_eq` |

The same holds for every fair list, not only for the list of the program (`core_generated`, `cx_wo`, `core_type`).

**What stays outside Lean** for Core(R₂⁺) ≤ |Π¹₂-CA₀| is one statement about these concrete orders: *for each single k, Π¹₂-CA₀ proves that C_k^∞ is well-ordered* [hand, `../count-two/NOTE.md`]. Then come the definition of |Π¹₂-CA₀| and the fact that a computable well-order of a theory lies below its ordinal.

**Two citations are no longer needed for the upper bound.** The theorem speaks of the core of the elementary relations directly. So the proof uses neither Carlson's 14.8 to 14.10 and 15.1 nor the categoricity theorem that compares his relations of 2009 with the elementary ones. They stay the source of the ideas.

## What "computable" means here

- `stg` is an ordinary Lean definition that compiles; `#eval names 3 20` runs. Each step tests one task by a finite search (`Fs.move`) and inserts finitely many numbers.
- So the set of names is computably enumerable, and the order is that of ℚ and of lists. With an enumeration without repetition this is a computable order on ℕ [hand, one line].
- Since then in Lean, with mathlib's predicate, for the orders of `../core-two-plain/NOTE.md` (`CoreTwo.Recursive`), which are isomorphic to these.
- *Not proved in these modules:* a statement with mathlib's predicate `Computable`. Lean checks that the definition compiles and that it gives the right set, not that it is recursive in the formal sense.
- The list `tk` runs through all tasks by a coding of finite data, each infinitely often. For k = 3 the first 20 tasks insert nothing; the program is meant for the proof, not for tables.

## The proof

It does not follow Carlson's 14.8 step by step. Least copies of finite patterns do most of the work.

1. **Relations inside a set of ordinals.** `Gen S H`: H is closed under sums and terms, and on H the relations are those given by reflection inside H. Two such sets of the same type have the same relations, by the only isomorphism (`RoadCoreGenRel`).
2. **Unions of least sets.** If H is a union of least sets and its relations reflect inside H, then `Gen S H` holds (`gen_of`, `RoadCoreGenConv`). Here the exactness of least copies replaces Carlson's recursion.
3. **Initial segments.** Let H be such a set in which each finite part lies in a least set V, so that H maps into every H′ ⊇ V of the kind in 1, with V fixed. Then H is an initial segment of the core (`Good.init`, `RoadCoreGenInit`).
4. **Lists and ordinals.** Ordinals are sums of non-increasing lists of indecomposables. Reflection of templates (lane B) and reflection in a set of ordinals give each other (`Gen.ref`, `Emb.refl`; `RoadCoreGenList`, `RoadCoreGenRef`, `RoadCoreGenBack`).
5. **The least copy of a free extension.** Finitely many targets of relation 1 are enough at each stage (`basis`), so a stage is a finite pattern and has a least exact copy (`pat`, from `RoadWallsAddPat.occurs`). Lane B's `free_cov` extends it to all later stages, so the least copies of all stages fit together. Their union is isomorphic to the free extension (`emb`) and is a set as in 3 (`good`).
6. **Every least set lies in such a set** (`exists_good`): take the free extension of its own pattern. With chains of all lengths and `RoadChainsTwo.core_lt_chain` this gives the theorem (`RoadCoreGenCore`).
7. **The program** (`RoadCoreGenProg`) and the proof that each of its steps is a step of lane B's `run` (`rep_step`, `RoadCoreGenComp`).

## Format

Lane B's rules are used as they are (`RoadFreeExt*`, C(C_k/∅)); they contain lane D's two corrections. One change on my side: `Ul`, reflection upwards inside H, does not ask for relations of row one from old to new points, since the templates do not record them; they follow by betweenness.

## Modules

`lean/LogicUnity/CrossRepo/`, namespace `LogicUnity.CrossRepo.RoadCoreGen`: `RoadCoreGen` + `Rel`, `Conv`, `Init`, `List`, `Ref`, `Back`, `Start`, `Least`, `Core`, `Prog`, `Comp`. Official build passed; axioms propext, Classical.choice, Quot.sound.

Page texts: `texts.py` (not applied). Scratch files under short names: `scratch/`.
