import LogicUnity.CrossRepo.RoadCrossRootMainClass
import LogicUnity.CrossRepo.RoadCrossRootMainJoint
import LogicUnity.CrossRepo.RoadCrossRootMainNames
import LogicUnity.CrossRepo.RoadCrossRootMainMore

/-!
# CROSS-ROOT: the main theorems in one place

The 85 main theorems, restated with all their hypotheses, are in four files, all in the namespace `RoadCrossRoot.Main`:
`RoadCrossRootMainClass` (27, the recursive class), `RoadCrossRootMainJoint` (17, the joint classes `OrdZ` and `OrdK`), `RoadCrossRootMainNames` (9, names
at other bases), `RoadCrossRootMainMore` (32, the classes `OrdP` and `OrdW`, names as ordinals, sequences, runs, mathlib's functions, the least number of rows, small tapes outside the classes). This file only imports them, so one import gives everything, and the modules `Wqo*`, `Uniq*`, `Fast*`, `Pure*`, `Leaf*`, `Ops*` and `Bases*`
behind them. They prove nothing new: every proof only applies the theorems named in it, in most cases one.

Words used there. A tape is a `Pat`, a list of rows. `Valid P`: `P` is a legal tape. `HasRankRaw P x`: the rank of `P` is the
ordinal `x`. `stem` is a fixed block of three rows, and a tape "over" a block `U` is `stem ++ U`.

1. **The recursive class** `TreeIn` (for the block after the stem: `TreeBase`). A block is in the class if it is the list of rows
   `Tr.rows` of a tree `Tr` whose description `Tr.desc` is defined. A description `Desc` is a finite term with a rank `Desc.rank`.
2. **The joint class** `OrdZ`: the closure of the recursive class, the assembled blocks (`Assembled U x`) and the valid clear tapes
   (`Clear`) under sums of a stable left part and an isolated right part, ω-pointers over non-empty stable isolated bodies, and unary
   calls backwards to valid tapes. `OrdK` is a larger class, with a program for names.
3. **Names at supported bases**. A base `T` is supported if `Jumps T F` for some function `F`. `denotesE T i x`: the name `i` stands
   for the ordinal `x` at the base `T`. `Settles f i`: `f` gives the answer `i` at all large budgets.
4. **`OrdP`** is defined like `OrdZ`, with products and powers of blocks as further blocks; **`OrdW`** has still wider blocks. The canonical names (`CNam`)
   stand for the ordinals below the height H of the chain of the ε-jump; the words for sequences and runs are explained in `RoadCrossRootMainMore`.

"Existence only" marks a statement that gives no program. A guide to the modules: `lanes/main/cross-root/README.md`.
-/
