# W13 closeout

Files in `lean/LogicUnity/CrossRepo/`: `Wilken2021MuBase.lean`, `Wilken2021MuBaseComm.lean`, `Wilken2021MuBaseTrans.lean`, `Wilken2021MuBaseProbe.lean` (scratch). Namespace `LogicUnity.CrossRepo.Wilken2021`. Status pending final cleanup below.

[Lean] Initial builds of Base and Comm passed with only `[propext, Classical.choice, Quot.sound]`. [open] 3.9 and 2.49. The proposed square fails on τ. Next: prove χ transport at the shifted quotient using `IT.cutLevel` and `IT.down_shift`.
