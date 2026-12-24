import subprocess
C=[
("ROADMAP-DETAILS.md",
"`lanes/main/agents-2026-12-23/rows-cover-2/NOTE.md`; over RCA₀ hand, `rows-cover`].",
"`lanes/main/agents-2026-12-23/rows-cover-2/NOTE.md`; over RCA₀ hand, `rows-cover`]. **In every model of RCA₀ there is another relation of this kind (`Rcm.RCv`)**: a map, coded in the model, from the first rows of the pieces, the first rows of the kid blocks and the link rows of U to those of V; it keeps the kind of the row, follows seven pointers that are computed from the names in the rows, and does not lower the difference of the levels. For canonical codes it is the embedding of trees read from the rows (`Rcm.rcv_iff`); if U is covered by V, then V is not before U, without KT(Σ) (`Rcm.rcv_clash`); KT(Σ) gives good pairs (`Rcm.rcv_good`) [Lean, no second reader, `lanes/main/agents-2026-12-23/rows-cover-models/NOTE.md`; for canonical codes only; not compared in Lean with `RCov`]."),
("ROADMAP.md",
"on canonical tapes also as a map of rows [Lean, second reader N:audit-combined-13].",
"on canonical tapes also as a map of rows [Lean, second reader N:audit-combined-13]; in every model of RCA₀ a map of rows of another kind [Lean, no second reader, N:rows-cover-models]."),
("lanes/main/mixed/EXPOSITION.md",
"over RCA₀ it is *(hand, `rows-cover/PROOF.md`, no second reader)*.",
"over RCA₀ it is *(hand, `rows-cover/PROOF.md`, no second reader)*. In every model of RCA₀ there is a relation of the same kind but with another map: it sends the first rows of the pieces, the first rows of the kid blocks and the link rows of U to such rows of V, and it follows pointers that are found from the names in the rows. If U is covered by V in this sense, then V is not before U [`Rcm.rcv_clash`†]; and KT(Σ), the case of Kruskal's theorem used in the finite proof, gives a pair U, later V, in every sequence of canonical tapes of the model [`Rcm.rcv_good`†]."),
("lanes/main/weak-base/EXPOSITION.md",
"| If in each sequence of canonical tapes a later one covers an earlier one, no sequence of them descends; KT(Σ) is not used | `no_descent_of_good` | yes, `Uni.cov_nd_prv` | `audit-combined-9`; the sentence: `audit-combined-11` |",
"| If in each sequence of canonical tapes a later one covers an earlier one, no sequence of them descends; KT(Σ) is not used | `no_descent_of_good` | yes, `Uni.cov_nd_prv` | `audit-combined-9`; the sentence: `audit-combined-11` |\n| The two statements above for canonical tapes, with \"covers\" replaced by a coded map of row positions that is defined without sources and trees | `Rcm.rcv_good`, `Rcm.no_descent_of_rcv` | no | none |"),
]
if __name__=="__main__":
    for f,o,n in C:
        t=subprocess.run(["git","show","HEAD:"+f],capture_output=True,text=True).stdout
        print(t.count(o),f,"::",o[:70])
