import subprocess
E="lanes/main/mixed/EXPOSITION.md"
C=[
(E,
"With a table for its calls it needs a number of steps polynomial in the number ℓ of rows [by hand; that the parser is only called on segments of the tape is proved, `move_local`].",
"There is a program with a table for its calls that gives the same answer on every input [`decodeFast_eq`] and counts its own steps, one for each pass over a row: at most 20·(2ℓ+b+20)⁶ for ℓ rows and a base step of b rows [`decodeFast_cost`]."),
(E,
"The evaluation of the words is exponential if it is run as written [`script_size`], and polynomial if equal parts are shared [by hand from `read_subs`, `read_val`].",
"The evaluation of the words is exponential if it is run as written [`script_size`]. A program that stores the values of the exponents avoids this: from two tables to the answer it counts at most 85·(2(ℓ+m)+24)⁶ steps for the base ε, comparisons of notations included, and its answer is that of the program above on all inputs [`cmpQi_eq`, `cmpQi_cost`]."),
(E,
"it can be computed in polynomial time [by hand, see Recognition and Comparison].",
"a program with a step counter computes it in at most 54·(2ℓ+22)⁶ steps, and it gives `none` exactly on the tables that are not Mixed tapes [`canonQi_eq`, `canonQi_cost`]."),
("ROADMAP.md",
"polynomial time for all three with tables [hand, N:mixed-cost]",
"programs for all three that count their steps, at most a polynomial of degree 6 in the number of rows [Lean, not audited, N:mixed-fast]"),
("ROADMAP-DETAILS.md",
"recognition, comparison and canonical tape are polynomial in the number of rows for programs with tables [hand, on `move_local`, `read_subs`, `read_val`];",
"**recognition, comparison and canonical tape are computed by programs that carry a step counter, equal to the library's functions on all inputs, with at most a polynomial of degree 6 in the number of rows (`decodeFast_eq`, `decodeFast_cost`, `compareFast_eq`, `compareFast_cost`, `rewriteFast_eq`, `rewriteFast_cost`)** [Lean, `RoadMixedFast*`, not audited, `lanes/main/agents-2026-12-23/mixed-fast/NOTE.md`; one step is one pass over a row, no machine model];"),
]
if __name__=="__main__":
    for f,o,n in C:
        t=subprocess.run(["git","show","HEAD:"+f],capture_output=True,text=True).stdout
        print(t.count(o),f,"::",o[:70])
