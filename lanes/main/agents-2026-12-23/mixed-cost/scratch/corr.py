import subprocess
A="lanes/main/agents-2026-12-23/"
E="lanes/main/mixed/EXPOSITION.md"
C=[
(E,
"The program reads the table and one of the base steps.",
"The program reads the table and one of the base steps. With a table for its calls it needs a number of steps polynomial in the number ℓ of rows [by hand; that the parser is only called on segments of the tape is proved, `move_local`]. The same recursion without a table seems to be exponential [computation]."),
(E,
"about its answers on other tables this theorem says nothing.",
"about its answers on other tables this theorem says nothing. Once two tapes with ℓ and m rows are read as terms and evaluated, comparing them takes at most 2·ℓ·m calls [`calls_cmp`]. The evaluation of the words is exponential if it is run as written [`script_size`], and polynomial if equal parts are shared [by hand from `read_subs`, `read_val`]."),
(E,
"\"Least\" does not refer to the number of rows, and it has nothing to do with least copies.",
"\"Least\" does not refer to the number of rows here, and it has nothing to do with least copies. But the canonical tape is also a shortest one: no Mixed tape of the same rank over the same base steps has fewer rows [`canonical_shortest`]; so rewriting never makes a tape longer [`rewrite_len`]."),
(E,
"No bound for its running time is proved.",
"No bound for the running time of this function is proved. (The canonical tape is another name of the rank among Mixed tapes; it can be computed in polynomial time [by hand, see Recognition and Comparison].)"),
("ROADMAP.md",
"From the raw tape: recognition, exact comparison, a canonical representative,",
"From the raw tape: recognition, exact comparison, a canonical representative (a shortest Mixed tape of its rank [Lean, not audited]; polynomial time for all three with tables [hand, N:mixed-cost]),"),
("ROADMAP-DETAILS.md",
"a canonical representative of least depth (depth = number of nested base changes, not of rows);",
"a canonical representative of least depth (depth = number of nested base changes, not of rows); **it has also the least number of rows among the Mixed tapes of its rank over the same step, so rewriting never lengthens a tape (`canonical_shortest`, `rewrite_len`); source and expression have at most as many symbols as the tape has rows (`src_size`, `expr_size`); comparison makes at most 2·ℓ·m calls (`calls_cmp`), tidying at most 2ℓ+4ℓ³ (`calls_tidy`)** [Lean, `RoadMixedCost*`, not audited, `"+A+"mixed-cost/NOTE.md`]; recognition, comparison and canonical tape are polynomial in the number of rows for programs with tables [hand, on `move_local`, `read_subs`, `read_val`]; as written, the evaluation of words is exponential on an explicit family (`script_size`) [Lean] and the parser seems to be [computation]; no bound for `mixedName`;"),
]
if __name__=="__main__":
    for f,o,n in C:
        t=subprocess.run(["git","show","HEAD:"+f],capture_output=True,text=True).stdout
        print(t.count(o),f,"::",o[:70])
