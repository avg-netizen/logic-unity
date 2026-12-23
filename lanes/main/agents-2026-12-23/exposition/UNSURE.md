# Sentences of `cross-root/EXPOSITION.md` that a reviewer should check first

Statements without a Lean name behind them, or where the wording is looser than the Lean definition. Line numbers are not given, since the text may move.

1. Section 1, "We do not have a proof, without further assumptions, that every valid tape has one [a rank]". Taken from row 2c of `ROADMAP.md` (ranks from a rank map or a normal measure). I did not search the whole library for a proof without them.
2. Section 1, rule 5 in one line: completion (`fullcomp`, `M`) is only named, not defined. "Stable" is described by its effect (`Triv` for every extension); the "small condition on length and step" in "isolated" is `Shell`.
3. Section 1, "The supremum over all m is ω": the ranks 2 and 4 are tool outputs, the supremum is the tool's answer for the limit tape; the step from m to m+1 is not shown.
4. Section 2, C as "the supremum of the ordinals that occur in the least realizations of finite patterns with two relations in the sense of Carlson". Read off `coreBound` and the header of `Alexander313/Carlson/Core.lean`. Whether a specialist would call these the pure patterns of order two (no addition) should be checked.
5. Section 2, the values of `S_n(p, q, c)` and the functions F_n: my reading of `sectionAfter`, `offset`, `Sec`, `largeOn` and `large_mem`. The reader must know what "coefficient q at position p" means for transfinitely many arguments; the text does not define it.
6. Section 2, "usually a closing row" in the clause on rows (`Op`: `opn`, `cls`, `inn`), and the short glosses of the constructors `hi`, `mk`, `ovr`, `sm`.
7. Section 2, "in a sense like that of Kruskal's theorem" for the embedding `Tr.le`. It has extra clauses for leaves and small letters.
8. Section 2, markers: "read with any pair of exact tests" is `ExaR g`; "well-formed canonical word form" is `K.Ok j` and `K.canon = K`.
9. Section 2, `totalE_calls`: "plus those of one leaf reading for each stored tape and block". That the program reads a leaf once per entry is [hand] in `expo-table/NOTE.md`; the text does not say that it does.
10. Section 3, "rule 5 is never used" for `Clear` (no reachable tape is in case `M`), and "basic ones", "fixed operations" for `Assembled`.
11. Section 4, "some further blocks made from described ones" for `GapT`; section 5, "valid tapes of a simple kind" for `Pure`, "tapes read along the chain" for `Covered`, "certain products and powers" for `mul`, `pow` of `BlkN`, "continued in a fixed way" for `Product.advance`.
12. Section 6: "open" and "not known" repeat `ROADMAP.md`, `BLOCKED-OPUS56.md` and the notes. They say that this project has no proof, not that the literature has none.
13. Section 6, `RestK` "over blocks taken from the chain": this fits `ChainIn`; `SelfClosing` and `ReadIn` are described only roughly by it.
14. Section 6, "Least length ... not even for ε₀": no proof of a lower bound was found; the searches in `shortest-beyond/NOTE.md` left most tapes unread.
