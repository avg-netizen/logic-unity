# finite-tapes: tapes, rows, print and the parser in every model of RCA₀

Target: the tape side of `finite-proof-second/PROOF.md` (section 2 "Print", "Tapes", "Parser", "Codes"; section 3, items 4 to 7 and 9; "Legality" in section 8), on top of the modules `RoadWeakBaseFin*` of `finite-models`. Words, tidy, real and the canonical source are done there.

## 1. Plan (written before the modules)

**Objects.** A tape is a list of rows, a row is `cons xs m` with a list xs. Each number is read as a tape; there is no condition "is a code". A partial function has the value 0 for "undefined" and x+1 for "the value x".

**Recursions.** (a) A renaming is one recursion on the list of rows. (b) T_k(j): on k, j fixed. (c) The rows for a word: the list xs of the lengths so far changes, but it is computed before the call, so `rec_size` with the length of the word as size is enough. (d) R_k(p): `rec_shift`. (e) The stream: argument (xs, V), size the code of V; the next arguments are `(xs ++ [c], V without its first c rows)`, and they lie below a bound computed from (xs, V). (f) The parser: `rec_fuel`; the step gets the finite table of D(m,k,·) on all codes ≤ P.

**The order of the choices.** One operator: `fir B g`, the first value ≠ 0 among g 0, …, g (B−1). It is a function of the model, for any B, standard or not. The links and the kids of the stream are one list of choices, links first.

**What is expected to need care.** That every piece given to the parser has a code ≤ P (undoing a renaming does not raise entries); that the stream has no fuel, while the library has one.

**Which law about print is needed.** Reading sections 8 and 9: only U = print(src U) for a canonical code, which is part of its definition, and that print p depends only on canon p. `parse (print p) = p` is not used.

| Module | Content | Lines (estimate) |
|---|---|---|
| `TapRow` | rows, renamings, bases, R_k, print | 350 |
| `TapParse` | `fir`, stream, moves, parser, their clauses | 350 |
| `TapLegal` | legal sources, soundness, canonical codes and their order | 250 |
| `TapStdRow` | on ℕ: rows and print | 300 |
| `TapStdParse` | on ℕ: parser, `QiCode`, `before` | 400 |

About 1650 lines. Estimate for the time: half an hour to an hour of my own work, most of it for the last module.
