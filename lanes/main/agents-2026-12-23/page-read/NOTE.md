# page-read: the page on RCA₀ read as a whole

24 December 2026, Claude (Opus 5.6), subagent. Page: `lanes/main/weak-base/EXPOSITION.md`, version of commit 88363e3. The changes are in the page itself; `scratch/edit.py` has old and new text of most of them. The reader is a session of the same model as the authors.

## Errors found and corrected

1. **The list in the restriction theorem for β + ξ.** The page said that the list "may depend on the order and on β, and in general it must". `Ref.no_common` shows this for the order only: one β, one point, two well-orders. The page now says this. Whether the list must depend on β over one fixed well-order is not answered by a theorem.
2. **"Pattern" had two meanings.** Section 3 defined a pattern as any table of facts and then stated theorems that hold only for tables of closed sets (`AxD`), with "closed pattern" in some rows. Now: *table* for any list of facts, *pattern* for a table with the conditions. In section 4 the "abstract table" is the *table* of a closed tuple.
3. **"Each tuple is a copy of at most one pattern"**: `uniq_names` is stronger, for the finite set of the names in the tuple. Now "a finite set of names".
4. **A wrong source.** That ACA₀ may stand as one sentence was given with `Syn.wo_prv_aca`, which says something else. The right names are `Syn.aca_range`, `Syn.is2_isig`, `Syn.bs2_coll`; IΣ⁰₂ was missing. Now in section 1.
5. "All of these need only RCA₀" under the table in section 2: some rows have the hypothesis KT(Σ). Now "RCA₀ proves each row; where a row has a hypothesis, it proves the implication".
6. "Everything here is for the base ε, except the last row": there are three rows now.

## Was undefined, now defined

Recognized tape; tree; "covers"; least and minimal copy; minimal element of a set of copies; seed; closed tuple; world; "stops" (now said in words); type of a tuple; the statement of the restriction theorem (that the minimal tuples are the least tuples of the types in the list was missing); "ordinary number".

## Order of the page

- Section 0 now begins with what is not proved, in four points; section 6 has the details as before. The section numbers did not change.
- Section 4 had one table of 16 rows in which β + ξ and ω·ξ alternated. Now: both maps, β + ξ, ω·ξ, each with its table; then the restriction theorem under its own heading, with a second table for β + ξ in place of a paragraph.
- Section 7: files and notes for the restriction theorem listed separately; `RoadWeakBaseOmrSen` added.

## Checks

- **Statements.** Each statement on the page in sections 1 to 4 was compared with the statement printed by Lean and, in sections 3 and 4, with the definitions behind it.
- **Names.** `scratch/PageA.lean` (59 names), `scratch/PageB.lean` (101 names): exit 0, axioms propext, Classical.choice, Quot.sound or fewer. Two names without an underscore, `hull` and `Bat.change`, were not found by the older script; they are in now.
- **Readers.** For each table row I looked whether the note of the reader names the theorem. In 14 cases the sentence `…_prv` is not named itself, but the note says that the sentences of these modules were read. All folders and modules in section 7 exist.
- **Not checked again:** the numbers of formulas in section 5, the count of 241 declarations, and the quotation from Buriola and Weiermann.

## Still without a second reader (†)

`Bat.*` with their sentences (every base), `Omr.*` with their sentences (isomorphism, representation, one function for ω·ξ, comparison with the usual numbers).
