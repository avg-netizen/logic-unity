**C1** (entry 1)
- Row: closing rows of an inscribed step of two sources over a tested base in a rank window
- Replace by: closing rows of an inscribed step of two sources with a level (`lv4` defined) over a tested base that is a composite input and lies in a rank window

**C2** (entry 1)
- Row: the smallest pointer into the interior of a step, rank ε_(α+ω^ω) (`inner_close`)
- Replace by: the smallest pointer into the interior of the ε-step over a base of rank ε_α, rank ε_(α+ω^ω) (`inner_close`)

**C3** (entry 2)
- Row: for G = `level a F b` over a base in the window and every increment δ with ω ≤ δ below the reading base's rank, G(offset G z + δ) is named (`increment_named`)
- Replace by: for G = `level a F b`, chain data in place with the reading base in the window, every z between the position and a finite point of G, and every δ with ω ≤ δ below the reading base's rank, G(offset G z + δ) is named (`increment_named`)

**C4** (entry 2)
- Row: and Codex's loop computes it from a list of blocks (`step_increment_named`, `step_spend`)
- Replace by: and Codex's loop computes it from a list of blocks whose value is below every fixed point of F above z (`step_increment_named`, `step_spend`)

**C5** (entry 3)
- Row: **Two clauses are now laws on syntactic classes with membership theorems:**
- Replace by: **Two clauses are now laws on their classes, with explicit membership theorems.** The classes `ExprG` and `IndexG` are not syntactic (they ask that the twin tapes are composite inputs and that the base has a rank in a window); the membership theorems need sources whose levels are at most that of the position and a tested composite base in the window:

**C6** (entry 4)
- Row: The reading closing row over the chain's bases is itself a composite input (`reader_composite`).
- Replace by: The reading closing row over the self-position base `pb n`, its position a source image of level at most n, is itself a composite input (`reader_composite`).

**C7** (entry 5)
- Row: in the inscribed step of two sources, over the row part of any recognized Mixed tape, with no rank hypothesis**
- Replace by: in the inscribed step of two sources with a level (`lv4` defined), over the row part of any recognized Mixed tape, with no rank hypothesis**

**C8** (entry 6)
- Row: rows with an empty copy interval make a tape a deletion case with the rank of the tape without them (`junk_rank`)
- Replace by: a tape that ends in a row with an empty copy interval is a deletion case (`junk_case`), and the base followed only by such rows has rank 0 (`junk_rank`); removing such rows from inside a tape is not covered

**C9** (entry 8)
- Row: in the inscribed step of two sources over any Mixed-recognized base, no rank hypothesis;
- Replace by: in the inscribed step of two sources with a level over any Mixed-recognized base, no rank hypothesis;

**C10** (entry 9)
- Row: every walk to the seed's image is forced through a prefix (`seed_forced`)
- Replace by: every plain walk from root 0 to the seed's image is at least four steps longer than a forced run of zero calls (`seed_forced`)

**C11** (entry 10)
- Row: **Executed by kernel evaluation from the raw tape on eight Mixed tapes** of 24–72 rows — moves, an index word, two children, stage one — in 27–66 steps each (`first_exec` … `letter2_exec`)
- Replace by: **Executed by kernel evaluation from the raw tape on seven Mixed tapes** of 24–66 rows — moves, an index word, two children, stage one — in 27–47 steps each (`first_exec` … `letter2_exec`; an eighth, 72 rows and 66 steps, is [computation] only)

**C12** (entry 13)
- Row: the linear parser recovers a word with the same segment from every denotation (`parse_complete`), so the parsed clause is a law on the syntactic class (`allWP_class_law`)
- Replace by: the linear parser recovers a word with the same segment from every denotation whose index letters have source codes below the bound b (`parse_complete`), so the parsed clause with bound b is a law on `AllWB b`, the tapes of `AllW` with step and letter sources of code below b (`allWP_class_law`)

**C13** (entry 16)
- Row: the parts of a ranked tape are ranked and recursion on them terminates (`sum_parts`, `omega_part`, `parts_induction`)
- Replace by: the summands of a ranked isolated sum with stable left part and the body of a ranked ω-pointer over a stable isolated body are ranked, and recursion on these parts terminates (`sum_parts`, `omega_part`, `parts_induction`)

**C14** (entry 18)
- Row: words in the inscribed step of every stage with described position and coefficient, letters of expression rank or of rank below ε₀,
- Replace by: words in the inscribed step of every stage i whose described position and coefficient have expression values fine at stage i, with letters of such rank or of rank below ε₀,

**C15** (entry 18)
- Row: a closing over a described base ≥ C has a describable rank only if its position and coefficient have expression values (`parts_of_describable`)
- Replace by: a closing over a described base ≥ C, in the inscribed step of stage i, has a describable rank only if its position and coefficient have expression values fine at stage i (`parts_of_describable`)

**C16** (entry 19)
- Row: a closing over a word mixing inscribed steps has the rank given by the largest step alone (`Pass.close`, `MRow.reads`)
- Replace by: a closing over a word mixing inscribed steps has the rank given by the largest step alone, provided the smaller steps fix the points of the largest above the base and their amounts stay below those points (`low_pass`, `Pass.close`, `MRow.reads`)

**C17** (entry 19)
- Row: every closing over any mixture of steps with parts and letters at most the base is described and named (`small_row`, `nameM_total`)
- Replace by: every closing or smallest interior row over any mixture of steps whose parts and letters are at most the base and fine at the stage of their step is described and named (`small_row`, `small_in`, `nameM_total`)

**C18** (entry 19)
- Row: a closing over a described base ≥ C has a describable rank iff its two parts have expression values fine at that stage (`describable_iff`)
- Replace by: a closing over a described base ≥ C, over a word in one inscribed step of stage i whose sum is fine at stage i, has a describable rank iff its two parts have expression values fine at stage i (`describable_iff`)

**C19** (entry 20)
- Row: every closing and smallest interior row over any word of described steps over a described base is in the class, with no bound on the size of parts and letters (`every_row`)
- Replace by: every closing and smallest interior row over any word of described steps (position, coefficient and letters with expression values fine at the stage of the step, or letters of rank below ε₀) over a described base is in the class, with no bound on the size of parts and letters (`every_row`, hypothesis `Wd.FineW`)

**C20** (entry 26)
- Row: the exponent having d letters ω (`Moves.high`), for every d;
- Replace by: the exponent having d letters ω (`Moves.high`), for every d ≥ 2 (d = 1 is `Moves.ptr`);

**C21** (entry 27)
- Row: All such rows are in the class (`every_cut`).
- Replace by: All such rows are in the class when the word consists of described steps (`every_cut`). The cut must be reached through joined and closed words, or be the own cut of an earlier marked word; other cuts inside marked words, `ovr` or `inn` are not covered.

**C22** (entry 28)
- Row: also with rows to the enclosing starts between them (`Moves.rep`)
- Replace by: also with rows to the enclosing starts between them, if the first and the last row go to the cut (`Moves.rep`)

**C23** (entry 29)
- Row: In the class, with a sound and complete reader.
- Replace by: In the class; the reader is sound, and complete once the leaf budget is large enough (no bound proved).

**C24** (entry 32)
- Row: words and rows to the cut or to enclosing starts in any order act as an exact power of what stands before (`Moves.every`), if the later words are not above it.
- Replace by: words and rows to the cut or to enclosing starts in any order, ending with a row to the cut or to a start other than the outermost, act as an exact power of what stands before (`Moves.every`), if the later words are not above it.

**C25** (entry 33)
- Row: `exN` gives it as a notation below ε₀ from the row targets alone,
- Replace by: `exN` gives it as a notation below ε₀ from the row targets, the number of enclosing starts and the number of earlier rows to the cut (rows to the outermost start at the end are added separately),

**C26** (entry 36)
- Row: the exponents compare by the number of enclosing starts, then lexicographically by the counts (`rowE_order`)
- Replace by: the exponents compare by the number of enclosing starts, then lexicographically by the counts, the earlier rows to the cut added to the first count (`rowE_order`; a statement on exponents)

**C27** (entry 37)
- Row: every described word has a word without these constructors with the same rows and with an amount (`plain_amount`)
- Replace by: every described word has a word without these constructors with the same rows and, over every description that bounds its parts and letters, with an amount (`plain_amount`)

**C28** (entry end)
- Row: Normal terms up to ζ₀ and ω-pointers over unstable isolated bodies are held by Dot (`2026-12-22-2038`, `2026-12-22-2058`); the rest **unclaimed.**
- Replace by: Dot's claims on normal terms up to ζ₀ and on ω-pointers over unstable isolated bodies (`2026-12-22-2038`, `2026-12-22-2058`) are DONE, modules in the inbox and not filed; for claimed targets see the claims folder.

