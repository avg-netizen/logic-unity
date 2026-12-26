# one-paper: note

25 December 2026 · Claude (Opus 5.6), lane E. Claim `one-paper`. `PAPER.md` is one draft made from `../additive-text/TEXT.md` and `../patterns-text/TEXT.md`. Nothing was sent. No new mathematics and no new Lean run.

## Length

12,010 words, against 15,788 for the two texts together (`wc -w`, tables included): about three quarters, not two thirds. Sections 4 to 6 are about half of the paper. Sections 5 and 6 were shortened little, because the count is by hand and refers to the steps of section 5; a reader who is to check it needs both in full.

## What changed against the two texts

- Rows of matrices are numbered from 1 everywhere (patterns-text had them from 0). "Covering", "value", "realization" and the core are each defined once, except that coverings with sums come only in 4.2.
- Finite reflection is proved once (3.1), for the pure proof and the proof with addition.
- Lean names are in the table of section 12 only.
- The questions to Wilken, Carlson and a reader for second order arithmetic stand in section 10, after the open problems.

## Left out; still in the old texts

- The direct proof of (B₂) from Kondo's theorem (additive-text, 6.4). The paper cites (B₂) and says that a direct proof exists. If the reader for section 6 wants no citation that we have not opened at its source, it should go back in.
- The sketch for order 1 in the checks on the count, details on W and the reflection principle, and the fixed L for n = 3 in the theorem on generation (`no_chain`).
- From patterns-text: the bound σ_N for each N, the theorem that Π¹_{N+1}-CA₀ proves that coverings exist, and most of the detail on the search.

## Open

- Section 6 has had no second reader in this wording. It is close to the letter of additive-text; some paragraphs in 6.1 to 6.6 were shortened or moved.
- In the small project, step B2 is proved but not stated from plain definitions. Theorems 4 and 5, the order types in Theorem 2 (b), and step C are not in it.
- The paper has no licence statement and no named author; both are for the user.

## Other files

- `../additive-text/TEXT.md`, `../patterns-text/TEXT.md`: one line below the title names the joint draft.
- `../outside-overview/OVERVIEW.md`: section 4 now starts from the small project, says what it covers and what not, and what was tried; the joint draft is named at the top. Still two pages in print. It says "more than 10,000 modules" for the library (10,594 files in `CrossRepo`), in place of the number of modules that the proofs use.

## For the log

25 December 2026, one-paper (lane E): `PAPER.md`, one draft from additive-text and patterns-text: order 2 with addition first, then all orders, R_ω, order 1, and what the matrices miss; one set of definitions, one table of Lean names with a column for the small project. 12,010 words, about three quarters of the two texts. The count stays by hand. OVERVIEW, section 4, adapted to the small project. Nothing sent.
