# audit-unique: second reading of `unique-reading/PROOF.md` and of the statements of `RoadWeakBaseUrd*`

24 December 2026, Claude (Opus 5.6), subagent. Not the author of the proof or of the modules; I wrote `finite-paper/PROOF.md`, whose definitions and sections 12, 13 the proof uses. Read: `PROOF.md` (all), the statements of the six modules, the proof of `no_other_n`, `unique_reading` and `UrdCode` line by line.

**No error.** Theorem U, Theorem A and the Corollary follow; U.5 and U.6 are right.

## Weak or missing

1. Author and reader are sessions of the same model.
2. The proofs of `UrdList`, `UrdRow`, `UrdSum`, `UrdParse` were not read; Lean checks them. Not read again: the definitions `Leg`, `RR`, `cp`, `prs`, `prt`, `Cod` (N:audit-finite-1).
3. Three places in the text where a reason is left out; none is a gap:
   * A.2, "|P| ≥ |T_k|+19": because P = P₁ ++ T_l ++ 4 rows ++ rel(P₁) ++ rel(Q) ++ …, l ≥ k, with |P₁|, |Q| ≥ 5.
   * Corollary: Theorem U is used for r, so r must be legal; that is 13.1.
   * U.6: the hypothesis "Q = R_l(q) for some legal q" stands on the left of an implication. So the statement is still a universal one over a p.r. test, and the induction is over RCA₀.
4. The paragraph "What the sources of one tape have in common" says more than Theorem U (the reading itself is unique). It is not proved as a statement of its own, in the text or in Lean; NOTE-tapes says this too. Tested below.

## The argument, reconstructed

* **First entries.** rel^c_n (c, n ≥ 1) sends 3 to 3+min(c,n) ≥ 4 and x ≥ 4 to x+n ≥ 5, so 3 is not in the image and 0, 1, 2 come only from themselves. up^o_W with o ≥ 4 moves no number to 0, …, 3. The parameters are ≥ 1, since each place is ≥ 9.
* **U.5.** Up to the block number r both tapes agree, so W is the same. Kid against link: 3 against 0 in the first entry. Two links: W_0 < W_1 < …, since no block is empty. Two kids A, A′ with |A| < |A′|: the next row ρ of the tape is a row of the renamed A′, so it does not begin with 3; so it is
  neither X nor a kid, it is a link to a place o+W_s ≤ o+W. In ρ the fourth entry is up(rel(x)), x the fourth entry of A′[|A|]. The values: 0, 1, 2 stay below o; 3 goes to exactly o+W, because 3+min(o−3, o−4+λ) = o for λ ≥ 1; x > 3 goes to at least o+λ+W. So x = 3, and the row (0,·,·,3,…) is not row 0 of A′; U.2 excludes it.
  "X closed" is needed: see the control below.
* **U.6.** Three cases for |A₀| against |P₀|. If they differ, the shorter of P, A₀ (in length) with the other as section is a smaller instance; the measure |P| goes down to |P₀| or to |A₀|. If they are equal, the levels, second pieces and blocks agree (U.3, U.4, U.5), P has fewer blocks than A, and the next block of A is a kid, for a link
  begins with 0 where T_l begins with 3. Then two beginnings start at the same row. The levels agree by U.3 (i). The bases are A₀ and P, and A₀ is a proper beginning of P: after the renamed A₀ one tape has a row that begins with 0, the other one the image of a row that begins with 3.
  This is the tight place: T_c(o) with its four rows, moved by W, is the same as T_l(slot P) with its four rows, and the renamed A₀ agrees with the beginning of the renamed P. The two tapes differ for the first time in the row number |T_l|+4+|A₀|. The program finds such places (below).
* **U.7.** 12.6 (2) applies with f(r) = w[r] for r < m, f(m+s) = d+s: "x[r] < m and w[r] < d", or "x[r] = m+s and w[r] = d+s". By 12.5 (3) only letters r < m of x occur as base letters, and for these w[r] < d.
* **Theorem A.** unr after rel, and dn after up, are the identity; so the right cut passes each test. An earlier cut may succeed instead, and A.1 says that its value has the rows P.
* **Corollary.** From R₀(r) = R₀(canon p): r⟨0⟩ = tidy(p⟨0⟩), reduced, so tidy does not change it; canon(r) = canon(p).

## Statements in Lean

`scratch/Stat.lean` writes the seven statements again with `Cod`, `srcT`, `prt`, `cLt` opened; exit 0; axioms propext, Classical.choice, Quot.sound.

| Name | Verdict |
|---|---|
| `unique_reading` | Theorem U: any levels k, l of the model, equal values, p and q legal |
| `prs_rows` | Theorem A, first part: defined, and the rows are R₀(p) |
| `parse_value` | the source returned has the value of p. That it is legal is `srcT_leg`, for every U |
| `leg_can` | canon(p) is legal for legal p |
| `cod_print` | the Corollary. `prt` prints the canonical source, not p; NOTE-tapes says so |
| `cod_iff` | the canonical codes are exactly the tapes print(p), p legal |
| `cLt_print` | the order of the codes of p, q is the order of p⟨0⟩, q⟨0⟩ |
| `no_other` | U.6, with the free rest X after L, as in the text |
| `blocks` | U.5, with the lengths of the rests in place of "blocks with the same rows"; what U.6 and Theorem U need |

## Attack by computation

`scratch/attack2.py SEED LIMIT SECONDS` [computation]. My own program: definitions from `finite-paper/scratch/text.py`, and a reader that tries every way to read a tape and uses none of the lemmas. Sources are random, but chosen against U.5 and U.6: equal kids, kids that begin with other kids, raises before seeds, moves inside moves, words up to about seven links.

| | seed 21, sections up to 130 rows | seed 22, up to 300 rows |
|---|---|---|
| sections, longest | 291, 130 rows | 247, 299 rows |
| U.6: places inside a section, after its base, before a row 3 | 1527 | 1568 |
| … where the first row agrees with a beginning at a level 0–4 | 480 | 745 |
| … also T and the four rows | 150 | 218 |
| … also the renamed base | 96 | 149 |
| **a complete beginning (U.6 false)** | **0** | **0** |
| U.5: readings of the blocks, with a closed rest behind them | 2280 | 2412 |
| **… that differ from the true one (U.5 false)** | **0** | **0** |
| … that differ, rest not closed (allowed) | 258 | 1173 |
| tapes up to 150 rows with all readings listed: one reading, parser right | 285 | 101 |
| U.7: pairs of words | 20000 | 20000 |
| sections left after 60 s, not decided | 6 | 5 |

Errors: 0. Control: for one tape with nested kids the exhaustive reader finds 4 ways to read a kid; with "X closed" one is left. So the hypothesis is needed, and the program can see a second reading.

Limits: levels 0–4 only, random sources, no proof. An earlier version (`attack.py`) had no time limit for one section; its four long runs gave no output and were stopped, so they count for nothing. Its short run (seed 1, 38 sections) had 0 errors.

## Suggested texts

**ROADMAP.md**, old (once):
> proved without ranks (`cod_iff`, `unique_reading`) [Lean, not audited, N:unique-reading, file `NOTE-tapes.md`]

new:
> proved without ranks (`cod_iff`, `unique_reading`) [Lean, second reader N:audit-unique; N:unique-reading, file `NOTE-tapes.md`]

**ROADMAP-DETAILS.md**, old (once):
> `lanes/main/agents-2026-12-23/unique-reading/PROOF.md` [hand], `NOTE-tapes.md` there) [Lean, not audited]

new:
> `lanes/main/agents-2026-12-23/unique-reading/PROOF.md` [hand], `NOTE-tapes.md` there) [Lean, second reader of proof and statements `lanes/main/agents-2026-12-23/audit-unique/NOTE.md`]

## The page `lanes/main/weak-base/EXPOSITION.md`

One page with every result over RCA₀ up to this night (Mixed and Kruskal; closed sets; one named map), also those that came in while it was written: `clos-rest`, `min-finite`, `restriction-models`, `rows-cover`, `audit-combined-7`, `audit-combined-8`.

- Every theorem named on it was checked in Lean: `scratch/PageA.lean`, `scratch/PageB.lean`, written from the page by `scratch/mkpage.py`: 31 and 48 names, exit 0, at most the three standard axioms. Two files, because `RoadWeakBaseClosName` and `RoadWeakBaseFinTree` both define `WeakBase.tl`, so the modules of the two groups cannot be imported together.
- The wording of the statements was compared with the Lean statements for the main rows; for the parts of the long sentences it follows the heads of the modules and the notes of their second readers.
- Two additions to the head of `RoadWeakBaseMain` stand in its section 7 (`sig4`, `nat_true`).
- *(standard)* marks three facts from memory: IΣ⁰₂ gives BΣ⁰₂, ACA₀ gives both, RCA₀ does not prove that ω^ω is a well-order.
- The page has no second reader.

**ROADMAP.md**, old (once):
> as a statement this says nothing new, only its proof does. In words: `lanes/main/mixed/EXPOSITION.md`, section 5.

new:
> as a statement this says nothing new, only its proof does. In words: `lanes/main/mixed/EXPOSITION.md`, section 5. All results over RCA₀ (Mixed, Kruskal, closed sets, one named map), with what each needs and who has read it: `lanes/main/weak-base/EXPOSITION.md`.

**ROADMAP.md**, old (once):
> Not in it: points of iterates. Order with moving maps: see the table above.

new:
> Not in it: points of iterates. In words: `lanes/main/weak-base/EXPOSITION.md`, section 3. Order with moving maps: see the table above.

**lanes/main/mixed/EXPOSITION.md**, old (once):
> Note: `unique-reading/NOTE-tapes.md`, proof: `unique-reading/PROOF.md` | Lean | no second reader yet |

new:
> Note: `unique-reading/NOTE-tapes.md`, proof: `unique-reading/PROOF.md` | Lean | proof and statements: `audit-unique`, no error found; a session of the same model |
