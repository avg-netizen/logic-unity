# T2-import report (2026-12-12)

Both parts are done. The mirror metadata now describes openai/math at `0a7d702b` (379 families, 748 manuscripts) and validates. Q988 and Q603 are both filed as candidate positive answers conditional on family 382, upstream review "unchecked".

Nothing here is Lean-checked. No Lean was built, no axioms were printed, no Comparator run was made. Every mathematical statement below is a reading argument from the named sources.

Paths are relative to `projects/`. `M` = `inverse/inquiries_external/openai-math`, `U` = `M/updates/2026-12-12`.

## Two things that differed from the brief

- **`M/upstream/` was already at `0a7d702b` when I started.** Its files are dated 16:36 local and the mirror README had a 16:37 paragraph saying so. I did not fetch, fast-forward or edit it. It is clean, equals `origin/main`, and has the same index as the dated clone in `U/upstream`. The October commit is still in its history, which the documented rebuild needs, so I ran the rebuild against `M/upstream/` (the script's fixed input) and used the dated clone only as an identity check.
- **The documented script misparsed the new snapshot.** Upstream now writes `<a name="family-NNN"></a>` before the headers of families 379–384. `catalogue.py` matched headers only at line start, so its first run gave 373 families and put 27 manuscripts under 378. I kept that output in `U/archive/first-run-anchor-misparse/` (marked not for use), archived the unmodified script in the baseline, changed the one header pattern to accept the optional anchor, and reran. October input parses as before; the file manifest was identical in both runs.

## Part 1: what the import did

Procedure, following `updates/2026-10-17/README.md`:

1. `U/refresh.py baseline`: archived 85 files under `U/baseline/` (`U/BASELINE.json`): the October receipt, catalogue, manuscript list, file manifest, index, claims, checks, retraction manifest, both mirror notes, `catalogue.py`, the October thesis comparison, and all 73 upstream files the update modified (71) or deleted (2), recovered from the October commit's Git objects and checked against the October manifest. Also wrote `U/UPSTREAM-DIFF.txt` (89,606 paths: 89,533 A, 71 M, 2 D).
2. `M/catalogue.py --previous-import-dir U/baseline/...`: rewrote `M/IMPORT.json`, `catalogue.json`, `manuscripts.csv`, `files.jsonl`, `INDEX.md`. This is the step the October refresh used; 89,604 new or changed files were hashed, the rest reuse October hashes.
3. `U/refresh.py changes`: `U/MANUSCRIPT-CHANGES.json`.
4. `U/refresh.py reproduce`: `U/REPRODUCIBILITY.json`; the documented `--reuse-file-manifest` command reproduces all five outputs byte for byte.
5. `U/validate.py`: `U/VALIDATION.json` (passed, 0 errors, 161 local links), `U/PROGRAMME-REFERENCES.json`, and `M/CHECKS.json`.

Result:

| | October (`1581d4cb`) | December (`0a7d702b`) |
|---|---|---|
| Families | 372 | 379 |
| Manuscripts | 719 | 748 |
| Tracked files | 133,956 | 223,487 |
| Tracked bytes | 2,214,297,896 | 2,909,947,537 |
| Lean files | 122,876 | 211,642 |
| Families with a Lean scope document | 242 | 252 |

- Seven new families, 378–384; 29 added manuscripts (1 in 079, 1 in 378, 7 in 379, 2 in 380, 6 in 381, 8 in 382, 3 in 383, 1 in 384).
- No manuscript PDF modified or deleted, none removed from the catalogue, no new withdrawal. The three October withdrawals and 27 retained editions still verify.
- Three title changes are markup only (003, 138, 377). Families 032, 079 and 109 gained Lean scope documents; 079 was retitled.
- Of the 32 OpenAI references in B15–B19, 31 files are byte-identical to October. The one change is inline-formula markup in the withdrawal notice of the family 032 eightfold paper.
- Upstream `lean/formalization.yaml` still reads "Partial progress." and `review.status: unchecked`.

### Skipped

- **Paid embedding or model APIs:** no documented step calls one, so nothing was skipped on that ground. `screen.py` has no network or API call (checked by text search), but it was not part of the October refresh and rewrites the frozen October 6 screen files, so I did not run it. **The seven new families have not been screened against the question catalogue or the vault.**
- **Shared registry** (`inverse/inquiries_external/mirror_registry.py` and its database): outside my write area, and its sync deletes stale rows. Not run. The 29 new PDFs are unregistered; the two snapshot-registry tests were not rerun.
- **Programme notes B15–B19 and agent-workspace records:** outside my write area. Not edited, not re-read.
- **Lean build, Comparator run, proof review:** none.

### Files changed or created in the mirror

- Rewritten by the documented rebuild: `M/IMPORT.json`, `M/catalogue.json`, `M/manuscripts.csv`, `M/files.jsonl`, `M/INDEX.md`.
- Edited: `M/catalogue.py` (one pattern, one comment), `M/README.md` (frontmatter, status paragraph, counts, pointers), `M/VAULT-CONNECTIONS.md` (one addendum paragraph), `M/CHECKS.json` (written by the validator), `M/CLAIMS.json` (part 2), `U/README.md` (a refresh addendum inserted above the earlier comparison record, which is kept as written).
- Created: `M/question-snapshot-2026-12-12.json` and, in `U/`: `refresh.py`, `validate.py`, `file_candidates.py`, `BASELINE.json`, `baseline/`, `archive/first-run-anchor-misparse/`, `UPSTREAM-DIFF.txt`, `MANUSCRIPT-CHANGES.json`, `REPRODUCIBILITY.json`, `PROGRAMME-REFERENCES.json`, `VALIDATION.json`.

Pre-change copies of every edited or rewritten file are in `U/baseline/`. `M/IMPORT.json` carries the script's fixed method string "git fetch; fast-forward; …"; this session did neither.

## Part 2: the two verdicts

What family 382 supplies at this commit:

- **Complex Schanuel.** Manuscript `preprints/Schanuels-conjecture-December-11-2026`, theorem "Schanuel's conjecture" (`build/main.tex` line 155): for z ∈ ℂ^m, trdeg_ℚ ℚ(z, e^z) ≥ rk_ℚ z. Lean statement: `lean/ComparatorChallenges/Schanuel.lean`, `theorem schanuel (n : ℕ) (z : Fin n → ℂ) (h : LinearIndependent ℚ z) : n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z)))`, ending in `sorry` as a challenge file. The solution module `lean/OAI/NumberTheory/Transcendence/Schanuel.lean` restates it and refers to `Schanuel.Conjecture.holds`. Not built here.
- **Decidability of (ℝ, <, +, ·, exp).** Manuscript corollary "The real exponential field" (`build/main.tex` lines 354–378) only. `lean/docs/382.md` says the Comparator statements "do not state decidability of the real exponential field". The proof restricts the theorem to real tuples and cites Berarducci–Gallinaro, arXiv:2603.08365v3, Theorem 14.4. That is the same paper the catalogue's Q988 status note already cites as Schanuel-conditional. I did not read it or Macintyre–Wilkie 1996.

### Q988: reduction holds (sufficient direction). Filed.

Take a formula over event letters p₁…p_n. Use one real variable per state description, replace P(α) by the sum over the descriptions satisfying α, add nonnegativity and total mass 1, and quantify existentially. The formula is satisfiable in some probability space exactly when that existential sentence holds in (ℝ, <, +, ·, exp). So a decision procedure for the real exponential field decides Q988's problem, with no real-number oracle.

Gaps:

- Sufficiency only. Nothing shows that deciding these formulas would decide the real exponential field, so the question could have an answer that avoids Schanuel.
- No complexity bound; the reduction is exponential in n.
- The needed corollary is outside Lean; only complex Schanuel has a Lean statement.
- The source paper's §7 and §2.1 are not held locally (only the Collection 10 entry is). The comparison uses the retained question text, which fixes terms and semantics.
- The Schanuel proof itself was not reviewed.

### Q603: reduction holds, reaches complex Schanuel directly, and covers the stated generality. Filed.

Source read in `thesis-catalog/texts/papers/collections-c8edf8ffd8db6ff0.txt.gz` (Chistikov–Kiefer–Murawski–Purser, *The Big-O Problem*, LMCS 18:1).

- Theorem 8.1: for a weighted automaton over (ℚ≥0, +, ×) and states s, s′ with both support languages bounded (inside w₁\*···w_m\*), big-O is decidable subject to Schanuel's conjecture. No ambiguity hypothesis. This matches the retained question.
- The conjecture is used only as decidability of Th(ℝ_exp): §8.1 states it in complex form and cites Macintyre–Wilkie; Lemma 8.11 gives real-exponential sentences; Lemma 8.14 decides them; Lemmas 8.15 and 8.16 are reductions with no further assumption.
- Chain: complex Schanuel (family 382 theorem; the §8.1 statement and the upstream Lean statement agree) ⇒ real Schanuel by restriction ⇒ Th(ℝ_exp) decidable (Macintyre–Wilkie, published) ⇒ Theorem 8.1 (published). The family's decidability corollary is not needed separately.

Gaps:

- Rests wholly on the family 382 Schanuel proof, unreviewed and unbuilt.
- Decidability only; no complexity bound.
- I read the statements and proof outline, not the proofs of Lemmas 8.6–8.16.
- **Q602 is not answered.** Polynomial ambiguity stays open with or without the conjecture (the paper's Theorem 9.2 covers finite ambiguity only).

### Where the records are

- `thesis-catalog/research/openai-math-2026-12-12.md` (new): the comparison note, same form as the October one.
- `thesis-catalog/research/openai-math-2026-10-06.md`: one addendum paragraph pointing to it (pre-edit copy in `U/baseline/`).
- `M/CLAIMS.json`: records `TH-988` and `TH-603` appended (52 records), relationship `conditional_statement_match`, with `source_commit`, `candidate_answer: positive_conditional_on_family_382` and `upstream_review_status: unchecked`; a `december_2026_addendum` header key. The 50 earlier records are unchanged (validator-checked).
- `M/question-snapshot-2026-12-12.json` (new): exact retained text and section records for 603 and 988.

Not touched: `thesis-catalog/data/` (question status notes, resolution ledger; both hash-identical to the October baseline), `open-problems-catalog/`, its exporter.

## For the owner to decide

1. **Public catalogue wording.** The status notes for Q988 and Q603 still say no unconditional solution was found. That is accurate as dated. Whether to add a "candidate answer conditional on openai/math family 382, unchecked" line to `questions.json` and re-export is yours; I changed neither.
2. **Screen the seven new families.** Families 378 (ETH false), 379 (VP ≠ VNP, ω = 9/4), 380 (strongly polynomial LP), 381 (smooth 4D Poincaré false), 383 (abc, Bombieri–Lang) and 384 (GRH for Dedekind and Hecke L-functions) are exactly the kind of hypotheses other catalogue questions are conditional on. Only the two questions named in the brief were checked. Running `screen.py` would need an output location that does not overwrite the frozen October 6 screen.
3. **Programmes B15–B19 and the matrix-multiplication notes.** Not reconciled with 378–384. Lean scope 107 now claims ω(F) = 9/4 exactly over every field, and its `MatrixMultiplication` Comparator challenge was replaced by `MatrixExponent`; the 107 section of `VAULT-CONNECTIONS.md` describes the October files.
4. **Registry sync** for the 29 new PDFs.
5. **The `catalogue.py` change.** One pattern; the original is at `U/baseline/.../catalogue.py`.
6. **The duplicate clone** `U/upstream` (about 4.2 GB with `.git`) now matches `M/upstream` exactly. Left in place. Run from inside the mirror, `git status --short .` printed `?? ./`, so the parent also decides what of this directory gets tracked.

## Process notes

- Bash `cp` was refused in this session although it is on the lane's allow-list. Archive copies were made by `U/refresh.py` with Python into new paths; nothing was overwritten by a copy.
- No commit, add, push or fetch. No deletion.

## Single next step

Screen families 378–384 against the question catalogue for other entries recorded as conditional on ETH, GRH, abc or VP ≠ VNP, writing to a new dated output rather than over the October screen.
