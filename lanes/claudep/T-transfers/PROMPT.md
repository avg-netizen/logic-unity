Read `/home/other/storage/projects/palace2/projects/logic-unity/lanes/claudep/RULES.md` first and follow it.

# Task: refresh the openai/math mirror and decide what, if anything, transfers

You are in `/home/other/storage/projects/palace2/projects`. Relevant places:
- `inverse/inquiries_external/openai-math/` — a mirror of https://github.com/openai/math, current only to upstream commit `1581d4cb` (October 12). Its `README.md`, `INDEX.md`, `VAULT-CONNECTIONS.md` describe it; `updates/2026-10-17/` is the last refresh.
- `inverse/logic-lineages/` — a catalogue of open problems (`OPEN-PROBLEMS.md`, `notes/original-problem-status.md`).
- `logic-unity/` — research tracks; Track C is Collatz (`tracks/C-collatz/PROGRAMME.md`), `CONJECTURES.md` holds the register.

The owner reports that upstream has since added a number-theory drop, including a "Family 382" proof of Schanuel's conjecture, and passed on a supervisor's reading of three possible touchpoints:
1. Schanuel, if the proof survives audit, gives by Macintyre–Wilkie (1996) decidability of the real exponential field. The supervisor thinks this is unrelated to Lineages' open DCF₀ entry (III-6) and Vaught entry (I-5).
2. Effective abc / p-adic Schanuel does not solve Collatz but can tighten effective bounds on Collatz cycles (cycle equations are S-unit equations); peripheral to Track C's termination-order programme.
3. Earlier openai/math entries on choiceless ZF symmetric extensions (e.g. the Partition Principle not implying AC) share machinery with Lineages' I-3 (Reinhardt cardinals), at far weaker strength.
The owner's standing instruction is that headline results in this repository are treated as trustworthy inputs, while their audit status is still recorded.

Steps:
1. Network (the only network use allowed): `git clone --depth 1 https://github.com/openai/math inverse/inquiries_external/openai-math/updates/2026-12-12/upstream` (a new directory; do not touch the existing `upstream/`). Record the commit.
2. Compare the new `CONTENTS.md`/`README.md` with the existing `upstream/CONTENTS.md` and list the families added since October 12, one line each (id, title, claim, whether a Lean artifact is included). Write this as `inverse/inquiries_external/openai-math/updates/2026-12-12/README.md`. Do not run the mirror's import scripts or change its other files.
3. Read the Schanuel family's statement and stated status (full conjecture or a case? audit or formalization state?) and any other new or old family that bears on logic, set theory, model theory, proof theory, Laver tables/left-distributive algebras, ordinal analysis, or Collatz.
4. For each of the three touchpoints, and for anything else you find, give a verdict against the actual text of the Lineages entry or Unity track concerned (use Grep on `OPEN-PROBLEMS.md`, `notes/original-problem-status.md`, `CONJECTURES.md`, `tracks/C-collatz/PROGRAMME.md` for terms such as Schanuel, exponential, o-minimal, decidab, abc, cycle, symmetric, Reinhardt, choice; read only the matching entries): (a) answers a stated question, (b) supplies a usable lemma — state it exactly and say where it plugs in, (c) no transfer — say why in one sentence. For the Collatz touchpoint, write the precise cycle-bound statement that effective abc or Baker-type bounds would give, and say whether Track C contains any statement about cycles for it to improve.
5. If the owner's vault is relevant to a verdict you may consult it with `python3 .claude/tools/vault-index/vault_grep.py "<pattern>"` from `/home/other/storage/projects/palace2` (literal search only).

Stop rule: stop after the memo. Do not edit logic-lineages or logic-unity sources, and do not draft proofs.

You may write only in: `inverse/inquiries_external/openai-math/updates/2026-12-12/` and `/home/other/storage/projects/palace2/projects/logic-unity/lanes/claudep/T-transfers/` (your REPORT.md goes there).
