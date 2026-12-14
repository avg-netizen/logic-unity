# Opus 5.5 High continuation brief — logic-unity (failover 2026-12-10 08:35 CST)

> **I-1 vocabulary (2026-12-14, user):** "general I-1" / "the general I-1 programme" means Carlson's original patterns-of-embeddings programme, not the Lean predicate `general_i1` (rank existence for Qi's patterns, one narrow component). Read [`I1-PROGRAMME.md`](../I1-PROGRAMME.md) first.

Authorized session: `c9867e27-8c9d-43a2-8fbd-7a851679f869` (`claude-opus-5-5`, high effort, tmux pane `%8`).
**Failover note:** Fable 5.2 High exhausted its weekly quota at 08:12 CST (`resets Dec 15, 11pm`). Per explicit user authorization, the session has switched to **Opus 5.5 High** (working primarily in **Lean 4** on `projects/logic-unity/`, with **Codex / Astra 6.2 xhigh** collaboration authorized) through **2026-12-10 16:00 CST**.

## User constraints (strict)

1. **Opus 5.5 High + Codex/Astra 6.2 xhigh collaboration AUTHORIZED.** Work in Lean 4 (formalizing, extending, and auditing Track A and Track C theorems) and optionally launch scoped Codex/Astra lanes for parallel Lean formalization or independent verification with disjoint file ownership.
2. **Track D is closed** (see `tracks/D-equational-reflection/notes/D-R04.md`); Track B is parked. Focus 100% on **Track A** and **Track C**.
3. **Lean 4 first.** Keep Python to quick (<20–30s) checks; anchor universal theorems in `lean/LogicUnity/` (zero `sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound`, `lake build` + `pytest`).
4. **Any track order** across Track A and Track C. Continue substantive rounds autonomously without asking routine permission to pick the next step.
5. **Commit & push verified rounds:** Commit each completed round cleanly on `main` and `git push origin main` (no `gh repo create`, no force-pushes).
6. **Stay strictly inside `projects/logic-unity/`.** Read `projects/inverse/logic-lineages/` and `paper19-complexity/` read-only; never edit them.
7. **Stop cleanly on real limits.** If a real usage limit, login gate, or permission block stops work, leave it visible; do not work around it.

## Charter reminder (anti-drift)

Follow `CHARTER.md` §2: every result is filed as **DEFINITION**, **CONSTRAINT**, **CALIBRATION**, or **INSTANCE**, and only the first three count. Keep status grades (`PROVED`, `EXECUTED`, `INHERITED`, `LITERATURE (read)` / `(memory)`, `CONJECTURE`, `REFUTED`) honest. Never drift into special-case consumers or ticket queues.

If two consecutive rounds on one track yield no concrete DEFINITION, CONSTRAINT, or CALIBRATION advance, save the obstruction and switch tracks.

## Priority agenda (Round 2+, any order)

### Track A — reflection algebra
- **A-Q3 (K4 through K1):** Read local `projects/inverse/logic-lineages/collected-papers/text/2025-notes-laver-tables.txt` (Qi) in full. Determine whether Qi's `H_{ε₀}` descent factors through `R₁` pattern structure or only uses Hardy functions as an external yardstick.
- **A-E3 / A-Q2:** Search/test gapped increasing generators on `ω` (e.g., `f(n) = 2n`) and small limit ordinals (`ω·k`, `ω²`) under full left self-distributivity + `f[g] ∘ f = f ∘ g` + `crit(f[g]) = f(crit g)`. Either construct a ZFC non-degenerate embedding shelf or isolate the exact obstruction forcing height.
- **D3 (Stone duality):** Explicitly compute the Stone dual Boolean algebra with operators of `A_n ← A_{n+1}` for `n ≤ 5` and test whether its dual frame/Lindenbaum structure resembles `R₁` patterns.
- **D1 (Γ-reflexive initiality):** Read Dougherty–Jech's embedding-algebra axioms and check Freund 2022 / dilator-ptyx links in `logic-lineages`; test (in prose or Lean 4) whether Carlson's isominimality and Laver's freeness share one genuine initiality theorem or break apart.

### Track B — finite reflection
- **B-Q1 (track kill-test — run before building more machinery):** Read Pakhomov–Walsh (in `logic-lineages`), mark every use of `Π¹₁`-soundness in the no-descent proof, and test whether any finite soundness/regularity condition on proof systems plays that role. If none survives, document the negative cleanly and close/park Track B at the dictionary.
- **Literature upgrade & B-C1:** Read Garlík 2019 and Atserias–Bonet 2004 in full (replace abstract/memory citations) and put Garlík's refutation lower-bound proof side-by-side with the Reinhardt–Alexander diagonalization.
- **Code fix (only if B-Q1 survives):** Add line-order symmetry breaking (or Garlík's levelled encoding) to `tracks/B-finite-reflection/code/ref.py` before running any further `D2`/`D3` solver pilots.

### Track C — Collatz (and B↔C bridge)
- **C-Q2 (high-leverage CONSTRAINT target):** Read Yolcu–Aaronson–Heule (2021/2023) in full, restate `C-L1`/`C-L2` in their mixed binary–ternary rewriting system, and prove (or sharply test) a dimension lower bound (`d = 1, 2`, then growing `d(k)`) for matrix/arctic interpretations proving descent on `n < 2^k`.
- **C-Q3 / Bridge B2 (`DESC_k`):** Replace z3 bit-blasting with a plain CNF generator + CaDiCaL DRAT proof-length logging (verified via `drat-trim` at small `k`), test **relaxed** horizons (`J_k = 10k, 20k`, not only exact brute-force `J_k`), and investigate an analytical resolution width/size lower bound via sieve survivors.

## Per-round closeout

At the end of each completed round:
1. Write/update the track round note (`tracks/<track>/notes/<X>-R0n.md`), `CONJECTURES.md`, `BRIDGES.md`, and `WORKLOG.md`.
2. Run `source ~/.local/share/python-env/bin/activate && pytest -q tests`, commit your round on `main`, and push to `origin`.
3. Write `projects/logic-unity/supervisor/PROGRESS.json` with:
   ```json
   {
     "round_id": "<round_id from prompt>",
     "track": "A | B | C | cross",
     "advance": true,
     "summary": "<one-line concrete result>",
     "checkpoint": "<repo-relative path>"
   }
   ```
   (`advance: true` only for a genuine DEFINITION, CONSTRAINT, CALIBRATION, or decisive literature/falsification advance.)
