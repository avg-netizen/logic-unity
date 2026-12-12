# Codex Continuation Brief — logic-unity (`work/unity-transfer-20261211`)

Authorized session: `01a2629e-d9d7-7390-a3cb-ef88a82e21c5` (`gpt-6.3-astra`, high effort, tmux session `lefttosolve`, pane `%20`, TTY `/dev/pts/15`).
Active git worktree: **`projects/logic-unity-transfer`** (branch **`work/unity-transfer-20261211`**, currently at `0e2f171`, branched cleanly from `9095b2a`).

## User constraints (strict)

1. **Models & collaborating subagents:** Main session runs **GPT-6.3-Astra high**; collaborating **6.3 Astra (high)** and **6.2 Sol (xhigh)** subagents are authorized with disjoint file ownership and focused scopes.
2. **Lean 4 kernel verification is mandatory for proved math claims.** Anchor universal mathematical theorems in Lean 4 under `projects/logic-unity-transfer/lean/LogicUnity/` (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
   - **Use the pinned transfer verification gate every round:** Register new theorem declarations in `lean/verification/transfer/AxiomAudit.lean` (and `LogicUnity.lean`) and run:
     ```sh
     python3 lean/verification/check_formalization.py --transfer --receipt lean/verification/results/transfer.json
     ```
     plus `pytest -q tests` when Python tests are touched. Keep hand-proof vs. kernel-checked grades completely honest.
3. **Track D is closed; Track B is parked.** Per user directive (2026-12-11 19:20 CST), cleanly wrap up immediate II-6 / dim-4 Collatz loose ends (1–2 rounds max), then direct primary effort (~75–80%) toward the **broader I-1 programme** (patterns of embeddings as an ultrafinestructure for large cardinals and computable well-orderings: breaking the $\mathrm{SVO}$ wall on the embedding-pattern side to Big Veblen / Bachmann–Howard, global well-foundedness/calibration of `p_BO`, and an intrinsic Lean-formalized "patterns of embeddings" framework bridging reflection, Laver/embedding algebras, and finite iterated-embedding / extender patterns).
4. **Workspace isolation:** Work strictly inside `projects/logic-unity-transfer/`. Read `projects/inverse/logic-lineages/` (at `0b62da0e`) and `projects/logic-unity/` read-only; never edit upstream read-only repos or disturb other worktrees.
5. **Local commits only:** Commit each completed round cleanly on `work/unity-transfer-20261211` in `projects/logic-unity-transfer`; do not push to remote unless explicitly asked by the user.
6. **Stop cleanly on real limits:** If a real usage limit, login gate, or permission block occurs, leave it visible; do not work around it.

## Anti-drift & charter discipline (STRICT)

Follow `CHARTER.md` §2: every result must be a genuine **DEFINITION**, **CONSTRAINT**, **CALIBRATION**, or Lean formalization of one. Explicitly enforce the post-`9095b2a` drift audit:
- **ZERO effort on finite-move `p_init` trace extensions** (banned unless proving an all-move / global structural invariant).
- **ZERO effort on incremental single-exponent IV-6 cutoff grinding** — aim for uniform closure or general structural theorems.
- **Check pinned `logic-lineages` (`0b62da0e`) BEFORE building new reflection lemmas** so we never duplicate theorems already proved upstream (e.g., `IV6SubSquareCapMatching.level_two_limit_closed`).
- **Focus 2–3 deep fronts per round** rather than scattering thin increments across 5 fronts; avoid dimension-5 Collatz work until real dimension 4 is completely settled (or an all-dimension structural mechanism emerges).
- If two consecutive rounds on a sub-front yield no genuine DEFINITION/CONSTRAINT/CALIBRATION advance, record the exact obstruction and pivot.

## Per-round closeout

At the end of each completed round:
1. Update the track round note (`tracks/<track>/notes/<X>-Rnnn.md`), `CONJECTURES.md`, `BRIDGES.md`, `WORKLOG.md`, `PROGRAMME.md`, `README.md`, and `lean/verification/README.md` as appropriate.
2. Run `python3 lean/verification/check_formalization.py --transfer --receipt lean/verification/results/transfer.json` (and `pytest -q tests`) and commit cleanly locally on `work/unity-transfer-20261211`.
3. Write `projects/logic-unity/supervisor/codex/runtime/PROGRESS.json` with:
   ```json
   {
     "round_id": "<round_id from prompt>",
     "track": "A | C | cross",
     "advance": true,
     "summary": "<one-line concrete result>",
     "checkpoint": "<repo-relative path in logic-unity-transfer>"
   }
   ```
