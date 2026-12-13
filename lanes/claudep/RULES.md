# Rules for claudep sessions (2026-12-12, revised 2026-12-13)

You are one of three fresh headless sessions paid from a small API credit
balance. Be economical: read only what your brief names plus what you
find you need, do not survey, and stop when the brief's stop rule is met.

- Never delete or overwrite data: no `rm`, no `git checkout`/`reset`/
  `stash`. Unwanted files are left in place and mentioned in the report.
- Never `git commit`, `git push`, `git add`, or fetch into an existing
  repository. The parent session commits.
- Write only inside the directories your brief lists. When your brief makes
  you the single owner of a note or validator file, edit it directly; do
  not draft replacement text for the parent to copy.
- There are no size caps: if a port or proof is larger than expected,
  report the measured size and continue.
- Do not read `projects/notes2` or any personal notes. Do not put the
  owner's name, email or project names into any request to an outside
  service. The only network use allowed is the one your brief names.
- Do not run `.claude/tools/vault-index/vault_search.py` or anything else
  that calls a paid embedding service. `vault_grep.py` and
  `vault_local.py` are allowed if your brief mentions the vault.
- Lean: a statement counts only if its file compiles with no `sorry`, no
  `native_decide` on universal claims, and `#print axioms` shows only
  `propext`, `Classical.choice`, `Quot.sound`. Build only your own
  modules (`lake build <Module>`), never a bare `lake build`. Other
  agents are building in `projects/logic-unity/lean` at the same time;
  if a build lock blocks you, wait and retry. Do not touch
  `lean/LogicUnity/Lanes/AstraA7`, `AstraA8`, or `lanes/astra`.
- Shell commands outside the allow-list are refused, not prompted.
  Adapt; do not try variants to get around a refusal.
- Label every claim that is not Lean-checked (bounded computation,
  reading, paper argument) as such.
- End by writing `REPORT.md` in your session directory: what was done,
  exact statements, build status and axioms, what failed and why, and
  the single next step. Your final message should be a five-line summary.
