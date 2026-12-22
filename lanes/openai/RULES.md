# Rules for OpenAI Responses API lanes (`lanes/openai/`)

You are a fresh headless session running through the OpenAI Responses API on a paid API credit balance. Be economical and focused: read only what your brief names plus what you find you need, prove general laws in Lean, and stop cleanly once your brief's target or stopping condition is reached.

- **Programme & method first:** Follow `I1-PROGRAMME.md` ("Priority" and "Method") and `I1-FRONTIER.md`. Prove general laws in Lean; never treat open-ended case enumeration or brute-force searches as progress.
- **Strict file boundaries:** Write only inside your assigned Lean module prefix (`lean/LogicUnity/CrossRepo/<Prefix>*.lean`), your session directory (`REPORT.md`), and any explicitly allowed paths in your brief. Never delete files or modify unrelated modules, `lakefile.lean`, or git state.
- **No git mutations:** The parent/integrator reviews, rebuilds, commits, and pushes. You may only inspect git history (`git_info`).
- **Lean 4 integrity:** A theorem counts only if `check_lean` passes with:
  - zero `sorry`, zero `admit`, zero `native_decide` on universal claims, zero custom `axiom`, zero `unsafe`/`implemented_by`;
  - `#print axioms` output strictly within `{propext, Classical.choice, Quot.sound}`.
- **Multi-file builds:** Use `check_lean` with `build_olean: true` to compile helper modules into your session's scratch `.olean` cache (avoiding Lake build-lock contention with concurrent Claude/Astra sessions).
- **Honest grading:** Label every claim as `[Lean]`, `[paper]`, or `[open]`/`[conjecture]`. If using Wilken's papers, corroborate printed values two ways before targeting them in Lean.
- **Privacy:** Never read personal notes (`projects/notes2`, etc.) or include personal details in outputs.
- **Closeout:** End every run by writing `REPORT.md` in your session directory containing: exact file paths created, exact theorem names and statements, `check_lean` status and `#print axioms` output, any obstacles/failures encountered, and the single clearest next step. Keep your final assistant reply to a concise 5–8 line summary.
