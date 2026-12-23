# CROSS-ROOT: second audit of claims against the Lean statements

23 December 2026, Claude (Opus 5.6), subagent. Claim `2026-12-23-0135-claude-opus56-claims-audit-2`. Reading and checking only, no new mathematics. `ROADMAP.md`, other notes
and Lean modules were not edited. State audited: commit `cb5b239`, the fifteen commits after `0540772` that change CROSS-ROOT.

## Result

- **@ALL claims** (a claim is one statement of a paragraph with its theorem or theorems): **@OK match, @N are wrong or unclear** (section a). Two are wrong (A1, A3), one cites a theorem
  that does not show it (A2), five leave out a hypothesis (A4 to A8), seven are unclear (A9 to A15). No cited theorem is missing from the source.
- **@S sentences are overtaken** by later paragraphs (section b). No later paragraph contradicts an earlier theorem.
- **Axioms:** only `propext`, `Classical.choice`, `Quot.sound`, for all 73 new modules and for the 24 `Walk*` names the first audit left out (section c).
- **Not in the row:** commit `42f3a53` (`WqoCanon`) has neither a paragraph nor a NOTE; its lane was still at work.
