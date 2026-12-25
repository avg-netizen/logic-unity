#!/usr/bin/env python3
"""Old and new page texts of paper-repairs (the reading of finite-paper/PROOF.md by another model, 25 December).
texts.py          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --apply  : writes the pages. For the main thread only.
Item 1: ROADMAP.md, 2: ROADMAP-DETAILS.md, 3: the pages mixed and weak-base, which say the same thing.
OPEN-TARGETS.md: no line; FINITE PROOF is not a target there, and the page does not name the paper proof."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
RM, RD = 'ROADMAP.md', 'ROADMAP-DETAILS.md'
MX, WB = 'lanes/main/mixed/EXPOSITION.md', 'lanes/main/weak-base/EXPOSITION.md'
T, DONE = {}, []
T['1'] = [
(RM, "for the weak-base result only the independent reader, see FINITE PROOF;",
     "for the weak-base result only a second reader of the last small repairs of the paper proof, see FINITE PROOF;"),
(RM, "**Missing:** an independent reader (decision 9; all readers so far were sessions of one model);",
     "**Missing:** a second reader of the small repairs of 25 December in the paper proof;"),
(RM, "For the independent reader: a shorter text with instructions [hand, N:finite-paper; read once by a session of the same model, N:paper-read], and the list of definitions in N:audit-final, section 4.",
     "**The independent reading (decision 9)** was done on 25 December on a shorter text for the well-order from KT(c,g,f) and the linear order [hand, N:finite-paper]: one reading by another model, with the text alone and without sight of the Lean version, about 3 minutes by its own account; a verdict for each step, no false step, \"complete after the listed repairs\" (`lanes/astra/R-finite-proof-read/REPLY.md`). The repairs, a few short inductions and quantifiers, are in the text; nobody but the session that entered them has read them. The longer text for the whole chain has not been read by another model. List of definitions: N:audit-final, section 4."),
(RM, "met by `kt_cod_prv` and `lin_prv`; the paper proof still needs its independent reader (decision 9).",
     "met by `kt_cod_prv` and `lin_prv`; the paper proof has had its independent reading (decision 9), its last repairs have not been read again."),
(RM, "| 1 (4). Shall Astra read the paper proof of FINITE PROOF? | yes; nothing sent yet |",
     "| 1 (4). Shall Astra read the paper proof of FINITE PROOF? | answered yes; read on 25 December: complete after small repairs (`lanes/astra/R-finite-proof-read/REPLY.md`), which are made (N:finite-paper, section 6) |"),
]
T['2'] = [
(RD, "an outside reader for the paper proof (FINITE PROOF);",
     "a second reader of the last small repairs in the paper proof (FINITE PROOF);"),
(RD, "on 23 December this was done by sessions of the same model, see below; the reader independent of the proof is still missing).",
     "on 23 December this was done by sessions of the same model, see below; another model read only the shorter text, on 25 December, see below)."),
(RD, "`lanes/main/agents-2026-12-23/paper-read/NOTE.md`; the independent reader of decision 9 is still missing]:",
     "`lanes/main/agents-2026-12-23/paper-read/NOTE.md`; read once by another model on 25 December, next paragraph]:"),
(RD, "It leaves out the upper side (Kruskal ⇒ KT(Σ)) and the covering of tapes; for these the older text stays the reference.\n",
     "It leaves out the upper side (Kruskal ⇒ KT(Σ)) and the covering of tapes; for these the older text stays the reference.\n\n"
     "**The independent reading, 25 December** (`lanes/astra/R-finite-proof-read/REPLY.md`; Astra by our setting, by its own account OpenAI GPT-6 (Codex)): one reading of the shorter text by another model, which had the text and the request alone and had not seen the Lean version or earlier notes; about 3 minutes by its own account. It gives a verdict for each of the 11 items of section 18: seven right, four right with a gap; no false step, no counterexample; \"complete after the listed repairs\". The gaps: two short inductions that were used without being named, the quantifiers of one induction, and a statement on an infinite sequence that has to be written with its graph. We checked each point; the repairs are in the text and need no induction beyond Π⁰₁ (`lanes/main/agents-2026-12-23/finite-paper/NOTE.md`, section 6). Definitions, order and hypothesis are unchanged. Nobody but the session that entered the repairs has read them, and the reading says nothing about the longer text.\n"),
]
T['3'] = [
(MX, "- *No outside reader has gone through it,* neither through the Lean definitions nor through the paper proof. By a decision of the project the paper proof may be used, with its grade, but counts as complete only after an independent reader has checked every arrow.",
     "- *No outside reader has gone through the Lean definitions.* The short paper proof (`finite-paper/PROOF.md`) was read once by another model, on 25 December: no wrong step, complete after small repairs; the repairs have not been read by a second reader."),
(MX, "| `finite-proof-audit`, `-second`, `-third`; no wrong step found |",
     "| `finite-proof-audit`, `-second`, `-third`; no wrong step found. The second text: `paper-read`, `read-section-10`, and once another model (`lanes/astra/R-finite-proof-read`), no wrong step, small repairs |"),
(WB, "with the smaller case (c, g, f) as the hypothesis, not read by an outside reader yet;",
     "with the smaller case (c, g, f) as the hypothesis, read once by another model on 25 December (no wrong step, complete after small repairs, which have no second reader yet);"),
(WB, "its section 18 has instructions for an independent reader. Such a reading is what is missing most.",
     "its section 18 has instructions for an independent reader. One such reading, by another model, was done on 25 December."),
(WB, "no outside reader has gone through any of this.", "no outside reader has gone through any of this, except one reading of the short paper proof named in section 2 by another model."),
]
if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; ks = [x for x in a if x != '--apply'] or [k for k in T if k not in DONE]
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
