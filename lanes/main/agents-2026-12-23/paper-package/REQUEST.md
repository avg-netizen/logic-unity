# Request to an outside reader (draft; nothing has been sent, the user decides)

---

We ask you to check a proof of 25 to 30 pages. It is on paper, in ordinary mathematics, and complete in itself: the file `PROOF.md`. You need to know primitive recursion, induction and the usual coding of finite objects by numbers. You do not need to know our project.

**What is claimed.** RCA₀ is the usual weak base theory: computable sets, and induction for Σ⁰₁ formulas. KT(c,g,f) says: in every infinite sequence of finite trees built from one constant c, a symbol g with one place and a symbol f with three places, some tree embeds into a later one; it is a case of Kruskal's theorem. The text defines certain finite tables of numbers, the *canonical codes*, and a relation ≺ between them that a program decides. It claims that RCA₀ proves:

 (a) ≺ is a strict linear order on the canonical codes;
 (b) if KT(c,g,f) holds, no infinite sequence of canonical codes descends in ≺.

**What is not claimed.** That KT(c,g,f) is needed. That the definitions in sections 2 to 5 are the right ones for their purpose: the text says itself that the proof does not test this (section 15, point 1). We ask for no opinion on these two points, nor on the interest of the result.

**What we ask.**

1. *A verdict for each item* of the list in section 18: rebuild the step yourself, then write "right", "right with a gap" (what was missing, and how you closed it), "not rebuilt" (why), or "wrong".
2. *The first step that fails, or that you cannot follow.* Please give the first sentence that is false or unclear and, if you can, a counterexample. If you stop there, that is a useful answer.
3. *Are the definitions in sections 2 to 5 complete?* Is there an input for which you cannot tell from the text what the value is? If you like to program, section 5.6 has values to compare with.

Please do not repair silently: a gap that you closed yourself is what we want to hear about.

**What we keep back.** A formal version, checked by a computer, exists. Its names are in another file, which we have not sent, on purpose: we want to know whether the text on paper stands on its own. Please do not take the existence of the formal version as a reason to accept a step. If you have seen it, or earlier notes of the project, please say so.

**Who wrote it.** The text was written by an artificial intelligence, Claude (Opus 5.6). All readers so far were sessions of the same model. The last one rebuilt every step and found small gaps, which are now closed. After that, section 10 and the passages that serve it (1.4, 7.3, 7.4, 10.1 to 10.5, 11) were written anew, with a smaller hypothesis in (b); in this form they have been read once, by another session of the same model, which had seen the formal version before and found no wrong step. So yours would be the first independent reading.

**How the answer should look.** Plain text is enough:

> Reader: … (a person, or model and version). Seen before: … Time spent: …
> Item 1, totality: right / right with a gap / not rebuilt / wrong. Remarks: …
> … the same for items 2 to 11 …
> First step that fails or is unclear: … (or: none)
> Definitions complete: yes / no, namely …
> Final verdict: complete / complete after these repairs / incomplete, open steps: … / wrong, first false step: …

If you read only a part, please say which. Sections 1, 2 and 6 to 11 give claim (b) (of sections 3 to 5 only the definitions are used); sections 12 and 13 give claim (a) in addition.

---

*For us, not part of the request.* To be sent: `finite-paper/PROOF.md` alone, without `LEAN-NAMES.md`, `NOTE.md` or programs. The text names some other files of the project (point 5 of the claims, sections 15 and 17); they are not needed for the proof.
