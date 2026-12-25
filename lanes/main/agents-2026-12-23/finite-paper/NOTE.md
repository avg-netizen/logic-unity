# finite-paper: the finite proof on paper, for an outside reader

24 December 2026, Claude (Opus 5.6), subagent; section 1, first point, and section 6 of 25 December. The text: `PROOF.md` in this folder, grade [hand]. The older text (`../finite-proof-second/PROOF.md`) is unchanged.

## 1. What is weak or missing

* **Who has read the text.** On 24 December two sessions of the author's model (`../paper-read/NOTE.md`, the whole text; `../read-section-10/NOTE.md`, section 10 in its new form). On 25 December one reader of another model, once (section 6). **The repairs made after that reading have been read by nobody but the session that entered them.** Its author also wrote part of the Lean modules.
* The theorem does not test its own definitions (remark 1 of `../audit-finite-1/NOTE.md`). The program below tests them on examples, not in general. The equality with the library on ℕ is a theorem for the definitions in Lean (`Std.prs_std` and others), not for the wording of this text.
* Left out: the upper side of the chain (from a cited Kruskal theorem to KT(Σ)) and the covering of recognized tapes; for these the older text and `../finite-rest/NOTE.md`.

## 2. The older text: wrong or incomplete steps

* **Wrong: none found.**
* **Incomplete as a definition: the parser.** It has "Bl_{P₁}(…,…)" twice and "undo its renaming" without the numbers, so a reader without the library cannot check it or program it. The numbers are δ = (j′∸4)+|Bl| for the second piece and (o∸4)+|L(o)| for a kid; the undoing maps are now defined (5.1, 5.4).
* Only sketched there, written out now: a ≤ b ⇒ a+c ≤ b+c for notations (7.3), monotonicity of moves (8.6).
* Not needed: the condition "i is not a base letter of x" in (BL).

## 3. What is new in the text

Listed in its section 17. The main points: the half with KT(Σ) uses only sections 1 to 10 and is one paragraph (section 11); one recursion lemma instead of two; the pieces given to the parser have codes ≤ P, so no closed set of tapes is needed; the lemmas on scripts in the form of `../finite-scripts/NOTE.md`, section 3; linearity by canon(p)⟨0⟩ = tidy(p⟨0⟩), without the value of p.

## 4. Checks

* `scratch/text.py`: sections 2 to 5 programmed from the text, the parser included [computation].
  * Against earlier output of the library (`Sec2.log`, `Extra.log`): 250 sources, 254 lines (comparator on all pairs in each of the two lists, embedding of trees, tidy, tapes): no difference. Four deliberate changes of the definitions were each noticed.
  * Parser and canonical codes against the library (`Names.lean`, second part): 273 tapes (printed ones, tapes of sources that are not canonical, and tapes with one random change; at most 74 rows): the same source or "undefined", and the same answer to "canonical?", on each. 46 are recognized, 28 of them canonical.
  * On the sources: print(p) is a canonical code and canon(parse(print p)) = canon(p) for the 114 sources with at most 90 rows; 13.3, 14.1, 10.8, 12.3 without exception.
* `scratch/lemmas.py`: 55 statements of sections 7 to 12 on 6000 random rounds, no failure [computation]. Small objects only.
* `scratch/Names.lean`, first part: all 200 Lean names in section 16 exist (exit 0). That each theorem says what its step says was compared by the author only; some Lean statements have extra conditions on the form of a code (section 16 says so).
* All step numbers cited in the text exist (script).

## 5. Suggested text for the roadmap

**ROADMAP.md, row FINITE PROOF.** Old: "three readings found no wrong step, all by sessions of one model (decision 9 asks for an independent reader)."
New: "three readings found no wrong step, all by sessions of one model (decision 9 asks for an independent reader). For that reader there is a shorter, self-contained text with instructions [hand, not read by anyone yet, N:finite-paper]."

**ROADMAP-DETAILS.md, "The paper proof".** Old: "Not checked by anyone here: the proof of the cited Theorem 3.1; the size bounds in `CLOSE.md`, which the chain does not need. All readers were sessions of the same model."
New: the same, followed by a new paragraph: "**A shorter text for an outside reader, 24 December** (`lanes/main/agents-2026-12-23/finite-paper/PROOF.md`) [hand, not read by anyone yet]: over RCA₀, KT(Σ) makes the canonical codes a well-order, and they are linearly ordered without it. Self-contained, with the simplifications found in the formal version, the parser with all its numbers (the older text left some out), a table of recursions, a list of inductions, and a form for the verdicts of decision 9. The definitions were programmed from this text and agree with the library on the tested sources and tapes [computation]. It leaves out the upper side (Kruskal ⇒ KT(Σ)) and the covering of tapes; for these the older text stays the reference."

## 6. The reading of 25 December and the repairs

**The reading.** One reading by another model: Astra 6.3 high by our setting; the reply itself says OpenAI GPT-6 (Codex). By its own account it took about 3 minutes for reading, rebuilding and computing, had `PROOF.md` and the request alone, and had not seen the formal version or earlier notes. Verdict: complete after the listed repairs; no false step, no counterexample (`lanes/astra/R-finite-proof-read/REPLY.md`). Its program for the definitions is not on file.

**Our check of the reply.** Each gap and each remark was compared with the text, and each repair was proved again before it went in. All are justified, none is larger than the reply says, and none changes a definition, the order, the trees or the hypothesis. (Claude, Opus 5.6, subagent; a session of the author's model.)

| Reply | Where in the text | Justified? | Done |
|---|---|---|---|
| items 1, 9: uniqueness | 1.3 | yes. "Strong induction on \|x\|" did not say that all z of one size are meant, nor how a second function enters the formula | formula written out: for all z, b with \|z\| = r: (z,b) ∈ G ⇒ b = F(z) |
| items 4, 8, 9: terms of x⊕y | 10.3, 13.2 | yes. True for all sums, but used without proof | proved in 9.2 |
| items 6, 9: dead scripts | 12.7 | yes. 7.6 gives cnf = 0, not that the sum is [] | 12.5 (4) |
| items 5, 9: the sequence as a set | 11, 14.2 | yes. The value at n is found by a search without a bound, so the formula was not a test in the sense of 1.2 | convention in 1.2; formula with the graph in 11; 14.2 has a finite sequence, a number |
| item 10: comprehension | 11 | right as it stood | the two forms of the graph of (t_n) are named |
| item 9: skeletons | 12.6 | yes. The first claims compare two scripts, so the second needs a quantifier; the same for "sel commutes with f" | added |
| item 9: symbols in g^a(X) | 10.1, 10.4 | yes, a trifle | 1.4 |
| item 9: 17, point 11; 14.2 | outside the theorem | yes, missing in the list | in the list |
| item 9, first line of its table: 1.1 | list in 18 | yes, the other list is quantified, too | in the list |
| item 2: a sum that is not 0 | 7.4; also 9.3 | yes, only the reference was missing | references to 7.3 |
| item 3: the strict forms in 8.5 | 8.5 | already there: the strict forms use the same three objects, and the induction is for all triples with one sum | nothing |
| item 11: "the seed is < each move" read in both directions | 2.3 | the usual reading; the mirror image is what 8.1 says | nothing |

**Induction formulas.** Each is "for all …: a test", so Π⁰₁, and RCA₀ has induction for it:

| Repair | On | Formula |
|---|---|---|
| 1.3 | r (strong) | for all z, b: \|z\| = r and (z,b) ∈ G ⇒ b = F(z). F is p.r.; the step needs that the finite set S(z) has values in G, which the hypothesis and the totality of G give |
| 9.2 | x | for all y: each of the finitely many terms of x⊕y is in x or in y |
| 12.5 (4) | t | for fixed E: t dead ⇒ sum_E(t) = []; a test |
| 11 | m | for all x: (i+m+1,x) ∈ G ⇒ canon(src x)⟨0⟩ < e. Step: the number i+m+1 has a value x′ in G; it is < e, and x is ≺ x′; 8.5 |
| 12.6 | s | for all s′: sk(s) = sk(s′) ⇒ the four values agree; the same with f·sk(s) = sk(s′) for cnf |
| 1.4 | a | a symbol in X is in g^a(X); a test |

**Computation.** With `text.py`: the statements of 9.2 and 12.5 (4) on 20000 random small objects each, no failure; the six tapes of 5.6 are canonical codes in the order that the reply gives, first ≺ second ≺ fourth ≺ third = fifth ≺ sixth (`../paper-repairs/check.py`).
