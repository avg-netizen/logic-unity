"""Edits section 5 of lanes/main/mixed/EXPOSITION.md; each old text must occur exactly once."""
f='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/mixed/EXPOSITION.md'
s=open(f).read()
E=[
("**Theorem *(hand)*.** RCA₀ proves: KT(Σ) implies that there is no infinite descending sequence of canonical tapes (base ε). RCA₀ proves without KT(Σ) that their order is a strict linear order.",
"**Theorem *(hand)*.** RCA₀ proves: KT(Σ) implies that there is no infinite descending sequence of canonical tapes (base ε). RCA₀ proves without KT(Σ) that their order is a strict linear order.\n\n**Theorem (Lean).** In every model of RCA₀: the canonical tapes are linearly ordered [`cod_lin`]; and if KT(Σ) holds in the model, no sequence of the model descends in them [`no_descent_codes`, `kt_wo`]."),
("\"Canonical tapes\" and \"descending\" are statements about number codes, and the order is given by the comparison program; no ordinal occurs.",
"\"Canonical tapes\" and \"descending\" are statements about number codes, and the order is given by the comparison program; no ordinal occurs.\n\n**\"In every model of RCA₀\"** means: in every world of numbers and sets of numbers in which the axioms of RCA₀ hold, also in those that have, after 0, 1, 2, …, further \"nonstandard\" numbers larger than all of these; what holds in all of them follows from the axioms alone and not from some other knowledge about the ordinary numbers. Nonstandard numbers are the real test here. In such a world there are tapes whose length is a nonstandard number, and for them \"the program stops after finitely many steps\" or \"by induction\" is worth only what the axioms give."),
("| In every model of RCA₀: if (a), (b), (c) hold for coded objects, there is no descending sequence [`no_descent`] | Lean | audited |\n| (b) and (c) for the actual codes in every model of RCA₀ | in work, `agents-2026-12-23/finite-models`; not used here | — |",
"| In every model of RCA₀: if (a), (b), (c) hold for coded objects, there is no descending sequence [`no_descent`] | Lean | audited |\n"
"| In every model of RCA₀, for the actual codes: parser, printing, comparison and trees are functions of the model; (c) [`cLt_trans`]; no descent from KT(Σ) [`no_descent_codes`]. Notes: `agents-2026-12-23/finite-models`, `finite-tapes` | Lean | the definitions and the statement: `audit-finite-1`, no error found; a session of the same model |\n"
"| The same: (b) [`cov_clash`], linearity [`cod_lin`], both together with KT(Σ) [`kt_wo`]. Notes: `finite-models`, `finite-scripts` | Lean | no second reader yet |\n"
"| The same: from KT(Σ), in each sequence of recognized tapes one is covered by a later one [`cov_good`], which is (a); if the trees of two members i < j embed, the sequence does not descend at some place from i to j [`break_src`]. Note: `finite-rest` | Lean | no second reader yet |"),
("Two warnings. The Lean theorem `wo_of_tree_wqo_free` does not mention RCA₀, and as a statement it is empty of news: its conclusion is a theorem anyway, by ranks. Only its proof says something. And nobody has written the proof out in a formal system RCA₀, in Lean or elsewhere.",
"**What the theorem on models does not give.**\n"
"- *It does not test its own definitions.* The proof of `no_descent_codes` uses about canonical form, parser and printing only that they are functions of the model. With a wrong parser the theorem would still be true, but about other objects. That it speaks about the right tapes rests on reading the definitions, and on proofs that for the ordinary numbers they are those of the library [`cod_std`, `clt_std`, `cov_std`].\n"
"- *It is not a derivation in RCA₀.* For that the theorem must be written as one sentence of the language of RCA₀; this is in work.\n"
"- *It does not say that printing gives a canonical tape* in every model. For the ordinary numbers this holds [`cod_prt_std`]; its proof uses ranks. What is missing is a proof without ranks that sources with the same rows have the same value; the paper proof neither claims nor needs it.\n"
"- *KT(Σ) is a hypothesis*, and nothing is reversed (below).\n\n"
"Two warnings. The Lean theorem `wo_of_tree_wqo_free`, about the ordinary numbers, does not mention RCA₀, and as a statement it is empty of news: its conclusion is a theorem anyway, by ranks. Only its proof says something. For the theorem on models this is different, since ranks are not available there. And nobody has written the proof out in a formal system RCA₀, in Lean or elsewhere."),
]
for a,b in E:
    assert s.count(a)==1,(s.count(a),a[:60]); s=s.replace(a,b)
open(f,'w').write(s)
