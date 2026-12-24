"""edit.py: the changes of the page mixed/EXPOSITION.md, each old text exactly once."""
f='lanes/main/mixed/EXPOSITION.md';t=open(f).read()
def r(a,b):
    global t
    assert t.count(a)==1,(t.count(a),a[:60]);t=t.replace(a,b)
r("State of 24 December 2026, morning.","State of 24 December 2026.")
r("the others were read by at least one session that did not write them (in `lanes/main/agents-2026-12-23/`: `audit-10`, `audit-28`, `claims-audit`, `audit-mixed` and others; and `lanes/astra/R-roadmap-2`). The file `Names.lean` in `lanes/main/agents-2026-12-23/audit-mixed/scratch/` prints",
  "the others were read by at least one session that did not write them (in `lanes/main/agents-2026-12-23/`: `audit-10`, `audit-28`, `claims-audit`, `audit-mixed`, `audit-combined-8`, `-9`, `-13`, `-14`, `mixed-page-2` and others; and `lanes/astra/R-roadmap-2`). All these sessions were of one language model; no outside reader has gone through the page. The file `PageM.lean` in `lanes/main/agents-2026-12-23/mixed-page-2/scratch/` prints")
r("For the simplest base there is also a proof without ranks that the standard forms have no infinite descending sequence, from a form of Kruskal's theorem for finite trees: on paper over the weak theory RCA₀, and in Lean in every model of RCA₀ (section 5).",
  "There is also a proof without ranks that the standard forms have no infinite descending sequence. It uses a form of Kruskal's theorem for finite trees and otherwise only the weak theory RCA₀; for the simplest base Lean proves that RCA₀ derives it, for every base it is proved on paper, and in Lean with one more condition (section 5).")
r("There is a program with a table for its calls that gives the same answer on every input [`decodeFast_eq`] and counts its own steps, one for each pass over a row: at most 20·(2ℓ+b+20)⁶ for ℓ rows and a base step of b rows [`decodeFast_cost`].",
  "If no row of the base steps begins with 0,1,2,3, as for the base ε, there is a program with a table for its calls that gives the same answer on every input [`decodeFast_eq`] and counts its own steps: at most 20·(2ℓ+b+20)⁶ for ℓ rows and a base step of b rows [`decodeFast_cost`]. A step stands for a pass over a row, up to a fixed factor; that the count covers the work was checked by reading the program, not in Lean.")
r("[`mixed_ranked`†]","[`mixed_ranked`]");r("[`mixed_named`†]","[`mixed_named`]")
r("This relation is about terms: it does not say that the rows of U appear among those of V.",
  "This relation is about terms: it does not say that the rows of U appear among those of V. For canonical tapes over the base ε a larger relation can be read from the rows alone (section 5).")
a=t.index("## 5. The finite proof");b=t.index("## 6. What this cannot show")
t=t[:a]+'''## 5. The finite proof

That the canonical tapes are well-ordered follows from their ranks, which are ordinals from C on. The finite proof avoids ranks. This section says what it gives for Mixed; the theory RCA₀, all sentences, their readers and the controls are in `lanes/main/weak-base/EXPOSITION.md`, sections 1, 2, 5 and 6.

**What is not proved.**
- *The hypothesis KT(Σ) is not shown to be needed.* No implication is reversed, and its strength is not known here.
- *No derivation in RCA₀ is written down.* Lean proves that one exists.
- *The theorem does not test its own definitions.* With a wrong parser it would still be true, but about other objects. That it speaks about the right tapes rests on reading the definitions, and on proofs that for the ordinary numbers they are those of the library [`nat_main`].
- *No outside reader has gone through it,* neither through the Lean definitions nor through the paper proof. By a decision of the project the paper proof may be used, with its grade, but counts as complete only after an independent reader has checked every arrow.

**KT(Σ).** Take terms built from four constants a₀,…,a₃ and four symbols b₀,…,b₃ with three arguments each. Let s ⊴ t mean: s = t is a constant, or s ⊴ an argument of t, or s and t begin with the same symbol and the arguments of s embed into those of t, first into first, second into second, third into third. KT(Σ) says: every infinite sequence of such terms has i < j with tᵢ ⊴ tⱼ. This is a true special case of Kruskal's theorem [`Four.wqo`].

**Theorem (Lean), base ε.** RCA₀ derives: the canonical tapes are linearly ordered; and if KT(Σ) holds, no infinite sequence of them descends [`rca_main`]. In other words, both hold in every model of RCA₀ [`cod_lin`, `kt_wo`], also in those with "nonstandard" numbers after 0, 1, 2, …, where a tape can have nonstandard length. "Canonical tape" and "descending" are statements about number codes, and the order is given by the comparison program; no ordinal occurs.

RCA₀ is the usual weak base theory of reverse mathematics: computable sets, and induction for Σ⁰₁ formulas. For the ordinary numbers the theorem is no news, since ranks prove more; there only the proof says something. In other models ranks are not available.

**Every base.** The same holds over every base: the order of the canonical tapes is the order of the values of their terms and does not depend on the base *(hand, `agents-2026-12-23/any-base/PROOF.md`, no second reader)*. In Lean, in every model of RCA₀ [`Bas.tp_lin`†, `Bas.tp_wo`†, `Bas.change`†], there is one more condition: no row of a base step has the form (0,·,·,3,…). And there the canonical tapes over such a base are a class given by "there is a term", not yet a set of the model, since the parser over other bases is not done.

**The proof** has three steps. (a) Each tape is sent to the tree of its term; so KT(Σ) gives, in a sequence of tapes, one that is covered by a later one [`cov_good`]. (b) A covered tape is not larger than the covering one [`cov_clash`]. (c) The comparison is transitive [`cLt_trans`]; so in a descending sequence each later tape is smaller than each earlier one, against (b). The work is in (b) and (c), which must be proved by induction on finite objects, without ranks, and in checking that all functions, the parser included, are primitive recursive.

**Covering, seen in the rows.** Two terms with the same rows have the same tree, up to raises in front of a seed, so covering is a relation between tapes, whichever term the parser finds [`tree_rows`, `cov_tre`]. For canonical tapes there is also a relation without trees and without a parser. From the rows one reads a list of *kept* rows, each with a label (its shape and that of a row it names) and a depth; the others repeat a part of the tape before them. U ⊑ V means: an increasing map from the kept rows of U to those of V respects labels, nesting, and the parents of certain rows. It compares labels and depths, not the numbers in the rows. If U ⊑ V, then V is not before U [`not_before`]; in every infinite sequence of canonical tapes some U ⊑ a later V [`rcov_wqo`]; a program decides ⊑ [`rcovB_iff`]. All this is for the base ε and the ordinary numbers; over RCA₀ it is *(hand, `rows-cover/PROOF.md`, no second reader)*. For tapes that are not canonical ⊑ can go against the order: there is a pair with 83 rows each *(computation)*.

**Who has read what.**

| Part | Grade | Read by |
|---|---|---|
| The paper proof, base ε: `agents-2026-12-23/finite-proof-second/PROOF.md`; a text for an outside reader: `finite-paper/PROOF.md` | *(hand)* | `finite-proof-audit`, `-second`, `-third`; no wrong step found |
| Steps (a), (b), (c) and linearity for the ordinary numbers, without ranks of tapes [`covers_iff_emb`, `covers_clash_free`, `before_trans_free`, `before_linear`] | Lean | `audit-10`, `audit-mixed` |
| In every model of RCA₀, and as sentences, base ε | Lean | `audit-finite-1`, `audit-finite-2`, `audit-final`; row by row in `weak-base/EXPOSITION.md` |
| Trees of rows [`tree_rows`, `cov_tre`]; ⊑ | Lean | `audit-combined-9`; `audit-combined-13` |
| Every base | *(hand)*, and Lean with one more condition | nobody |

**Is KT(Σ) the right hypothesis?** It follows in RCA₀ from Kruskal's theorem for trees with at most three children at each node and labels from a well-quasi-order [`Kru.kt_of_ktl`]. That theorem is equivalent over RCA₀ to "if X is a well-order, so is ϑ(Ω³·X)" *(source: Buriola and Weiermann, arXiv 2511.11196v2, Theorem 3.1; its proof was not checked here)*. This is an upper bound, and probably a generous one. Nobody has shown that KT(Σ) follows from the well-ordering of the canonical tapes, nor what KT(Σ) is equivalent to.

'''+t[b:]
r('''KT(Σ) implies it [`cov_good`†], and it implies that no sequence of canonical tapes, the notation for τ, descends (`no_descent_of_good`†). Both hold on paper over RCA₀ and in Lean in every model of RCA₀; a derivation in RCA₀ itself is in work. No exact strength.''',
  '''KT(Σ) implies it [`cov_good`], and it implies that no sequence of canonical tapes, the notation for τ, descends [`no_descent_of_good`]. Lean proves that RCA₀ derives both [`kt_cov_prv`, `cov_nd_prv`]. No exact strength.''')
open(f,'w').write(t)
