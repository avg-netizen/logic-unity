# texts.py: old -> new for lanes/main/weak-base/EXPOSITION.md. Each old text must occur exactly once.
# An old text may be given as (beginning, end); it then goes from the beginning to the first end after it.
# "texts.py" checks and writes texts.md and preview.md (a copy, here); "texts.py apply" changes the page. The lane did not use "apply".
import os,sys
d=os.path.dirname(os.path.abspath(__file__)); P=os.path.join(d,'../../../weak-base/EXPOSITION.md')
s=open(P).read()
RS='N/A'
T=[
# --- errors
('1. Error: four rows, not three','Everything here is for the simplest base, ε, except the last three rows of the table below.)','Everything here is for the simplest base, ε, except the last four rows of the table below.) Sources are always *legal* here: the numbers that are no terms of the language are left out.'),
('2. Error: "at present there is none" (there are daggers now); the list of files, incomplete and hard to read, replaced by one file',
 ('A dagger † marks a theorem','now all can be imported together.'),
 'A dagger † marks a theorem whose statement has had no second reader. All authors and all readers were sessions of one language model, Claude Opus 5.6; no outside reader has gone through any of this. The statement and the axioms of every theorem named on this page, printed by Lean, are in `lanes/main/agents-2026-12-23/weak-base-page/scratch/Names.log` (without the two in section 4 for which another file is named).'),
('3. Overtaken: "not in RCA₀" and a needed bound on the codes; the definition of ACA₀ a second time; an older proof',
 ('On the usual numbers the finite form holds','for tapes as finite tables, without codes, `flm_tapes`].'),
 'On the usual numbers the finite form holds, with no hypothesis left [`flm_true` in `RoadWeakBaseKpiNat.lean`]. Π¹₁-CA₀ derives it [`pi1_flm`], and already ACA₀ derives that the covering principle implies it [`cov_flm_aca`; all three in `RoadWeakBaseKpi*`, read by `kruskal-above-read`].'),
('3b. (the end of the same paragraph)',
 (' The argument can be carried out in ACA₀, that is RCA₀','they are at most n + 5 [`sb_RR`].'),''),
('3c. (the point in "What is not claimed")','- That the finite form is true is proved on the usual numbers, in Lean, not in RCA₀. Nothing is said here about whether RCA₀ derives it, nor about its strength.',
 '- Whether RCA₀ derives the finite form is not said, and nothing about its strength.'),
('4. Error: "one implication" (there are three); "codes" for "tapes"; Π¹₁-CA₀ now stands in sections 1 and 2',
 ('- **The strength of KT(Σ)** is not known here.','include nonstandard ones.'),
 '- **The strength of KT(Σ)** is not known here. It is only a hypothesis that is enough. From above: Π¹₁-CA₀ derives it (section 2). It is not claimed that so much is needed. From below there are only implications that start from the conclusion: RCA₀ derives that, if no sequence of canonical tapes descends, then no sequence of Cantor normal forms below ε₀ descends [`nd_eps_prv` in `RoadWeakBaseLoeSen.lean`; read by `audit-combined-29`], nor of notations with the Veblen function below Γ₀ or below φ(1,0,0,0) [`nd_gam_prv`, `nd_phi_prv` in `RoadWeakBaseLopSen.lean`; read by `audit-combined-30`]; what follows for systems of arithmetic is in section 2. In a model with nonstandard numbers the forms and notations include nonstandard ones.'),
('5. A reader was missing','[`covc_gf_prv`, `covc_between` in `RoadWeakBaseKcnSen.lean`]','[`covc_gf_prv`, `covc_between` in `RoadWeakBaseKcnSen.lean`; read by `reader-1`]'),
# --- terms
('6. Not explained: Θ','and there is one list for both for *two* points and each Θ, these agree','and for *two* points and each set of types there is one list for both, these agree'),
('7. Not explained: WO','RCA₀ derives this from BΣ⁰₂ and WO(ω^(ω²))','RCA₀ derives this from BΣ⁰₂ and "ω^(ω²) is a well-order"'),
('8. Not explained: `ResC m`','and `ResC m` is the same statement [','and the statement of the table, read in the usual numbers, is the same ['),
('9. Not explained: mark','because they fix every mark, while a type does not tell the mark number 1 from the mark number 2 [','because they fix every name in which no point of X occurs, while a type does not always tell two such names apart ['),
('10. Said twice: legal sources',' A source here is a legal one: the numbers that are no terms of the language are left out. In KT_ℓ(3)',' In KT_ℓ(3)'),
('11. Overtaken by the rows for every base: an older, weaker version',(' Under one more condition, no row (0,·,·,3,…)','*(read by `audit-combined-16`)*.'),''),
# --- new
('12. New: Π¹₁-CA₀ in the list of principles',('- **ACA₀**: every set defined','It implies both *(standard)*.'),
 '- **ACA₀**: every set defined by quantifiers over numbers exists. It implies both *(standard)*.\n- **Π¹₁-CA₀**: for each formula θ(a, X) without quantifiers over sets, in which further numbers and sets may be named, the set of all a with "for all sets X, θ(a, X)" exists. It implies ACA₀ [`Kpi.pi1_aca`]. No equivalence below is about it; it is only a system in which something is derived.'),
('12b. (the next sentence spoke of "the other two")','also proves ACA₀; the same for the other two.','also proves ACA₀; the same for BΣ⁰₂ and IΣ⁰₂.'),
('13. New: the hypothesis KT(Σ) derived in Π¹₁-CA₀; before "**On paper.**"','**On paper.** The same argument','**Where the hypothesis can be derived.** Π¹₁-CA₀ derives KT(Σ), and with it, now without a hypothesis, that the canonical tapes are a well-order, and the *covering principle*: in each sequence of recognized tapes a later one covers an earlier one [`pi1_kt`, `pi1_cod`, `pi1_cov` in `RoadWeakBaseKpiMain.lean`; read by `kruskal-above-read`]. The proof is the usual one for Kruskal\'s theorem: if there is a sequence without such a pair, take a least one, place by place, and get a smaller one from its branches. Comprehension with "for all sets" is used once, to find the least sequence; the rest uses ACA₀ only. It is not shown that so much is needed.\n\n**On paper.** The same argument'),
('14. New: what is known about the condition on a base','and the first row begins with 3. Tapes over a base','and the first row begins with 3. Whether the second condition is needed is open. A search over all bases with a constant number m ≤ 20 of rows T(j), without this condition, found no tape that can be read in two ways, among the tapes with at most 46 + 2m rows after the three with which every tape begins *(computation, `base-three-search`)*. Tapes over a base'),
('15. New: two rows in the table on arithmetic, one replaced','| If no sequence of Cantor normal forms below ε₀ descends, the usual system does not derive ⊥ | | yes, `Hil.eps_pa_prv` | `reader-1` |',
 '| If no sequence of Cantor normal forms below ε₀ descends, or if no sequence of canonical tapes descends, the usual system does not derive ⊥ | | yes, `Hil.eps_pa_prv`, `Hil.nd_pa_prv` | `reader-1` |\n| **If no sequence of canonical tapes descends, the usual system with variables for sets, and comprehension for formulas without quantifiers over sets, does not derive ⊥** | | yes, `Gts.Hil.nd_u2_prv` | `read-gentzen-sets` |'),
('15b. (names)','`nd_eps_prv` is in `RoadWeakBaseLoeSen.lean`.)','`nd_eps_prv` is in `RoadWeakBaseLoeSen.lean`. Names that begin with `Gts` are in `RoadWeakBaseGts*.lean`.)'),
('16. New: the system with variables for sets; before "### A finite form of covering"','### A finite form of covering\n',
'''**With variables for sets.** The last row of the table is about a larger system: RCA₀ derives that, if no sequence of canonical tapes descends, it does not derive ⊥ [`Gts.Hil.nd_u2_prv`]. Its formulas also have variables X for sets of numbers, with t ∈ X and ∀X. The axioms and rules of the usual arithmetic hold for all these formulas; so induction is allowed also with ∀X. New are: if s = t and s ∈ Y, then t ∈ Y; ∀X F(X) implies F(Y); generalization for X; and *comprehension*: for each formula A(x) in which no ∀X occurs there is a set whose members are exactly the x with A(x). Such an A may contain further variables for numbers and for sets [`Gts.Hil.HDer`].

The proof has two steps as before. First, what this system derives is derived in a system S, which has terms {x : A} for sets, A without ∀X, and rules like those of PAT; comprehension is not an axiom there, but has a derivation [`Gts.Hil.hder_der`]. Second, if no sequence of canonical tapes descends, S has no derivation of the empty sequent [`Gts.nd_s_prv`]. Again trees with falling notations are computed. One thing is new: when a tree gets its notation, it is not yet known which set will be put for X, nor how large its formula is. So the axiom s ≠ t, s ∉ X, t ∈ X has the notation ω and not 1. The operation R first removes the cuts on formulas with ∀X; then one more operation takes the notation α to an ε-number above α, and below it there is room for all cuts that remain. So the notations go beyond ε₀; that they do not descend also follows from the hypothesis on the tapes [`nd_gam_prv`].

*What is shown beside this:* on the usual numbers all that the larger system derives is true, with X for any set of numbers [`Gts.Std.hder_true`]; and if in S the rule for ∀X loses its condition on the variable, the same construction gives a sentence that RCA₀ refutes [`Gts.looseSSent_not`]. *What is not shown:* the system is given on codes only; there is no comparison with a system written down apart from them, as `Hil.pa_iff` is for the arithmetic without sets. Nothing is proved for comprehension with ∀X in A. There is no converse, and nothing is said without the hypothesis. [All names with `Gts` read by `read-gentzen-sets`; the proof on paper by `gentzen-sets-read`.]

### A finite form of covering
'''),
('17. The form of the sentences: out of "What is not claimed", since it is a result; with the two sentences on arithmetic',
 ('- In this sentence the parser and covering','Whether a simpler form exists is not said.\n'),''),
('17b. (its new place, before "**It is true.**")','**It is true.** On the usual numbers','''**The form of the sentences.** The parser and covering are written out here with further quantifiers over numbers. RCA₀ derives that the finite form is equivalent to a sentence "for every k there is w with θ(k, w)" in which θ has bounded quantifiers only [`Pit.flm_pi2_prv`†, `Pit.flmPi2_shape`†]; the same with the bound 2^(k^(i+1)) [`Pit.ffm_pi2_prv`†]. Here w is not n: it bounds n together with a witness for the computations. In the same way "PAT has no derivation of the empty sequent" and "the usual Peano arithmetic, on codes, does not derive ⊥" are equivalent to sentences "for every x, θ(x)" with θ of this kind [`Pit.pat_pi1_prv`†, `Pit.pa_pi1_prv`†; that θ is bounded: `Pit.ffmPi2_shape`†, `Pit.patPi1_shape`†, `Pit.paPi1_shape`†]. Whether simpler forms exist is not said.

**It is true.** On the usual numbers'''),
# --- section 0, 7
('18. Section 0: the hypothesis named','- Whether the hypothesis on trees in the answer for Mixed is needed, and how strong it is.','- Whether the answer for Mixed needs its hypothesis KT(Σ), a statement about trees.'),
('19. Section 0: the results on arithmetic were missing','The same holds when the tapes are written over any other base (section 2).',
'''The same holds when the tapes are written over any other base with two simple properties (section 2).

**Two consequences.** RCA₀ proves: if no sequence of canonical tapes descends, the usual Peano arithmetic derives no contradiction; nor does its extension by variables for sets, with comprehension for formulas without quantifiers over sets. And there is a finite form of the covering of tapes, a true statement about numbers only; RCA₀ proves that it, too, implies that Peano arithmetic derives no contradiction (section 2).'''),
('20. Section 7: where to start for these results','\nA note named `x` is the folder','''7. *Arithmetic and the finite form:* `RoadWeakBaseGtzDrv.lean` (PAT), `RoadWeakBaseGtzHilDrv.lean` and `RoadWeakBaseGtsHilDrv.lean` (the usual systems), `RoadWeakBaseGtsHilSen.lean`, `RoadWeakBaseFnlSen.lean`; Π¹₁-CA₀: `RoadWeakBaseKpiAx.lean`, `RoadWeakBaseKpiMain.lean`; notes `gentzen-page`, `gentzen-coded`, `gentzen-sets`, `finite-form`, `finite-form-pi2`, `kruskal-above`.

A note named `x` is the folder'''),
]
out=[];p=s
for t,o,n in T:
    if isinstance(o,tuple):
        a,b=o; assert s.count(a)==1,(t,s.count(a)); i=s.index(a); j=s.index(b,i)+len(b); o=s[i:j]
    assert s.count(o)==1,(t,s.count(o)); assert p.count(o)==1,('overlap',t)
    p=p.replace(o,n); out.append('### %s\n\n**Old:**\n\n%s\n\n**New:**\n\n%s'%(t,o.strip('\n'),n.strip('\n') or '(nothing)'))
open(os.path.join(d,'texts.md'),'w').write('# Texts for lanes/main/weak-base/EXPOSITION.md\n\n'+'\n\n'.join(out)+'\n')
open(os.path.join(d,'preview.md'),'w').write(p)
print(len(T),'texts, words',len(s.split()),'->',len(p.split()))
if sys.argv[1:]==['apply']: open(P,'w').write(p); print('page changed')
