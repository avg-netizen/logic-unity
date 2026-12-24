# Edits of lanes/main/stage-3/EXPOSITION.md: each old text must occur exactly once.
import sys
P='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/stage-3/EXPOSITION.md'
s=open(P).read()
def r(old,new):
    global s
    n=s.count(old)
    if n!=1: sys.exit(f'{n} times: {old[:90]}')
    s=s.replace(old,new)
def between(a,b,new):
    global s
    if s.count(a)!=1 or s.count(b)!=1: sys.exit(f'{s.count(a)},{s.count(b)}: {a[:60]} / {b[:60]}')
    i=s.index(a); j=s.index(b)
    if j<i: sys.exit('order')
    s=s[:i]+new+s[j:]

# header
between('For a mathematician who knows ordinals','## 0. The question','''For a mathematician who knows ordinals and has heard of measurable cardinals. State of 24 December 2026.

A name in brackets is a theorem (in a few cases a definition) in Lean, in a module of `lean/LogicUnity/CrossRepo/`; names that begin with `WeakBase` are in the modules `RoadWeakBase*`, the others in `RoadCrossRootMain*`. *(Hand)* marks an argument that Lean has not checked, *(source)* a quoted theorem, *(standard)* a textbook fact quoted from memory. A dagger † marks a theorem whose statement has had no second reader. All authors and all readers were sessions of one language model, Claude Opus 5.6; no outside reader has gone through any of this. The files `Names.lean`, `Names2.lean` and `NamesW.lean` in `lanes/main/agents-2026-12-23/page-read-2/scratch/` print the statement and the axioms of every name on this page. Where two modules use a name, section 1 means the one in `PlainMeas`. Most definitions and statements behind section 1 can be read alone: the files `RoadCrossRootMainPlain{Meas,More,Ale,Lal,Cla}.lean` import only mathlib and each other. More names, with hypotheses, are in `STATE.md`.

''')

# section 0
between('**Proved.** Two levels','## 1. One measure','''**Not proved.**

- No calculus here says anything about the measure. As long as a calculus speaks about the points alone, there is a reason (section 4).
- No theorem outside the subject has been found whose proof needs one of the calculi (section 5).
- Two kinds of calculus are open: one that also speaks about elements of the iterates that are not such points, and one with sums and moving maps together. Work on both was stopped; nothing is refuted (section 5).
- Four questions about one measure are open (section 5).
- That normal measures exist is never proved. It is a hypothesis wherever it is needed.

**Proved.** Two levels L_δ[V], L_δ′[V′] can be compared for all limit lengths, if their long iterates are well-founded (section 1). For the points of an iterate with order and sums there is a calculus of finite closed sets with a representation theorem, least copies and a comparison of names (section 2). For order and moving maps there are several (section 3).

**Refuted.** The calculus of *all* finite diagrams fails, for sums and for moving maps: some diagrams that occur have no least copy.

''')

# section 1
r('Think of δ > κ. A normal measure on *all* subsets of κ is normal at every δ [`all_levels`]; κ has one if and only if κ is a measurable cardinal [`measurable_iff`]. Nothing here proves that such measures exist.',
  'Think of δ > κ. A *normal measure on all subsets of κ* has these properties for all subsets of κ and all functions κ → κ; it is normal at every δ [`all_levels`]. κ has one if and only if κ is a measurable cardinal, in particular uncountable [`measurable_iff`].')
r('has a witness in X. Then','has a witness y in X. Then')
r("V′ is V there if κ ⊆ X, and not if κ′ < κ.","If κ ⊆ X, then κ′ = κ, and V′ and V have the same elements in this level. If κ′ < κ, they do not: κ′ is in V′ and not in V.")
r('An iterate of each length exists and is unique','An iterate of each length exists and is unique up to isomorphism')
r('[`limit_iterates_wf`], or if δ ≥ κ⁺ of L[V] [`wf_long`†]','[`limit_iterates_wf`], or if δ ≥ κ⁺ of L[V] [`wf_long`]')
r('**A well-founded iterate is again a level** L_δ′[V′] with','**A well-founded iterate is again a level** L_δ′[V′], up to isomorphism, with')
r("Let κ ≤ κ′, δ ≥ κ⁺ of L[V] a limit, δ′ ≥ κ′⁺ of L[V′], V′ normal at δ′. Then some iterate of the first level sends κ to κ′ and has there the same measure as the second level, on the common sets [`PlainMeas.two_kappas`]. For shorter δ′ this can fail [`short_fails`†]; for shorter δ it can fail if κ = κ′ [`short_same_kappa`].",
  "Let V be normal on κ at a limit δ ≥ κ⁺ of L[V], and V′ normal on κ′ ≥ κ at δ′ ≥ κ′⁺ of L[V′]. Then some iterate of the first level sends κ to κ′, and its measure agrees with V′ on the common sets [`PlainMeas.two_kappas`]. For shorter δ′ this can fail, even with a normal measure on all subsets as V: then no iterate sends κ to κ′ [`short_fails`]. For shorter δ it can fail if κ = κ′ [`short_same_kappa`].")
r("in general they need not [`exists_bad`], and this can happen at cardinals δ, too, if V is normal at all levels and every set is in some L_d[V] [`inner_fails`].",
  "in general they need not: for every κ there is a δ > κ with ω^δ = δ at which the maps are elementary for no normal V [`exists_bad`]. If V is normal at all levels and every set is in some L_d[V], there are also cardinals δ at which they are not elementary [`inner_fails`].")
r('There are such levels longer than each e < μ [`disagree_below`]','For each e < μ there is one longer than e [`disagree_below`]')
r("If d ≥ μ, then W agrees with U","If d ≥ μ and W is normal on κ at d, then W agrees with U")
r('and every element definable [`small_level`]','and every element definable without parameters [`small_level`]')
r("Whether κ determines such a level is open; it does if Łoś's theorem holds for all formulas [`countable_unique`]. For a level below κ⁺ with well-founded iterates no measure on all subsets is asked: it exists if κ > ω and the first player has no winning strategy in certain filter games on κ [`exists_level_card`].",
  "Whether κ determines such a level is open; it does among the levels for whose iterates Łoś's theorem holds for all formulas [`countable_unique`]. A level of a length between κ and κ⁺ with well-founded iterates needs less than a measure on all subsets: it exists if κ is an uncountable cardinal and the first player has no winning strategy in certain filter games on κ of length below κ⁺ [`exists_level_card`].")

# section 2
r('and one program compares two such sums, the same for all θ','and one program compares two such sums, the same for all θ and all X')
r('called a *seed*. To study','called a *seed*. In sections 3 and 4 it is written κ_x, x the index. To study')
r('The test does not judge the choice of patterns; patterns that name single points pass it for no good reason.','The five points are asked for all worlds. The test does not judge the choice of patterns; patterns that only name single points can pass it, too.')
r('So a pattern that determines everything can have no least copy','So the pattern of these facts has copies and no least one, and this happens in every world')
r('What remains true: a program lists the finitely many minimal copies','What remains true: each pattern has finitely many minimal copies, and a program lists them')
r('are isomorphic for the eight relations [`clos_rep`]','are isomorphic for the eight relations just listed [`clos_rep`]')
r('the minimal copies of any pattern are parts of the least copies','the minimal copies of any pattern, closed or not, are parts of the least copies')
r('but as soon as a pattern contains a power of ω or of a seed by a mark','but as soon as a pattern contains a power of ω or of a seed whose exponent is a mark')
r('in any iterate of a level with ω^δ = δ [`undecidable`]','in any iterate of a level L_δ[V] with V normal at δ and ω^δ = δ [`undecidable`]')
between('**Strength** is low.','## 3. Moving maps','''**Strength** is low. The names over a linear order X form an order N(X); if X is a well-order of type α, its type is ω^(ω^ω·(1+α)) [`type_nor`]. Take the names alone, and RCA₀, the usual weak base theory of reverse mathematics; its sets are, roughly, those that a program decides from given sets. Representation, occurrence, least copies, comparison, agreement and recovery hold in every model of RCA₀ [`WeakBase.rep_names`, `WeakBase.occ_names`, `WeakBase.leaD_ex`, `WeakBase.cmp_names`, `WeakBase.agree_names`, `WeakBase.rec_names`], and one sentence that says all this is derivable from its axioms [`WeakBase.Syn.level_prv`, a longer one `WeakBase.Syn.full_prv`]. Lean proves that a derivation exists; none is written down. Four statements beside the calculus are each equivalent, over RCA₀, to a stronger principle:

- for every well-order X, N(X) is a well-order: ACA₀ [`WeakBase.wo_iff`];
- over every well-order one function gives the least copies of all patterns: ACA₀ [`WeakBase.ca_iff_clos`];
- over every well-order each nonempty set of copies of a pattern has a minimal element: the collection principle BΣ⁰₂ [`WeakBase.min_iff`];
- the same for every list of facts, closed or not: ACA₀ [`WeakBase.Clr.any_iff`].

The words are explained, and more is stated, in `lanes/main/weak-base/EXPOSITION.md`, sections 1 and 3. This measures the notation. It says nothing about the measure or about well-founded iterates.

''')

# section 3
r('a *mover*, of the world into itself or into a longer one. The difficulty','a *mover*, of the world into itself or into a longer one. A point *can go to z while y stays* if some mover does this. The difficulty')
r('a program lists the minimal copies [`movers_uniform`]','a program lists the minimal copies, given a finite code of the ordinal [`movers_uniform`]')
r('[`least_om`\\*]','[`least_om`]')
r('| Closed sets: for x < y add the first point to which x cannot move while y stays (`mrp`)','| Closed sets: for x < y add the first point up to y to which x cannot go while y stays (`mrp`)')
r('for all worlds, which acts on exponents by a strictly increasing h : ℕ → ℕ (`nmv`)','for all worlds, which changes the finite exponents by a strictly increasing h : ℕ → ℕ, keeps the infinite ones, and may add a fixed β < ω^ω in front (`nmv`)')
r('ω·ξ gives names that are missing without it [`mul_news`†]','along every α > ω^ω, ω·ξ gives names that are missing without it [`mul_news`†]')
r('passes [`enx_passes`†] | yes [`enx_rep`†]','passes [`enx_passes`] | yes [`enx_rep`]')
r('For `rep S` the closure has','In the table, steps are those between neighbouring points of a closed set. A step has the form ω^ε, and movers compare the exponents ε.\n\nFor `rep S` the closure has')
r('\n\nIn the table, steps are those between neighbouring points of a closed set. A step has the form ω^ε, and movers compare the exponents ε.\n\n**The ladder.**','\n\n**The ladder.**')
r('as in the world [`abs_iff`†]','as in the world [`abs_iff`]')
r('gives one for the points, with names below ω^γ [`lift`]','gives one for the points, with names for the ordinals below ω^γ [`lift`]')
r('The bound ε₀ comes from the start, not from the step: from other starting calculi one gets further, also from worthless ones that list constants [`any_ceiling`†].',
  'The bound ε₀ comes from the start, not from the step. If the ordinals below an infinite ρ can be listed without repetition so that a primitive recursive program compares them, some calculus of closed sets passes the test and names exactly the ordinals below ω + ρ + ω [`any_ceiling`]; for ρ = ε₀ there is such a list *(hand)*. This calculus is worthless: the points below ω + ρ are constants, and their names are those of the list.')
between('**Strength.** For `rep S` there is','## 4. What this cannot show','''**Strength.** Of the calculi in the table only `rep S` has been examined over RCA₀, with S(ξ) = β + ξ or ω·ξ given by arithmetic on names, and a pattern given by a closed set in some world. For ω·ξ the worlds are ω^(ω + Y), so that the map exists on the names; that it exists over every infinite well-order is equivalent to ACA₀ [`WeakBase.ca_iff_mul`].

- Representation, and recovery by functions that are sets of the model, hold in every model of RCA₀, for both maps [`WeakBase.Omr.rep_mul`, `WeakBase.Omr.rep_add`, `WeakBase.Omc.rec_mul`, `WeakBase.Omc.rec_add`].
- For ω·ξ the same is true of least copies, comparison and occurrence [`WeakBase.Omc.all_mul`].
- For β + ξ, all β together, least copies are equivalent to BΣ⁰₂ [`WeakBase.lea_iff`], and one comparing set for each well-order and each β to the induction principle IΣ⁰₂ [`WeakBase.cmp_iff`]. For β with a fixed number of terms RCA₀ is enough for both [`WeakBase.Hnd.all_fix`].
- Minimal elements in sets of copies are equivalent to IΣ⁰₂ for both maps, and also for S(ξ) = ξ [`WeakBase.Omc.minM_iff`, `WeakBase.Hnd.minB_iff`, `WeakBase.Hnd.min0_iff`].

The tables with all rows and the derivable sentences are in `lanes/main/weak-base/EXPOSITION.md`, section 4. For the calculi whose patterns speak about movers nothing is proved over RCA₀.

''')

# section 4
r('are isomorphic to the indices with theirs','are isomorphic to the indices x < α with theirs')
r('κ_x lies in the image of A if and only if A ∈ V [`param_iff`†]','κ_x lies in the image of A if and only if A ∈ V [`param_iff`]')
r('the points in least copies form an initial segment of ε₀ with Carlson\'s relation ≤₁ [`rf_core`]','the points in least copies, with < and ⊑, are isomorphic to an initial segment of ε₀ with < and Carlson\'s relation ≤₁ [`rf_core`]')
r('(The theorem is about maps of the indices; that it applies to the points is item 1.)','The theorem is about maps of the indices; that it applies to the points is item 1.')
r('[`blk_passes`†, `blk_types`†, `blk_few`†]','[`blk_passes`, `blk_types`, `blk_few`]')

# section 5
r('but the proof of `ramsey_ord` uses','but the proof of `ramsey_ord`† uses')
between('- **Strength from both sides**','**What a further calculus would need.**','''- **Strength** over RCA₀ of the calculi whose patterns speak about movers; and a derivation in RCA₀ that is written down, for closed sets.
- **One measure**, four questions:
  - *A short first level against a long second one, κ < κ′.* It is known if κ′ has a normal measure on all its subsets, δ′ ≥ κ′⁺ of L[V′], and the iterate of length κ′ is well-founded [`short_to_measure`].
  - *Condensation.* If κ′ = κ, but X leaves out ordinals below κ, do V′ and V agree on the common sets?
  - *Small levels.* Is there disagreement at length μ if μ < κ⁺ has uncountable cofinality?
  - *Countable levels.* Does κ determine a countable level with well-founded iterates and definable elements?

''')
open(sys.argv[1] if len(sys.argv)>1 else P,'w').write(s)
print('ok',len(s))
