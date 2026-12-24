"""page-read: the changes to lanes/main/weak-base/EXPOSITION.md, applied once to the version of commit 88363e3"""
p='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/weak-base/EXPOSITION.md'
s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:80]); s=s.replace(a,b)
r("""The files `PageA.lean` (sections 1 and 2) and `PageB.lean` (sections 3 and 4) in `lanes/main/agents-2026-12-23/audit-unique/scratch/` print the statement and the axioms of every name on this page; they are two, because""",
"""The files `PageA.lean` (sections 0 to 2) and `PageB.lean` (sections 3 and 4) in `lanes/main/agents-2026-12-23/page-read/scratch/` print the statement and the axioms of every theorem named on this page; they are two, because""")
r("""The question here is how little is needed.
""","""The question here is how little is needed.

**What is not proved.**

- Whether the hypothesis on trees in the answer for Mixed is needed, and how strong it is.
- That RCA₀ does *not* prove the principles to which some statements below are equivalent. This is standard; it is quoted here, not proved.
- Anything about measures, embeddings or large cardinals: the objects here are finite tables and names for ordinals.
- No derivation in RCA₀ is written down; it is proved that derivations exist (section 5).

Section 6 says this in more detail.
""")
r("""if KT(Σ) holds, the canonical tapes are well-ordered. It proves""","""if KT(Σ) holds, the canonical tapes, which are the standard forms of the language, are well-ordered. It proves""")
r("""Some statements beside it need more, and it is known exactly how much (section 3).""","""Four statements beside it are each equivalent to a stronger principle (section 3).""")
i=s.index("**Answer for the calculus with one named map.**"); j=s.index("## 1. ")
s=s[:i]+"""**Answer for the calculi with one named map.** Representation and recovery are provable in RCA₀. Of the other theorems some are, and each of the rest is equivalent to a stronger principle (section 4).

"""+s[j:]
r("""the same for the other two.""","""the same for the other two. In such an equivalence the principle stands as one sentence, not as a list of axioms; over RCA₀ this is the same [`Syn.aca_range`, `Syn.is2_isig`, `Syn.bs2_coll`].""")
r("""There are tapes of nonstandard length there, and "the program stops" or "by induction" is worth only what the axioms give.""",
"""So there are tapes of nonstandard length there, and an argument by induction is allowed only as far as the axioms give it. An *ordinary number* below is one of 0, 1, 2, ….""")
r("""A *parser* reads tapes. A *canonical tape*""","""A program, the *parser*, reads tapes; a tape is *recognized* if the parser finds a source for it. A *canonical tape*""")
r("""This is a case of Kruskal's theorem, so it is true.""","""This is a case of Kruskal's theorem, so it is true. Each source has such a term, its *tree*. A tape *covers* another one if the tree of the second embeds in the tree of the first.""")
r("""a later one covers an earlier one (its term embeds) |""","""a later one covers an earlier one |""")
r("""If each sequence of canonical tapes has such a pair, no sequence of them descends; no KT(Σ) |""","""If in each sequence of canonical tapes a later one covers an earlier one, no sequence of them descends; KT(Σ) is not used |""")
r("""All of these need only RCA₀. A source here""","""RCA₀ proves each row of the table; where a row has a hypothesis, it proves the implication. A source here""")
r("""gives points, and sums of points. Each has a *name*""","""gives points, one for each x in X, and one takes finite sums of these and of powers of ω. Each sum has a *name*""")
r("""A finite set of names is *closed* if it contains, with each name, certain parts of it. A *pattern* is a finite table of facts about places; its *copies* over X are tuples of names for which the facts are right.""",
"""A finite set of names is *closed* if it contains 0 and 1 and, with each name, certain parts of it. A *table* is a number n with a list of facts about n places, such as "the third is the sum of the first two"; its *copies* over X are the increasing n-tuples of names for which exactly these facts are right. A *pattern* is a table that satisfies a certain finite list of conditions; the first fact below says that the copies of the patterns are the closed sets. A copy is *least* if no other copy has a smaller name at any place, and *minimal* if no other copy is smaller or equal at every place. The *seeds* of a pattern are its places for points x of X.""")
r("""lies in a copy of a pattern [`rep_names`, `hull`];""","""lies in a closed one, and an increasing tuple of names is closed if and only if it is a copy of a pattern [`hull`, `rep_names`];""")
r("""- a tuple is a copy of at most one pattern [`uniq_names`];""","""- a finite set of names is a copy of at most one pattern [`uniq_names`];""")
r("""- a function between names keeps the copies of all patterns if and only if it comes from""","""- a function from names to names, given as a set, takes copies to copies for all patterns if and only if it comes from""")
r("""that is, if X has an increasing tuple of m elements, it has a least one [""","""that is, for each m, if X has an increasing tuple of m elements, it has a least one [""")
r("""a closed pattern has a least copy among those with given seeds [`Clr.seed_least`]; for a pattern that need not come from a closed set, below each""","""a pattern has a least copy among those with given seeds [`Clr.seed_least`]; for a table that need not be a pattern, below each""")
r("""over a well-order each pattern, closed or not, has only""","""over a well-order each table has only""")
r(""" ACA₀ and BΣ⁰₂ stand there as one sentence each, not as a list of axioms; over RCA₀ this is the same [`Syn.wo_prv_aca`, `Syn.bs2_coll`].""","")
r("""least copies of all closed patterns |""","""least copies of all patterns |""")
r("""| Over every well-order each nonempty set of copies of a pattern has a minimal element, for closed patterns |""","""| Over every well-order, for every pattern, each nonempty set of copies has a minimal element |""")
r("""| The same for all patterns |""","""| The same for every table |""")
r("""## 4. The level with one named map""","""## 4. The calculi with one named map""")
i=s.index("**The objects.** The names are now"); j=s.index("| Statement | Needs |"); k=s.index("In the rows on least copies,"); n=s.index("| Number m of points"); q=s.index("## 5. How far")
R=s[j:k].strip().split('\n')[2:]
tab=s[n:s.index("\n\n",n)]
def f(x,a='',b=''):
    h=[l for l in R if x in l]; assert len(h)==1,(x,len(h)); R.remove(h[0]); assert h[0].count(a)==1 or not a,(a,h[0]); return h[0].replace(a,b) if a else h[0]
hd="| Statement | Needs | In every model | Derivable | Read by |\n|---|---|---|---|---|\n"
B=[f('`least_sup`',"For β + ξ, over every linear order: each","Over every linear order each"),
 f('`lea_iff`',"For β + ξ, all β and all well-orders: each closed tuple","Over every well-order, for every β, each closed tuple"),
 f('`cmp_iff`',"one set compares the points of all least copies","one set compares the names in all least copies"),
 f('`occ_iff`',"one set decides which patterns, given as abstract tables, occur","one set decides which tables have closed copies"),
 f('`cmpP_iff`',"The comparison above for patterns given as abstract tables","For each well-order and each β one set compares the names in the least copies of all tables that have closed copies"),
 f('`Hnd.minB_iff`'),f('`Hnd.leaFB_iff`')]
M=[f('`ca_iff_mul`',"exists on the names","exists on the names over X"),
 f('`Omc.sup_ex`',"For ω·ξ over every order ω + Y, Y linear: each","Over every order ω + Y, Y linear, each"),
 f('`Omc.all_mul`',"For ω·ξ over every well-order ω + Y: least copies; one set compares them; one set decides which abstract tables occur","Over every well-order ω + Y each closed tuple has a least copy; one set compares the names in all of them; one set decides which tables have closed copies"),
 f('`Omc.minM_iff`',"For ω·ξ over every well-order ω + Y: each","Over every well-order ω + Y each"),
 f('`Omr.leaFM_iff`',"For ω·ξ over every well-order ω + Y: one","Over every well-order ω + Y one")]
iso=f('`Omr.isoM_iff`',"Two closed tuples in two worlds have the same abstract table iff there is an isomorphism between them; an increasing tuple is closed iff its table is one of a fixed class; for ω·ξ and for β + ξ, linear orders","Over linear orders: two closed tuples, also in two worlds, have the same table iff there is an isomorphism between them; an increasing tuple is closed iff its table belongs to one class of tables, the same for all worlds")
rec=f('`Omc.rec_mul`',"A function from names to names, given as a set, sends each closed tuple to an increasing tuple with the same abstract table iff it comes from an increasing function from Y to Y′; Y, Y′ any linear orders; for ω·ξ (names over ω + Y and ω + Y′) and for β + ξ (names over Y and Y′; β then goes to the β′ of the second world)","Over linear orders: a function from names to names, given as a set, sends each closed tuple to an increasing tuple with the same table iff it comes from an increasing function from Y to Y′ (for ω·ξ the names are those over ω + Y and ω + Y′; for β + ξ those over Y and Y′, and β must go to the β′ of the second world)")
pw=f('`Hnd.pw_iff`'); assert not R,R
obj="""**The objects.** The names are now finite sums of powers ω^e, e from a linear order X; the *world* is the set ω^X of these names. There is one map S on the names, S(ξ) = β + ξ for a name β, or S(ξ) = ω·ξ. A finite set of names is *closed* if it contains 0; if it contains, for each two members x and x + d with d ≠ 0, also the sum of x and the first term of d; and if it contains with a value S(x) also x. A *closed tuple* is a closed set in increasing order. Its *table* lists the facts about its places: which member is 0; which of two steps between members is at most as long as the other; which steps are a single power; where y = S(x); which members are values of S. A *copy* of it is an increasing tuple with the same table; least and minimal copies are defined as in section 3.

The maps are given by arithmetic on names. That closed tuples and copies are those of the definition with maps on ordinals is proved for the usual numbers only [for β + ξ `Std.closedB_true`, `Std.copB_true`; for ω·ξ `Omr.closedM_true`†, `Omr.copM_true`†; for functions on names `Omr.keepB_emb`†, `Omr.keepM_emb`†].

*The worlds, and both maps.*

"""
why="""In the rows on least copies, comparison and tables, BΣ⁰₂ and IΣ⁰₂ are needed because β may have a nonstandard number of terms: for β with a fixed ordinary number of terms RCA₀ is enough for all four [`Hnd.all_fix`]. For minimal elements the reason is the number of members of the closed set, not β: β = 0 is enough for IΣ⁰₂ [`Hnd.min0_iff`], and for a fixed ordinary number of members RCA₀ is enough [`Hnd.minB_fix`]. In section 3 the same statement was equivalent to BΣ⁰₂. The difference: here the members are partial sums, and when a sum goes down, its later terms may go up.

*The map ω·ξ.* Except in the first row the worlds are ω^(ω + Y), Y a linear order, so that the map exists on the names.

"""
end="""

RCA₀ proves neither of the two well-orders *(standard)*.

For β + ξ the list may depend on the well-order and on β. In general it cannot be the same for all well-orders, even for one β and one point [`Ref.no_common`; read by `audit-combined-17`]. The strength is:

| Number m of points, and β | Equivalent to | In every model | Derivable | Read by |
|---|---|---|---|---|
| all m at once, all β | BΣ⁰₂ and "ω^(ω²) is a well-order" | `Reb.reb_iff` | `Syn.reb_prv` | `audit-combined-12` |
| one m ≥ 2, each by itself, all β | the same | `Ref.rebM_iff` | one sentence for each ordinary m: `Syn.rf_prv` | `audit-combined-17` |
| m = 1, all β | ω^ω is a well-order | `Ref.rebM_one` | `Syn.rf_one_prv` | `audit-combined-17` |
| one ordinary m ≥ 1, all β with at most n terms, n one ordinary number | ω^ω is a well-order | `Ref.rebF_iff` | one sentence for each m and n: `Syn.rfF_prv` | `audit-combined-17` |

"""
res="""### The restriction theorem

It reduces other properties to closed sets. Let m ≥ 1 be a number of points. The *type* of an m-tuple of names is the table of the least closed set around it, with the places of the m points in it. Take a property of m-tuples that depends only on the type. The theorem says: there is a finite list of types such that the minimal tuples with the property are exactly the least tuples of these types, and each tuple with the property lies above one of them, place by place. In a model a property is given by a *set* of types.

Without a map, that is, for S(ξ) = ξ, and for ω·ξ over ω + Y one list serves for all well-orders. The strength is that of a well-order [read by `audit-combined-9`]:

"""
s=s[:i]+obj+hd+pw+'\n'+iso+'\n'+rec+"\n\n*The map β + ξ.*\n\n"+hd+'\n'.join(B)+"\n\n"+why+hd+'\n'.join(M)+"""

With this choice of the worlds ω·ξ adds nothing to the case without a map: the finite exponents of a closed set are fixed by its table, and the others are moved as if there were no map. So one set compares all least copies for all well-orders Y at once [`Omc.cmp_all`]. One function to all least copies needs ACA₀ also here: over an infinite Y it shows the first m elements of Y for all m [`Omr.first_of_leaFM`†].

"""+res+tab+end+s[q:]
r("""- A derivation exists; nobody has seen one, and there is no bound for its length.""","""- For each sentence called derivable a derivation exists; none has been written down, and no bound for its length has been given.""")
r("""but its right side uses definitions, and these a reader has to read.""","""but what it should say is given by definitions, and these a reader has to read.""")
r("""it is not claimed that RCA₀ does not prove the well-order of the canonical tapes, or that KT(Σ) is needed for it.""","""it is not claimed that KT(Σ) is needed for the well-order of the canonical tapes, or that RCA₀ alone does not prove it.""")
r("""for ω·ξ `RoadWeakBaseOmc*.lean`, with the sentences in `RoadWeakBaseOmcSen.lean`; notes""","""for ω·ξ `RoadWeakBaseOmcSen.lean`, `RoadWeakBaseOmrSen.lean`; for the restriction theorem `RoadWeakBaseResUp.lean`, `RoadWeakBaseReaSen.lean`, `RoadWeakBaseRebSen.lean`, `RoadWeakBaseRefSen.lean`; notes""")
r("""`restriction-models`, `restriction-beta`, `restriction-fixed`, `omega-rest`, `restriction-all`, `omega-column`.""","""`omega-column`, `omega-rest`; for the restriction theorem `restriction-models`, `restriction-all`, `restriction-beta`, `restriction-fixed`.""")
open(p,'w').write(s)
