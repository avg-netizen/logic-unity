"""One use, 23 December 15:00: lines for the modules that came after e3f4502."""
t=open('lines.txt').read()
A={'PlainRunProof':'''PlainRunJoint|Statements only: the joint class as a whole; which sums, products and powers stay in it.
PlainRunJointProof|These statements hold.
PlainRunNames|Statements only: the parts of an ordinal, the natural sum, numbers of names, several tapes with one counter.
PlainRunNamesProof|These statements hold.
PlainRunParts|Parts, natural sum and multiplication from the left: agreement with the library, and the programs.
PlainBase|Statements only: names over other bases than the epsilon step.
PlainBaseProof|These statements hold.''',
'MainMeasCalcMove':'''MainMeasMovOrd|Patterns with partial maps along an ordinal: occurrence in terms of ordinal arithmetic; the least ordinal along which one occurs.
MainMeasMovDeg|Whether such a pattern occurs along ω^r is a finite search.
MainMeasMovNat|Its minimal copies along ω are finitely many, below a known bound, and are listed by a program.
MainMeasMovProg|These programs are primitive recursive.
MainMeasSumGame|Types of tuples of ordinals with order and addition, by games of k moves.
MainMeasSumDef|Every ordinal below θ with a definition from < and + without parameters lies below ω^(ω^ω).
MainMeasSumOrder|The club filter decides the relations definable from < and +; so there is a structure with a measure that has addition.
MainMeasSumFn|Its functions: at almost all points of the form x·c + g(s).
MainMeasSumName|Every point of its iterates has a finite name.
MainMeasSumComp|Normal form and comparison of these names, both primitive recursive.
MainMeasSumRec|A map between the iterates is a shift iff it keeps sums, the maps x ↦ x·ω^(ω^j), 1 and the closed points; the last three conditions are needed.
MainMeasSumFin|Finitely many of these maps are not enough.
MainMeasPatLin|Small vectors of natural numbers with the same comparisons of sums.
MainMeasPatTab|Order and sums of finite tables of powers of ω, read by a finite automaton.
MainMeasPatPt|Patterns of points with order, sums, closed points and 1, given by tables.
MainMeasPatPress|Below every copy of such a pattern along ω there is one from a finite list; all infinite index orders carry the same patterns.
MainMeasPatLow|With sums a pattern can fail to have a least copy; it has finitely many minimal ones along ω.''',
'MainCoitSigNext':'''MainCoitLevDef|The constructible hierarchy over a predicate.
MainCoitLevIn|A hierarchy of sets of ordinals is an element of a constructible level shortly above.
MainCoitLevCalc|Definable relations without writing formulas.
MainCoitLevPair|Pairing inside the hierarchy, and closed ordinals below a regular cardinal.
MainCoitLevRec|A definable recursion can be carried out inside the hierarchy if there is room above.
MainCoitLevStep|Truth in the constructible levels as such a recursion.
MainCoitLevName|Names below a closed ordinal denote exactly the sets of the levels.
MainCoitLevAmple|Ordinals with room for the recursion ("ample"): all uncountable cardinals, and many others.
MainCoitLevSame|Up to an ample ordinal the hierarchy and the constructible levels have the same sets of ordinals.
MainCoitLevMeasure|A normal measure on all subsets gives starting structures for every such hierarchy.
MainCoitInnCode|Numbers for tuples, substitution and least values inside the hierarchy.
MainCoitInnMeas|A measure for the sets of its own hierarchy only: the exact condition for a structure with a measure.
MainCoitInnShort|Two such structures: with well-ordered iterates the shorter one is an initial part of the longer one.
MainCoitInnNormal|Such a measure is complete for sequences inside; normal measures on all subsets are examples.
MainCoitInnLong|The starting structure may be longer than θ.
MainCoitLitLev|Definable relations over the constructible levels; replacing the predicate by one on subsets of κ.
MainCoitLitTup|Relations between ordinals as sets of tuples in the levels.
MainCoitLitNormal|"Normal measure of L_δ[V]" without numbers of sets, and its agreement with the condition above.
MainCoitLitClub|Such a measure is complete for sequences in L_δ[V]; examples, among them the club filter at the length of an iterate.
MainCoitLitUni|Relations given by one formula at all levels.
MainCoitLitLos|Such relations pass to the iterate.
MainCoitLitLong|The length of the iterate of an ample structure is ample; its sets without a condition on the length.
MainCoitLitGood|Truth of names is given by one formula at all levels.
MainCoitLitBin|Membership and equality of named sets pass to the iterate.
MainCoitLitGraph|The function from names to sets is an element of the levels.
MainStageThreeEx|For the page on stage 3: limits in structures with definable choice; different structures with a common large set.
MainStageThreeLev|For the page on stage 3: what it needs on the levels over a measure and over the club filter.
MainStageThreeCalc|For the page on stage 3: one list of minimal copies serves all infinite ordinals; no single map can be left out.''',
'MainTrackOrdTests':'''MainTrackRes|Names from patterns of resemblance of order two: relabelling never changes the value, so the laws fail for them with relabelling as arrow.
MainTrackResFrame|What is left of the laws without "every name becomes a mark", and all families that obey it with a split.
MainTrackResCore|Over the core of these patterns no arrows that preserve R₁ have the laws; all laws but one can be had.
MainTrackResCommon|What the four families and the patterns have in common.'''}
for k,v in A.items():
    l=[x for x in t.split('\n') if x.split('|')[0]==k];assert len(l)==1,(k,l)
    for x in v.split('\n'): assert '\n'+x.split('|')[0]+'|' not in t,x
    t=t.replace('\n'+l[0]+'\n','\n'+l[0]+'\n'+v+'\n')
open('lines.txt','w').write(t)
p='maplib.py';t=open(p).read()
for a,b in [("'rootResults','runResults',","'rootResults','runResults','jointResults','countResults','baseResults',"),("'runResults':'L',","'runResults':'L','jointResults':'J','countResults':'N','baseResults':'B',")]:
    assert t.count(a)==1,a;t=t.replace(a,b)
open(p,'w').write(t)
p='make.py';t=open(p).read();a="('L','`runResults`'),";assert t.count(a)==1
open(p,'w').write(t.replace(a,a+"('J','`jointResults`'),('N','`countResults`'),('B','`baseResults`'),"))
