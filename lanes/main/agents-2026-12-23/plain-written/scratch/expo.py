# builds cross-root/EXPOSITION.md from old.md (state of 5eaadc6) and the new text here; prints what did not survive
import re,sys
from paras import paras
P=paras(open('old.md').read())
used=set()
def o(i,*reps):
    used.add(i); t=P[i]
    for a,b in reps:
        assert t.count(a)>=1,(i,a); t=t.replace(a,b)
    return t
N=[]
def a(*xs):
    for x in xs: N.append(x.strip('\n') if isinstance(x,str) else o(x))
a(0,1,
o(2,('section 6 says','section 7 says')),
o(3),
'''**How to read this.** Sections 1 to 7 are the main text. The appendices A to E, for sections 1, 2, 3, 4 and 6, hold the long definitions, the tables and further results. Lean names that begin with `Plain.` belong to definitions that repeat this text as worded; theorems show that they agree with the library.''',
4,5,6,7,8,9,10,11,12,13,14,15,
'''The module `RoadCrossRootPlain` repeats these definitions line by line, and its rank is that of the library on every valid tape [`Plain.plainRank_iff`]; more on this, and an example for rule 5, in appendix A.''',
17,18,19,21,22,
'''## 2. The recursive class''',25,
'''**Descriptions.** The ranks of these tapes are written as finite terms over one constant C, a countable ordinal that comes from Carlson's patterns of resemblance. A *description* is ε_f with f < ε₀, or ε_c with a finite sum c of powers of ω whose first exponent has the form v + f, where f < ε₀ and v is the value of an *expression*.
Expressions are C itself and the terms `S_n(p, q, c)`, with expressions p and q: the c-th value above p of a function F_n[p,q], which belongs to a hierarchy of Veblen type over the function a ↦ ε_a. The *rank* of a description is its value, always an epsilon number. A condition, *well formed*, excludes double notations: two well-formed descriptions with the same rank are equal [`Desc.unique`]. Appendix B.1 has the full definitions, and B.10 that of C.''',
'''**Blocks.** A *jump* is a pattern of rows with a normal function G; put after a block whose rank is an epsilon number, it leads to the next value of G. The simplest one is the *ε-jump* (3,4,j,j+1)(0,1,2,j,j+1,j+2)/3 at row number j, with a ↦ ε_a: it leads from an epsilon number to the next one. Every other jump used in this class has a number n and two suitable blocks, its *position* and its *coefficient*. If these have the ranks p and q, its function is F_n[p,q].

The blocks of the class are written by finite *trees*. A tree is a *leaf*, that is a block that is read directly, or it is composed of a smaller tree, the *base*, and rows after it. Mostly these rows form a *word*: jumps, blocks that are placed after them, and rows that point back to earlier places. A word has an *amount*, an ordinal: a jump with a placed block of rank x has the amount x; two words after each other have the sum of their amounts; a row that points back to the beginning of a word multiplies its amount by ω. If the base has the rank z, the word the amount c and the jump the function G, then the rank is G(o + c), where o is the least ordinal with G(o) > z.
Not every tree has a description; the conditions, the three kinds of leaves, and tables with the rows and the amount of every constructor are in appendix B.''',
51,52,53,54,o(56,('is a condition on the term [`Att`]:','is a condition on the term [`Att`], stated in appendix B.7.')),
'''For example, ε_(ω^ω) is a rank of the class, and ε_(ω^ω+1) is not. C is one, and ε_(C+1) is not, although the 8 rows of C followed by an ε-jump are a valid tape with this rank.''',
59,60,61,
'''The words "of the class" are needed: ε₀ is also the rank of a valid stable tape with 5 rows outside the class [`seed_shorter`], and for other ranks the difference has no bound [`shorter_outside`; appendix B.8].

Appendix B contains more on this class: a bound for the number of calls that the program makes, which is polynomial in the number of rows; when two trees or two words write the same rows; which constructors are needed; and a well-quasi-order on the blocks that respects the ranks.''',
73,74,
o(75,('defined below;','defined in appendix C;')),
'''Assembled blocks are built from two kinds of simple blocks by appending rows. From blocks with the ranks x and y one gets blocks with the ranks x·y, x^y, x^x and the limit of x, x^x, x^(x^x), …; and from ε_a and y < ω^ω one with the rank ε_(a+y).''',
80,81,
P[78].split('\n')[1].replace('the search described below','the search').replace('**In these terms the result is:** if','**In the terms of section 1:** if'),
79,
'''**Canonical tapes.** Every tape of the class has a canonical tape. It is in the class [`canonZ_in`] and has the same rank [`canonZ_rank`], and two tapes of the class have the same canonical tape exactly if they have the same rank [`canonZ_iff`]. It need not be the shortest one (appendix C).''',
83,
'''The sum is always in the class [`plusZ_in`]. The product and the power are in the class exactly if x·y and x^y are ranks of the class, which a test on terms decides [`mulZ_iff`, `powZ_iff`]. They need not be: C·C is not such a rank [`square_out`]. The exact conditions are in appendix C.''',
'''## 4. Larger classes''',
'''Four more classes, `OrdP`, `OrdW`, `OrdK` and `OrdC`, are defined like the joint class. They have the same closure properties (the last two points of the definition), and they contain the tapes for which rule 5 is never used. They differ in their blocks, and `OrdK` and `OrdC` have some further tapes. For these two we need names for ordinals.''',
o(89,('rows J_(n+1) of section 2 at row 9','jump J_(n+1) of appendix B.2 at row 9'),('the function F_(n+1) above C','the function F_(n+1) of appendix B.1 above C')),
'''An ordinal below H can have several names; a program computes from any of them a *canonical* one [`canN`], and each ordinal below H has exactly one canonical name [`canon_all`].''',
'''**All classes at a glance.** "Decided" and "compared" mean by a program that is proved correct. "On ranked tapes" means: on valid tapes that have a rank the search ends with yes or no; on every tape an answer is right; no bound for the search is known.

| Class | Its blocks | Ranks | Ranks closed under x+y, x·y, x^y | Membership | Order of two ranks |
|---|---|---|---|---|---|
| recursive | those of trees with a description | the attained descriptions, all of them epsilon numbers | no | decided on every tape | compared |
| joint, `OrdZ` | recursive and assembled | normal terms whose exponents are below ε_(ω^ω) or of the form d + n | x+y yes, the others no | decided on ranked tapes | compared by terms |
| `OrdP` | those of `OrdZ`, and x·y, x^y, x^x of its blocks | normal terms with attained descriptions only | yes, by programs | decided on ranked tapes | compared by terms |
| `OrdW` | those of `OrdP`, and trees whose parts are such wider blocks | normal terms over a wider set of epsilon numbers | yes, by programs | decidable on ranked tapes, but by a program that is not usable | the same |
| `OrdK` | those of `OrdZ` and further ones; also all tapes reached from the chain | all ordinals below H | yes; x+y by a program | decided on ranked tapes | compared by names |
| `OrdC` | those of `OrdK` and some of the chain, and x·y, x^y, x^x of its blocks; also all tapes reached from the chain | all ordinals below H | yes, without a program for tapes of `OrdC` | decided on ranked tapes | right where it answers; not proved to answer for all pairs |''',
85,
'''Its ranks are the smallest set that contains 0, ω and the ranks of the well-formed attained descriptions and is closed under x + y and x^y [`rankP_least`], and programs return tapes of `OrdP` for sum, product and power without any condition [`sumP_spec`, `mulP_spec`, `powrP_spec`].''',
'''**Wider letters.** In the class `OrdW` the trees themselves are more general. The bases, the positions and coefficients of the jumps, and the blocks placed in words can again be blocks of this wider kind, with conditions on their ranks; for instance a block of rank C·C can be placed after a jump. All blocks of `OrdP` belong to them, so `OrdW` contains `OrdP` [`ordP_ordW`].
Its ranks are described exactly by terms [`ordW_ranks`] and as a least set [`rankW_least`]. It is closed under sum, product and power without conditions [`addW_spec`, `timW_spec`, `powW_spec`], and its tapes have canonical tapes [`canonW_iff`]. **The programs for this class search through all trees below a bound. They show that the questions are decidable, but they cannot be used, and they were not run.**''',
'''**Classes with names.** '''+P[90].split(' An ordinal below H can have several names;')[0]+''' The class `OrdC` contains both `OrdK` and `OrdP` [`OrdK.toC`, `OrdP.toC`], and its ranks are those of `OrdK` [`ordC_ranks`]. The further blocks and the blocks of `OrdC` are defined in appendix D.''',
'''In all three classes every tape has exactly one rank in the sense of section 1. For `OrdP` a program gives a term for it [`Plain.classP_answer`], for `OrdK` a name [`Plain.classK_answer`], and for `OrdC` it is below H [`Plain.classC_rank`]. The precise statements are in appendix D.''',
'''**Which class contains which.**

- The recursive class is contained in `OrdZ`, and `OrdZ` in `OrdP` and in `OrdK` [`OrdZ.toP`, `ordZ_in_ordK`]. `OrdP` is contained in `OrdW` and in `OrdC`, and `OrdK` in `OrdC`.
- '''+P[97]+'''
- `OrdC` is larger than `OrdP` and `OrdK` together [`newT_spec`]. Neither of `OrdW` and `OrdC` contains the other, and neither of `OrdW` and `OrdK` [`ordW_ordC`].
- For the ranks the picture is simpler: they form a chain. The ranks of `OrdZ` are ranks of `OrdP`, these are ranks of `OrdW`, and these are ranks of `OrdK`. Every step is strict [`ordZ_lt_ordP`, `rank_chain`]. `OrdK` and `OrdC` have all ordinals below H. From a tape of `OrdW` to a tape of `OrdK` with the same rank no program is given.''',
98,99,
'''## 5. Computing with names''',
'''By section 4 the canonical names stand one to one for the ordinals below H, in the same order [`ordIso`], and the order is decided. The following programs are defined on all canonical names. They work by search; no bound for their running time is known, and they can be slow already at the rank of a tape with 15 rows.

**Arithmetic.** There are programs for x + y, x·n and x·ω [`ord_add`, `ord_nsmul`, `ord_mulW`], for the difference that solves y + z = x if y ≤ x [`ord_sub`, `sub_unique`], and for the question whether x is zero, a successor or a limit [`kindC_spec`]. Every name is split into its *parts*: the powers of ω, in non-increasing order, whose sum it is [`parts_unique`].
Adding the lists of parts gives the natural sum [`ord_nsum`]. From the left a name can be multiplied by ω and by a number n [`ord_wmul`, `ord_lmulN`] and divided by them, with remainder [`divW_unique`, `divN_unique`]. Most of these operations also exist for tapes of `OrdK`; the results are the tapes of canonical names [`tapeC_canon`], which is another choice of canonical tapes than in section 3. For products and powers in general there is no program on names.

**Fundamental sequences.** If a tape falls under rule 4, its rank is the supremum of the ranks of its calls. So the calls give a sequence for a limit ordinal. For the canonical name u of a limit ordinal, take the canonical tape of u and apply rules 2 and 5 until rule 4 applies; u[n] is the canonical name for the rank of call n of the tape so reached [`fs`]. For the others let (u+1)[n] = u and 0[n] = 0.

- For a limit u the names u[0], u[1], … increase strictly, and their supremum is u [`fs_strict`, `fs_lub`].
- The choice of the tape does not matter as long as it comes from the chain: every tape of the same rank that falls under rule 4 and is reached from some T_m by calls gives the same sequence [`fs_any`]. Other tapes can give other sequences, already for ω [`two_seqs`].
- *Bachmann's property:* if u[n] < v < u, then u[n] ≤ v[m] for every m [`bachmann`].
- Let v be a limit, and let no part of u be smaller than the first part of v. Then (u + v)[n] = u + v[n] [`fs_add`]. Without the condition this can fail [`fs_add_fails`].

*Examples:* ω[n] = 2^(n+1) [`fs_omega`] and (ω^ω)[n] = ω^(2^(n+1)) [`fs_omW`]. No formula is given for the sequences of epsilon numbers.

**Hardy functions.** These sequences define functions on the natural numbers: h_0(n) = n, h_(x+1)(n) = h_x(n+1), and h_x(n) = h_(x[n])(n) for a limit x [`hardy`]. Each is computed by a program from the name of x. Every h_x is strictly increasing [`hardy_strict`], and if v < u, then h_v(n) < h_u(n) for all n from some number on [`hardy_lt`]; this number is not computed.
For example h_ω(n) = n + 2^(n+1) [`hardy_omega`], and h_(u+v) is h_u after h_v under the condition for sums above [`hardy_add`]. The same two statements hold for the fast-growing functions [`fast_strict`, `fast_lt`]. Nothing is claimed about the theories in which these functions are provably total.''',
'''## 6. Names at other bases''',
'''The ε-jump can be replaced by other patterns of rows. A *supported base* is, roughly, such a pattern T for a normal function F whose values are epsilon numbers; put after a block whose rank is an epsilon number, it leads to the next value of F. The ε-jump is one, for a ↦ ε_a. From a supported base for F one constructs one for the function that enumerates the fixed points of F [`Jumps.derivative`]. Each has its own chain and its own names.

Three programs look for names over such bases. If one of them answers on a tape, then the tape is valid and has a rank, and the answer is a name of it [`nameB_right`, `nameN_right`, `nameP_right`]. Each has a class of tapes on which it gives one and the same name at all large budgets [`nameB_answers`, `nameN_answers`, `nameP_answers`]. For example, one of them names a tape with 10 rows whose rank is the first fixed point of a ↦ ε_a. Definitions, classes and examples are in appendix E.''',
'''## 7. What is not known''',110,
o(111,('gives neither a rank nor a comparison.','gives neither a rank nor a comparison.\n- **`OrdC` and `OrdW`.** There is no proof that the comparison for `OrdC` answers for every pair of tapes, and no program that names every tape of `OrdC`. For `OrdW` there is no usable program. No class that contains both is studied here.'),
 ('in the sense of section 5','in the sense of appendix E'),('for ζ we have one [`zeta_rank`]','for the first fixed point of a ↦ ε_a we have one [`zeta_rank`]')),
# ---- appendices
'''# Appendices''',
'''## A. To section 1''',
o(16,('repeats this section up to here line by line','repeats section 1, up to the examples, line by line')),
o(20,('this is the tape above it in the table.','this is the tape above it in the table of section 1.')),
'''**The two operations in Lean.**''',
o(23,('These definitions, too, are','The definitions of the sum and the ω-pointer, too, are')),
'''## B. To section 2: the recursive class''',
'''### B.1 Descriptions''',
o(26,('explained at the end of this section.','explained in B.10.')),27,28,29,
'''### B.2 Jumps''',30,31,32,33,
'''### B.3 Trees''',34,
o(35,('assembled blocks of section 3','assembled blocks of appendix C'),('The last two kinds are defined after the words;','The last two kinds are defined in B.5;')),
'''### B.4 Words''',36,37,o(38,('an assembled block (section 3)','an assembled block (appendix C)')),
'''### B.5 The other leaves''',39,40,41,
'''**The rank of a written block** [`Plain.WRank`]. The block of C has the rank C. Now let a block consist of P, the jump and a list of items, as above. Let p and q be the ranks of P and Q, G the function F_n[p,q], and o the least ordinal with G(o) > p. The rank is G(o + y), where y is what the list of items *adds* [`Plain.Adds`]:

- The empty list adds 0.
- If a list adds x, then with one more item, the jump with a block of rank r placed over its start, it adds x + r.
- Let the last item be a row that points to the start of item i, and let t be the part of the list from item i up to, but without, this row. The list adds the supremum of what the following lists add: remove the last row, and write t once, twice, three times, and so on, one after the other. In each copy the rows that pointed into t point to the same place of the copy; the others point where they did.

Often no limit is needed. Let s be the part before t, let it add x, and let no row of t point to an item of s. If t alone adds z, then the list with its last row adds x + z·ω [`Plain.adds_closed`]. In particular a row that points to the first item multiplies by ω [`Plain.adds_first`].
*Example* for the other case: two blocks of the ranks x and y, each after its jump, then a row that points to the first item, then a row that points to the second. This list adds (x+y)·ω^ω [`Plain.adds_example`].

These rules give exactly one ordinal for every written block of level 0. It is the value of the description that `describe` computes [`Plain.written_rank`], and the rank of section 1 [`Plain.wrank_iff`].''',
42,43,44,
'''### B.6 Amounts and descriptions of composites''',45,46,47,48,49,50,
'''### B.7 Number of calls, and which ranks occur''',55,
'''**Which ranks occur.** By section 2 the ranks of the class are the ranks of the attained descriptions. "Attained" means:''',
57,o(58,('are not. But','are not. But')),
'''### B.8 Shorter tapes outside the class''',62,63,64,
'''### B.9 Trees, words and rows''',65,66,67,68,69,70,o(71,('the tape with 31 rows above cover','the tape with 31 rows in section 2 cover')),
'''### B.10 The constant C''',72,
'''## C. To section 3: the joint class''',
76,77,
P[78].split('\n')[0].replace('takes the blocks of section 2','takes the blocks of appendix B'),
'''**More on canonical tapes.** '''+o(82).replace('**Canonical tapes.** ',''),
'''**When sum, product and power are in the class.** P and Q are in the class and have the ranks x and y.''',84,
'''## D. To section 4: the larger classes''',
'''**`OrdP`.**''',86,87,
o(91,('the table in section 3','the table in appendix C')),
o(92,('basic blocks in section 3','basic blocks in appendix C')),
93,94,95,96,
'''**More on `OrdW`.** The blocks are described by the trees `Bl` with their words `Ww`, and `WideT` says that a list of rows is written by such a tree with a rank. The epsilon numbers among the ranks are no longer only those of attained descriptions: for a sum c of powers ω^e, where every e is itself a rank of the class and is below ε₀ or at least C, ε_c is a rank too [`rankW_least`].
Some restriction on the exponents is needed: ε₀ is a rank of `OrdW`, and ε_(ε₀) is not [`not_eps_closed`]. Three tapes separate the classes: one with 12 rows is in `OrdW` and not in `OrdC` [`stubP_out`]; one with 18 rows and the rank ε_(ω^(C·2)) is in `OrdW` and not in `OrdC`, and its rank is no rank of `OrdP` [`wideP_out`]; and one of the chain is in `OrdK` and not in `OrdW`, nor is its rank a rank of `OrdW` [`selfT_outW`, `zr_outW`].''',
'''## E. To section 6: names at other bases''',
101,102,o(103,('All statements of this section are','All statements of this appendix are')),104,
o(105,('assembled as in section 3','assembled as in appendix C')),106,107,108)
new='\n\n'.join(N)+'\n'
# ---- checks
def sents(t):
    t=re.sub(r'\n',' ',t); return [x.strip() for x in re.split(r'(?<=[.:;?])\s+',t) if len(x.split())>3]
old=open('old.md').read()
flat=re.sub(r'\s+',' ',new)
lost=[]
for i,p in enumerate(P):
    for s in ([p] if p.startswith(('```','|')) else sents(p)):
        if re.sub(r'\s+',' ',s) not in flat: lost.append((i,s))
cites=lambda t:{c for b in re.findall(r'\[([^\]]*`[^\]]*)\]',t) for c in re.findall(r'`([^`]+)`',b)}
print('paragraphs not used whole:',sorted(set(range(len(P)))-used))
print('LOST SENTENCES',len(lost)); [print(i,'|',s[:400]) for i,s in lost]
print('LOST CITATIONS',sorted(cites(old)-cites(new)))
main=new.split('# Appendices\n')[0]
print('words: main',len(main.split()),'appendix',len(new.split())-len(main.split()))
if len(sys.argv)>1: open('/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/cross-root/EXPOSITION.md','w').write(new)
for m in re.finditer(r'[^.\n]*\bsection [0-9][^.\n]*',new): print('REF',m.group(0).strip()[:170])
