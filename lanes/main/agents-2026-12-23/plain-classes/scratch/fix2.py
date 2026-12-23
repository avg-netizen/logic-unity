import os
R='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/cross-root/'
E=[]
E.append(('EXPOSITION.md','''- A *leaf*: a block whose description is found directly, not from smaller trees. There are three kinds: the assembled blocks of section 3 whose rank is an epsilon number [`Plain.leaf_iff`]; the blocks read by an older program, `describe`; and blocks computed from the terms `Src`. **The last two kinds are not defined in this text**, but only in the modules `PointerCoverMixed`, `PointerCoverNormalRank` and `RoadCrossRootCalcClosed`; the ranks of these leaves are values of expressions.''',
'''- A *leaf*: a block whose description is found directly, not from smaller trees. There are exactly three kinds [`Plain.leaves_iff`]: the assembled blocks of section 3 whose rank is an epsilon number, the *written blocks* of level 0, and the *computed blocks*. The last two kinds are defined after the words; their ranks are values of expressions.'''))
E.append(('EXPOSITION.md','''**Amounts with several jumps.** Every''','''**Written blocks** [`Plain.Written`]. For each n there are the written blocks *of level n*. They are the blocks that these rules give:

- The block of C, that is the 8 rows of C without the stem, is written, of every level.
- A written block of level n+1 is also one of level n.
- Let P and Q be written blocks of level n. Then P, followed by the jump with the number n, the position P and the coefficient Q, and by any list of items, is a written block of level n. An *item* is either this same jump again with a written block of level n placed over its start, or one row that points to the start of an earlier item.

An older program, `describe`, computes the descriptions of the written blocks of level 0, and it answers on no other blocks [`Plain.written_iff`].

**Computed blocks** [`Plain.Computed`; `Plain.computed_iff`]. Each has a *level* and a *height*, and each except the first has a *position*. The first is the block of C, with level 0 and height 0. Now let P and Q be computed blocks of the levels n and k. The next block, with the position P, consists of these rows:

- the block of C, then n+1 times J_1 without its last row;
- then h times the following, j its first row number: the ε-jump, the first four of the six rows above with k = j+2, P placed over k+2, and the row (3,4,j,k,m,m+1)/3, m its own number;
- then the jump with the number 0, the position P and the coefficient Q.

Its level is n+1 and its height is h. It is formed in three cases only. If k ≤ n, then h = 0. If k = n+1 and the position of Q has the same rank as P, then h is the height of Q plus 1. If k = n+1 and the position of Q has a smaller rank than P, then h = 1.
With p and q the ranks of P and Q, the rank of the new block is the least value of F_0[p,q] above p [`Plain.computed_rank`]. The one for P = Q = C has 28 rows, and `describe` does not read it.

**Amounts with several jumps.** Every'''))
E.append(('EXPOSITION.md','''- Comparison and canonical tapes are as for the joint class [`cmpP_spec`; `canonP_in`, `canonP_rank`, `canonP_iff`, `canonP_idem`]. On a valid tape with a rank a search decides whether the tape is in `OrdP` [`ordP_ends`]; no bound for it is computed.
''','''- Comparison and canonical tapes are as for the joint class [`cmpP_spec`; `canonP_in`, `canonP_rank`, `canonP_iff`, `canonP_idem`]. On a valid tape with a rank a search decides whether the tape is in `OrdP` [`ordP_ends`]; no bound for it is computed.
- `Plain.ClassP` repeats the definition of the class as worded, and agrees with the library [`Plain.classP_iff`]. In the terms of section 1: if P is in the class, a program gives one and the same term for all large k, and the value of this term is the only rank of P [`Plain.classP_answer`]. For every tape and every k, a term that it gives means that the tape is in the class and has the value as its only rank [`Plain.classP_right`]. The order of two such terms is the order of the ranks [`Plain.classP_compare`].
'''))
E.append(('EXPOSITION.md','''The class `OrdK` contains the joint class [`ordZ_in_ordK`], all tapes reached from some T_n by calls, and further blocks, assembled in a similar way from blocks with ranks ε_f, f < ε₀. It has the closure properties of the joint class. The ranks of its tapes are exactly the ordinals below H [`ordK_ranks`].''',
'''The class `OrdK` is defined like the joint class, with two additions: it contains all tapes reached from some T_n by calls, and the tapes with a *further block*. It contains the joint class [`ordZ_in_ordK`]. The ranks of its tapes are exactly the ordinals below H [`ordK_ranks`].'''))
E.append(('EXPOSITION.md','''There is also a class `OrdC` that contains both `OrdK` and `OrdP` [`OrdK.toC`, `OrdP.toC`]; its ranks are the same [`ordC_ranks`].
''','''

**Further blocks** [`Plain.Further`]. Two kinds are basic: the blocks of the recursive class with a rank ε_f, f < ε₀; and the blocks U for which every row has the form (0,1,2,p,j,j+1)/3 with p ≥ 3 and the tape "stem and U" is valid and has a rank. From further blocks the operations of the table in section 3 form further blocks, with the ranks given there; in the last line y < ε₀ is allowed now. There is one more operation:
if U has the rank ε_a and V the rank ω·y < ε₀, then U, then (3,4,j,j+1), then V placed over j, is a further block of rank ε_(a+y). A program reads exactly these blocks and gives their ranks [`Plain.further_iff`].

**The class `OrdC`** contains both `OrdK` and `OrdP` [`OrdK.toC`, `OrdP.toC`], and its ranks are those of `OrdK` [`ordC_ranks`]. It is defined like `OrdK`, with more blocks: all those formed by the operations for x·y, x^y and x^x, as for `OrdP`, from the blocks of `OrdK` and the blocks U whose tape "stem and U" is reached by calls from some T_n and whose rows have the forms allowed for the second kind of basic blocks in section 3.

**Results for `OrdK`.**
'''))
E.append(('EXPOSITION.md','''- Every tape of the class has a rank, and a program returns a name of it [`ordK_named`]. For two tapes of the class a program returns the order of the ranks [`ordK_compared`].
''','''- Every tape of the class has a rank, and a program returns a name of it [`ordK_named`]. For two tapes of the class a program returns the order of the ranks [`ordK_compared`].
- `Plain.ClassK` repeats the definition as worded and agrees with the library [`Plain.classK_iff`]. In the terms of section 1: if P is in the class, it has exactly one rank, and for all large k the program gives a name of it [`Plain.classK_answer`]; the names for different k may differ. On every tape and for every k, a name that it gives is a name of the only rank [`Plain.classK_right`], and from two such names the order of the ranks is computed [`Plain.classK_compare`].

**Results for `OrdC`.** `Plain.ClassC` repeats the definition and agrees with the library [`Plain.classC_iff`]. Here less is proved.

- Every tape of the class has exactly one rank, and it is below H [`Plain.classC_rank`]. A search decides on valid tapes with a rank whether the tape is in the class; on every tape its answers are right [`Plain.classC_search`].
- A second name program, with a fixed table, answers on all tapes of `OrdK` for some k. Where it answers, on any tape, the name is right [`Plain.named_spec`]. Call these tapes *named*.
- A program compares two tapes P and Q. Every answer is the order of the ranks [`Plain.classC_compare`]. It answers for some k exactly if P and Q are both named, or both in `OrdP`, or one is in `OrdP`, the other is named, and the rank of some tape that is both in `OrdP` and named lies between their ranks or is equal to one of them [`Plain.classC_compare_iff`]. That one of these cases holds for all pairs of tapes of `OrdC` is not proved.
'''))
G='| What are the rows and amounts of the trees and words of section 2? |'
E.append(('README.md','''; the leaves read by `describe` and the leaves `src` are not redefined. | |
''','''. | |
| What are the leaves of section 2 that `describe` reads, and the leaves `src`, in rows? | `PlainRead` (`written_iff`, `computed_iff`, `leaves_iff`: together with the assembled blocks these are all leaves; `computed_rank`) | |
| Do the definitions in words of `OrdP`, `OrdK` (with its further blocks) and `OrdC` agree with the library? | `PlainClasses` (`classP_iff`, `classK_iff`, `classC_iff`; `further_iff`, `blocksP_iff`, `blocksC_iff`; the recursive class enters as `TreeBase`) | |
| What do the programs answer on these three classes, for the rank of section 1? | `PlainAnswers` (`classP_answer`, `classP_right`, `classP_compare`; `classK_answer`, `classK_right`, `classK_compare`; for `OrdC` only `classC_rank`, `classC_search`, `named_spec`, `classC_compare` and the exact domain `classC_compare_iff`) | |
'''))
E.append(('README.md','`Plain{Rank,Ops,Names,Levels,Blocks,Trees,Leaves}`','`Plain{Rank,Ops,Names,Levels,Blocks,Trees,Leaves,Read,Classes,Answers}`'))
D={}
for f,a,b in E:
    s=D.get(f) or open(R+f).read()
    assert s.count(a)==1,(f,a[:60],s.count(a))
    D[f]=s.replace(a,b)
for f,s in D.items(): open(R+f,'w').write(s)
