"""page.py: the changes of audit-mixed to lanes/main/mixed/EXPOSITION.md (old text, new text; each old text occurs once)."""
P='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/mixed/EXPOSITION.md'
C=[
("in a module of `lean/LogicUnity/CrossRepo/`; a star \\* marks one from `Extra.lean` in the folder named below. *(Hand)*","in a module of `lean/LogicUnity/CrossRepo/`. *(Hand)*"),
("A dagger † marks a theorem whose statement no audit has read; the others were read by at least one session that did not write them (in `lanes/main/agents-2026-12-23/`: `audit-10`, `audit-28`, `claims-audit` and others; and `lanes/astra/R-roadmap-2`). The files `Names.lean` and `Extra.lean` in `lanes/main/agents-2026-12-23/mixed-page/scratch/` print the statement and the axioms of every name on this page.",
 "A dagger † marks a theorem whose statement was read only by the session that wrote it; the others were read by at least one session that did not write them (in `lanes/main/agents-2026-12-23/`: `audit-10`, `audit-28`, `claims-audit`, `audit-mixed` and others; and `lanes/astra/R-roadmap-2`). The file `Names.lean` in `lanes/main/agents-2026-12-23/audit-mixed/scratch/` prints the statement and the axioms of every name on this page."),
("[`hasRankRaw_unique`†]","[`hasRankRaw_unique`]"),
("[`core_is_segment`†, `core_countable`†]","[`core_is_segment`, `core_countable`]"),
("those for the function F⁺ instead of F [`rank_raise`†]. For F = ε, F⁺ enumerates the ordinals a > 0 such that for every q < a the Veblen function with a at place q and 0 elsewhere has the value a [`large_range`†]; the first of them is the large Veblen ordinal [`large_zero`†].",
 "those for the function F⁺ instead of F [`rank_raise`]. F⁺ enumerates the ordinals a with F(a) = a such that for every q < a the Veblen function over F, with a at place q and 0 elsewhere, has the value a [`large_mem`]. For F = ε one can take the usual Veblen function (over ω^ξ) and a > 0 instead [`large_range`]; the first value of F⁺ is then the least such a, which the library takes as the definition of the large Veblen ordinal [`large_zero`]."),
("and count its values above x. The rank of the new tape is the value number a,","and count its values above x, from 0 on. The rank of the new tape is the value number a,"),
("or back to earlier letters [`move_eq`†].","or back to earlier letters [`move_eq`]. (Places are counted from 0, without the argument of the function.)"),
("C ≤ x < H [`mixed_ranked`\\*†].","C ≤ x < H [`mixed_ranked`†]."),
("For the base ε the comparison is a computable function in the sense of mathlib [`mixed_compare`†]. For two different functions F and G the ranks are different ordinals, but two terms compare in the same way over both [`mixed_agree`†].",
 "For the base ε there is a computable function in the sense of mathlib that decides for two Mixed tapes whether the first rank is at most the second [`mixed_compare`]; about its answers on other tables this theorem says nothing. For two different functions F and G the ranks of one term can be different ordinals, but two legal terms compare in the same way over both [`mixed_agree`]."),
("returns a finite name for the rank [`mixed_named`\\*†].","returns a finite name for the rank [`mixed_named`†]."),
("- There is a name for each Mixed tape and for no other table [`chain_name_domain`†]. It is a pair of numbers (n, c): n stands for one of a sequence of fixed tapes, and c for a tape that the rules reach from it. The name denotes the exact rank, n is as small as possible, and names are compared by a program [`chain_name_exact`†]. Two tapes have the same name if and only if they have the same rank [`chain_name_equal`†].",
 "- There is a name for each Mixed tape and for no other table [`chain_name_domain`]. It is a pair of numbers (n, c): n stands for one of a sequence of fixed tapes, and c for a path through the rules from it to a tape whose rank is a successor x + 1; the pair denotes x. The name denotes the exact rank of the Mixed tape, n is as small as possible, and names are compared by a program [`chain_name_exact`]. Two Mixed tapes have the same name if and only if they have the same rank [`chain_name_equal`]."),
("- On canonical tapes the order of the names is the order of the ranks [`chain_name_order`†]. Names denote also ordinals below H that are no Mixed ranks; above each name there is that of a Mixed tape with the same n [`chain_name_cofinal`†].",
 "- An ordinal can have many names. Give each canonical tape the *first* name of its rank (least n, then least c). Then the order of these names is the order of the canonical tapes [`chain_name_order`]. The pairs denote exactly the ordinals below H [`spectrum`], also those that are no Mixed ranks; above each pair that denotes something lies the first name of a canonical tape with the same n [`chain_name_cofinal`]."),
("- C + 1 [`succ_attained`\\*, `missed_succ`\\*].","- C + 1 [`succ_attained`, `missed_succ`]."),
("- every Hₙ [`heights_attained`\\*, `missed_heights`\\*];","- every Hₙ [`heights_attained`, `missed_heights`];"),
("Such a list is a *chart* [`Admitted`, `sound`†]. The definition is finite.","Such a list is a *chart*; the number i stands for the critical point of the 2ⁱ-th left power of j [`Admitted`, `named`]. The definition is finite."),
("That tape is not Mixed [`counter_not_mixed`\\*†].","That tape is not Mixed [`counter_not_mixed`]."),
("Let s ⊴ t mean: s embeds into t as a tree.","Let s ⊴ t mean: s = t is a constant, or s ⊴ an argument of t, or s and t begin with the same symbol and the arguments of s embed into those of t, first into first, second into second, third into third."),
("special case of Kruskal's theorem [`Four.wqo`†].","special case of Kruskal's theorem [`Four.wqo`]."),
("| Steps (a), (b), (c) and linearity as theorems about the standard numbers, without ranks of tapes [`covers_iff_emb`, `covers_clash_free`†, `before_trans_free`†, `before_linear`†, `wo_of_tree_wqo_free`†]; a form for finite sequences [`break_of_tree_pair`†] | Lean | first step: audit 10; the rest: used, not audited |",
 "| Steps (a), (b), (c) and linearity as theorems about the standard numbers [`covers_iff_emb`, `covers_clash_free`, `before_trans_free`, `before_linear`, `wo_of_tree_wqo_free`]; if the trees of two members i < j of a sequence embed, the sequence does not descend at some place from i to j [`break_of_tree_pair`]. The proofs use no ranks of tapes; ordinals occur in them only for laws of arithmetic of notations below ε₀ | Lean | audit 10 and `audit-mixed`; the definitions agree with section 2 of the paper proof |"),
]
if __name__=="__main__":
    import sys
    s=open(P).read();bad=0
    for o,n in C:
        c=s.count(o)
        if c!=1: print(c,o[:70]);bad=1
    if not bad and 'apply' in sys.argv:
        for o,n in C: s=s.replace(o,n)
        open(P,'w').write(s);print('applied',len(C),'left: stars',s.count('\\*'),'daggers',s.count('†'),'words',len(s.split()))
    elif not bad: print('all',len(C),'occur once')
