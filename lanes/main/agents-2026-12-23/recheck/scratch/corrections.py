"""All comments in Lean modules that are to be changed: the 40 of audit-9/scratch/comments9.py (audits 6 to 9, plain-classes, plain-written) and those of audits 12, 14 to 20, 22 and
of the lanes one-relation, stage-3-names and first-reader. Only comments, no code. Written by the lane recheck; applied by the lane corrections-apply on 23 December 2026.
  python3 corrections.py list    table with file, line, old and new text; before they are applied
  python3 corrections.py applied the same table with the lines of the new text; each new text has to be there, inside a comment, and the old one gone
  python3 corrections.py check   nothing is written. For each change: the old text occurs once, inside a comment; no two changes overlap; the new text is not there yet;
                                 after all changes the file without its comments is the same as before, letter for letter; no file has uncommitted changes
  python3 corrections.py apply   the same checks first; writes only if all are passed. Then the changed modules and everything that imports them have to be built
                                 (`python3 corrections.py modules` prints them)."""
import sys,re,subprocess
R='/home/other/storage/projects/palace2/projects/logic-unity/'
D=R+'lean/LogicUnity/CrossRepo/RoadCrossRoot'
F=[
# audit-6 (e)
('audit-6','WqoWnew',"# CROSS-ROOT: letters of any rank give new ranks","# CROSS-ROOT: letters from `BlkM` give ranks outside the recursive class and `OrdP`"),
('audit-6','WqoWnew',"gives a new rank, for every attained description whose rank `ρ` is not a fixed point","gives a new rank, for every attained description `idx c` whose rank `ρ` is not a fixed point"),
('audit-6','WqoWnew',"(exactly the descriptions that the\nrecursive class does not take as letters). -/","(exactly the descriptions that the\nrecursive class does not take as letters; read off the definitions, no theorem). -/"),
('audit-6','OpsCone',"not conversely (`epsT_outP`). -/","not conversely (`index_outP`). -/"),
('audit-6','OpsUnique',"* **`canonK P p`, for `p : OrdK P`**: the tape of the canonical name.","* **`canonK P p`, for `p : OrdK P`**: the tape of the canonical name, another choice than `canonZ`."),
('audit-6','OpsNamTape',"the literal sums and ω-pointers of the class have the canonical tapes of these operations.","the literal sums and ω-pointers, with stable left part (body) and parts in `OrdK`, have the canonical tapes of these operations."),
# plain-classes
('plain-classes','FastCone',"/-- The tapes that agree with `X` except for their last row. -/","/-- Tapes that agree with `X` except for their last row, which has one of the seven shapes. The lawful ones are all among them (`mem_next`). -/"),
('plain-classes','FastCone',"/-- The tapes that agree with `X` except for their last two rows. -/","/-- Tapes that agree with `X` except for their last two rows, which have one of the seven shapes. The lawful ones are all among them (`mem_next2`). -/"),
('plain-classes','FastWalk',"`4*(X.length+4)^5+2` steps. `totalW_calls`","`4*(X.length+4)^5+2` steps, from a state with the invariant `Inv` and with an oracle for the rank. `totalW_calls`"),
('plain-classes','FastWalk',"with every\noracle for that rank and every fuel. -/","with every\noracle for that rank and every fuel, for `X` in the cone of the root and a state with the invariant `Inv`. -/"),
# plain-written: places in the exposition
('plain-written','PlainBlocks',"/-! # Assembled blocks and the joint class of section 3 of the exposition, as worded -/","/-! # Assembled blocks (appendix C) and the joint class (section 3) of the exposition, as worded -/"),
('plain-written','PlainLeaves',"/-! # The leaves and small blocks of section 2 of the exposition are assembled blocks -/","/-! # Leaves given by their rows, and small blocks (appendix B of the exposition): assembled blocks, or read by `describe` -/"),
('plain-written','PlainLeaves',"are the assembled blocks of section 3.** -/","are the assembled blocks of appendix C.** -/"),
('plain-written','PlainRead',"/-! # The two other kinds of leaves of section 2 of the exposition","/-! # The two other kinds of leaves of appendix B.5 of the exposition"),
('plain-written','PlainTrees',"/-! # Trees and words of section 2 of the exposition: the tables of rows and amounts","/-! # Trees and words of appendix B of the exposition: the tables of rows and amounts"),
# audit-7
('audit-7','PlainRead',"the blocks that the older program `describe` reads","the blocks that the program `describe` reads"),
('audit-7','PlainLevels',"of section 2 of the exposition, as worded","of appendix B.1 of the exposition, as worded"),
('audit-7','PlainClasses',"of sections 3 and 4 of the exposition, with their blocks, as worded","of section 4 and appendix D of the exposition, with their blocks, as worded"),
('audit-7','OpsFundSum',"that `v` does not absorb_part.","that `v` does not absorb."),
('audit-7','OpsFund',"/-- **The sequence depends on the ordinal only, and any limit tape of a chain cone gives it.** -/","/-- **Any limit tape of rank `u` in a chain cone gives the sequence.** Limit tapes outside the chain cones can give others (`two_seqs`). -/"),
('audit-7','OpsConeRun',"* **`run_hardy`**: `runK 0 d P n` is `hO d` of the rank of `P`.","* **`run_hardy`**: for `P` in the cone of a root `R`, `runK 0 d P n` is `hO d` of the rank of `P` along the sequences `coneSeq R`."),
('audit-7','OpsConeRun',"**`run_lt`**: larger rank, larger from some counter on (`t = 0`).","**`run_lt`**: of two tapes in one cone the one of larger rank has the larger run from some counter on (`t = 0`)."),
('audit-7','WqoXcls',"**`OrdP.toW`**: it contains `OrdP`.","**`ordP_ordW`**: it contains `OrdP`."),
('audit-7','WqoXleast',"from the seed on, for infinite such sums `c`;","from the seed on, for infinite such sums `c`, where `q` and `c` are smaller than the point;"),
('audit-7','WqoXleast',"if `p` and `q` are printable at stage `i` (`Pri`).","if `p` and `q` are printable at stage `i` (`Pri`) and `q` is smaller than the point."),
('audit-7','WqoYwrd',"* `SpW`: a list of answers is right for the rows `S`, and complete for them.","* `SndW`: a list of answers is right for the rows `S`. `CmpW`: it is complete for them."),
('audit-7','WqoYwrd',"* **`wdB_spec`**: the readings of a word from right and complete readings of shorter rows are right and complete.","* **`wdB_snd`**: the readings of a word from right readings of shorter rows are right. (Complete: `wdB_cmp` in `WqoYcmp`.)"),
('audit-7','WqoYwrd',"* `wdT_spec`: so are the readings from a table.","* The readings from a table: `wdT_spec` in `WqoYcmp`."),
('audit-7','WqoYcmp',"* **`wdF_spec`**, `wdT_spec`: the reader of words, with and without a table, is right and complete.","* **`wdF_snd`, `wdF_cmp`**, `wdT_spec`: the reader of words, without and with a table, is right and complete."),
('audit-7','UniqBack',"* **`joint_gap`**: the difference has no bound.","* **`joint_gap`**: a tape of `OrdZ` at least `n` rows shorter than every tape of the recursive class of its rank; that the class has one is not stated (true for `eps_joint`, by `class_ranks`)."),
('audit-7','UniqBack',"/-- The difference between the two classes has no bound. -/","/-- For every `n` a tape of `OrdZ` at least `n` rows shorter than every tape of the recursive class of its rank. That there is such a tape is not stated. -/"),
# audit-8
('audit-8','UniqHalf',"/-- The saving is not bounded. -/","/-- Against the length of `stem ++ tapeS (.low f)` the saving is not bounded. This is the least length in the class: `class_least` in `RoadCrossRootUniqGap`. -/"),
('audit-8','OpsSlowEx',"* **`rows_omega`**: at rank ω equality holds for every `n`. `rows_square`: at rank ω² call `n`","* **`rows_omega`**: for `tapW`, of rank ω, equality holds for every `n`; not for every tape of rank ω. `rows_square`: for `tapW2`, of rank ω², call `n`"),
('audit-8','OpsSlowEx',"**`rows_ww`**: at rank ω^ω, with","**`rows_ww`**: for `wwT`, of rank ω^ω, with"),
('audit-8','OpsSlowEx',"/-- **At rank ω the bound is attained** for every `n`:","/-- **At one tape of rank ω the bound is attained** for every `n`:"),
('audit-8','OpsSlowEx',"/-- At rank ω²: `2·2^(n+1)+2` rows","/-- At one tape of rank ω²: `2·2^(n+1)+2` rows"),
('audit-8','OpsSlowEx',"/-- **At rank ω^ω**: with","/-- **At one tape of rank ω^ω**: with"),
# audit-9
('audit-9','UniqMove',"* **`pair_joint`**: the rows 4 and 5 of every tape of the class, moved to `u`, write in two calls","* **`pair_joint`**: the rows `firstTwo` after the stem, with which the tapes `tapeS (.low f)` begin (`tape_first`), but not every tape of the class,\n  moved to `u`, write in two calls"),
('audit-9','UniqMove',"After the stem every tape of the class has a limit row and a copying row `(3,4,5,6)/1`. Moved","Let `C` begin with the stem, a limit row and the copying row `(3,4,5,6)/1`, as shortest tapes of the class at `ε_f` do (not every tape of the class). Moved"),
('audit-9','OpsNoteLaw',"/-- The shift is 0 at `ω, ω^ω, ω^(ω^3)` and 1 at `ω^(ω^ω), ω^(ω^(ω^2))`: it is not a function of the last exponent alone. -/","/-- The shift is 0 at `ω`, `ω^ω`, `ω^(ω^(ω^3))`, `ω^(ω^ω + ω)` and 1 at `ω^(ω^ω)`, `ω^(ω^(ω^2))`, `ω^(ω^(ω^ω))`. -/"),
# audit-12
('audit-12','UniqTwice',"**`two_beat_one`**: for `q ≥ 16` every tape one call away has more rows, and no tape any number of calls away has less than `13+q`.","**`two_beat_one`**: for `q ≥ 16` every valid tape one call away that is stable without its last row has more rows, and no such tape any number of calls away has less than `13+q`."),
('audit-12','UniqTwice',"For `q ≥ 16` every tape that is one call away from a flat tape of the class of this rank has more rows than `twP q`, which","For `q ≥ 16` every valid tape, stable without its last row, that is one call away from a flat tape of the class of this rank has more rows than `twP q`, which"),
('audit-12','UniqTwice',"and no tape that leads to such a tape by any number of calls has less than `13+q` rows.","and no such tape that leads there by any number of calls has less than `13+q` rows."),
# audit-14
('audit-14','BasesLeast',"some play that always moves a tape whose last part is greatest is a shortest one;","on names: some play that always moves a name whose last part is greatest attains the least final counter (on tapes: `greedy_tapes` in `WqoPlay`);"),
('audit-14','OpsGrowCount',"`lN (pos c+ω^(pos c)) j = lN (pos c) j + aN (pos c) (j-cW c)`.","`lN (pos c+ω^(pos c)) j = lN (pos c) j + aN (pos c) (j-cW c)`, the last term only for `cW c ≤ j`."),
# audit-15
('audit-15','BasesTameFive',"Whether these two have a rank is not said.","Whether these two have a rank is not said here; under a normal measure they have one (`least_five_measure` in `WqoFive`)."),
('audit-15','BasesTameFive',"so they are not `Fit`, without a decision on their rank.","so they are not `Fit`, without a decision on their rank (`Fit` contains \"ranked\"; the content is in `five_wrong`)."),
# one-relation
('one-relation','WqoLow',"exactly if this holds for all pairs of attained epsilon numbers. Whether it does is not proved here.","exactly if this holds for all pairs of attained epsilon numbers. It does: `letter_ok`, `covL_joins` in `WqoZtree`."),
('one-relation','WqoLow',"The right side is not proved here. -/","The right side is proved in `WqoZtree` (`letter_ok`). -/"),
# audit-16: the numbers of the rules as in the exposition (1 two rows, 2 last row away, 3 successor, 4 limit, 5 copy and complete)
('audit-16','BasesExactNew',"calls by rules 1 and 3 on either side, and predecessors","calls by rules 2 and 5 on either side, and predecessors"),
('audit-16','BasesExactNew',"/-- A call by rule 1 or rule 3 comes next:","/-- A call by rule 2 or rule 5 comes next:"),
('audit-16','BasesExactNew',"equal tapes; calls by rules 1 and 3 on either side;","equal tapes; calls by rules 2 and 5 on either side;"),
('audit-16','BasesUnstCone',"is stable, or no call by rule 2 leads to it.\n* **`tame_iff`**","is stable, or no call by rule 5 leads to it.\n* **`tame_iff`**"),
('audit-16','BasesUnstCone',"After a call by rule 2 this is always so.","After a call by rule 5 this is always so."),
('audit-16','BasesUnstCone',"/-- **Every tape of the cone is stable, or no call by rule 2 leads to it.** -/","/-- **Every tape of the cone is stable, or no call by rule 5 leads to it.** -/"),
('audit-16','BasesUnstCone',"take rows away at the rules 1 and 3 until","take rows away at the rules 2 and 3 until"),
('audit-16','BasesTameFive',"are two children of `R` by rule 2,","are two children of `R` by rule 4,"),
# audit-17
('audit-17','WqoGapDer',"* `der e K Y`: a code for the elements that do not lie above `K`,","* `der e K Y`: a code that covers the elements that do not lie above `K` (it may contain others),"),
('audit-17','OpsLiftStat',"This is a **definition, not a theorem**.","This is a **definition, not a theorem**; it is proved later, `gap_thm` in `WqoGapMap`."),
('audit-17','OpsLiftGap',"reduced to `GapLaw`\n","reduced to `GapLaw` (which holds: `gap_thm` in `WqoGapMap`, with `gap_law`)\n"),
# audit-18
('audit-18','PlainMain',"`Valid`, the six rules and the calls","`Valid`, the five rules and the calls"),
('audit-18','PlainMainTrees',"(After an `mk` only the same cut can\nbe used again.) -/","(A cut that an `mk` has\nused can be used again after this `mk`, also when a word to the right or a closing row has been added; not if the word of the `mk` stands to the right in a `cat`.) -/"),
('audit-18','MainCoitCompare',"* `countable_stage_fails`: at each countable stage it is false for two countable frames. So the agreement\n  is not automatic at limit stages, unlike `StageAgreed`.","* `countable_stage_fails`: at each countable stage it is false for two countable frames. This has content at\n  limit stages only: at the stage 0 and at stages with a last index one frame already disagrees with itself.\n  So the agreement is not automatic at limit stages, unlike `StageAgreed`."),
('audit-18','MainCoitCompare',"/-- **At a countable stage the agreement fails for countable frames**, at limit stages too. By `compare`\nthe same two frames agree at ℵ₁. -/","/-- **At a countable stage the agreement fails for countable frames**, at limit stages too. (At other stages one\nframe already disagrees with itself, so the content is at limit stages.) By `compare` the same two frames agree at ℵ₁. -/"),
('audit-18','MainCoitCompare',"* `initial_part`: if the sets of both iterates are levels of one hierarchy that is defined from the measure,\n  one family is a part of the other.","* `initial_part`: if levels of one hierarchy that is defined from the measure are contained in the sets of the\n  two iterates, the lower level is a part of the higher one."),
('audit-18','MainCoitCompare',"Hypothesis: the family of each iterate is a level, α and β,\nof one hierarchy over its own image measure. Then the lower one is a part of the higher one, with the same\nmeasure. For models of the form L[U] this hypothesis is a theorem; the frames here do not give it. -/","Hypothesis: the levels α and β of one hierarchy, each over\nthe image measure of its iterate, are contained in the families of named sets. Then the lower level is a part of the\nhigher one, with the same measure. If the families are these levels, this speaks about the families. For models of\nthe form L[U] that is a theorem; the frames here do not give it. -/"),
('audit-18','MainStageMeasure',"with constant names and finite supports, agreement at a limit\nstage is automatic.","with constant names and finite supports, agreement at the\nstage ω is automatic (at every limit stage, for uncountable θ: `DotMeasureGuardedComparison.stageAgreed_of_limit`)."),
('audit-18','MainStage2c',"the pointwise-minimal charts of a valid tape. Total F is needed.","the pointwise-minimal charts of a tape. Total F is needed."),
# audit-19
# Two entries for PlainArith were taken out by the lane definitions-6: the first (`TapesClosed` in the head) is applied there; the second (comment of `SeqOne`) is not needed any more,
# since the statement itself was changed to the stronger form that its comment promises.
('audit-19','MainTrackTests',"* `fresh_not_disjoint`: the product of two independent copies as a name on two disjoint supports.\n* `whole_fails`","* `fresh_not_disjoint`: the product of two independent copies as a name on two disjoint supports, as a rule for all\n  pairs; it is refuted by the pair P, P, and nothing is said about two different names.\n* `whole_fails`"),
('audit-19','MainTrackTests',"one fixed fragment of the critical predilator as a family.","one fixed fragment of the critical predilator as a family (for one exception and d below the first critical point)."),
('audit-19','MainTrackTests',"makes the product of two independent copies a name whose\nsupport is as large as both supports together. -/","makes the product of two independent copies, for all pairs, a name whose\nsupport is as large as both supports together. The proof uses a pair P, P; nothing is said about two different names. -/"),
('audit-19','MainTrack',"/-- the arrow of positions that leaves out position i -/","/-- the arrow of positions that leaves out position i (for words, tables and idempotents defined by the word uᵢ) -/"),
('audit-19','MainTrack',"/-- the positions on which a name depends, as the family defines them -/","/-- the positions on which a name depends, as the family defines them (for words, tables and idempotents by the words uᵢ) -/"),
('audit-19','MainCoitPartExamples',"and `Common` fails (`linear_not_common`).\n","and `Common` fails (`linear_not_common`).\nIt has no definable choice, and no structure on the natural numbers has; so it shows only that the fields of `Measured` do not suffice.\n"),
('audit-19','MainCoitPartExamples',"/-- **Well-foundedness can fail**, already for one index. -/","/-- **Well-foundedness can fail**, already for one index. (`linear` has no definable choice.) -/"),
# audit-20
('audit-20','MainTrackOrd',"over every order: there is only one such\nfamily. -/","over every order: there is only one such\nfamily with the laws, up to natural isomorphism. -/"),
('audit-20','MainTrackOrdForms',"and there is only one such\nfamily, the critical names.","and there is only one such\nfamily with the laws, up to natural isomorphism, the critical names."),
('audit-20','MainCoitTwoSum',"`iterable_iterate`: the property passes to the iterates.","`iterable_iterate`: the property passes to the iterates along well-orders."),
('audit-20','MainCoitTwoSum',"/-- **The iterates of an iterable structure are iterable.** With","/-- **The iterates of an iterable structure along well-orders are iterable.** With"),
('audit-20','MainCoitTwoExamples',"/-- An iterate of an iterate that is longer than its parts: along ω and then along ω the order structure is\niterated along ω + ω. -/","/-- An iterate of an iterate: along ω and then along ω the order structure is iterated along ω + ω. That this is\nlonger than its parts is not proved. -/"),
('audit-20','MainCoitTwoLong',"and that existential formulas have witnesses by functions.","and that every formula has witnesses by functions, if there are any. The\nformulas may quantify over all of A, so also over all large sets that `C` enumerates."),
# audit-22
('audit-22','MainCoitLevSame',"for the structure of `pairRule` on Ω + J. The right side does not depend on Ω, J\nor the measure. -/","for the structure of `pairRule` on Ω + J. The right side does not mention Ω, J\nor the measure; the bound `f` on θ and the length of the iterate in `len` depend on them. -/"),
# stage-3-names
('stage-3-names','MainMeasSumRec',"none of the last three conditions can be left out, even for maps that\n  keep the order.","none of the last three conditions can be left out, even for maps that\n  keep the order. (`raise_map`, `later_map`: maps of an iterate into itself; `bottom_map`: into the iterate along\n  `WithBot I`, with a new first index.)"),
('stage-3-names','MainMeasSumRec',"/-- **Order, sums, the maps `imul j` and closed points do not give a shift.** -/","/-- **Order, sums, the maps `imul j` and closed points do not give a shift.** The map goes into the iterate with a new\nfirst index; it sends 1 to the new seed. -/"),
# first-reader, item 3
('first-reader','PlainMain',"With a function f that names the ranks as above, there is a partial recursive g that compares the ranks of two tapes: it halts","There is a function f that names the ranks as above, and with it a partial recursive g that compares the ranks of two tapes: it halts"),
]
def load(m): return open(D+m+'.lean').read()
def spans(t):
    """the comments of a Lean file, nested block comments and line comments; strings are skipped"""
    o=[];i=0
    while i<len(t):
        if t.startswith('/-',i):
            j=i;d=0
            while True:
                if t.startswith('/-',j): d+=1;j+=2
                elif t.startswith('-/',j):
                    d-=1;j+=2
                    if d==0: break
                else: j+=1
                assert j<=len(t),'comment not closed'
            o.append((i,j));i=j
        elif t.startswith('--',i):
            j=t.find('\n',i); j=len(t) if j<0 else j; o.append((i,j));i=j
        elif t[i]=='"':
            i+=1
            while t[i]!='"': i+=2 if t[i]=='\\' else 1
            i+=1
        else: i+=1
    return o
def code(t):
    r='';p=0
    for a,b in spans(t): r+=t[p:a]+'<c>';p=b
    return r+t[p:]
def changed():
    bad=[];out={}
    for m in dict.fromkeys(m for _,m,_,_ in F):
        t=load(m);sp=spans(t);pl=[]
        for s,k,a,b in F:
            if k!=m: continue
            n=t.count(a)
            if n!=1: bad.append((s,m,f'old text occurs {n} times',a));continue
            i=t.index(a);j=i+len(a)
            if not any(x<=i and j<=y for x,y in sp): bad.append((s,m,'not inside one comment',a))
            if t.count(b): bad.append((s,m,'new text is there already',b))
            if b.count('/-')!=a.count('/-') or b.count('-/')!=a.count('-/'): bad.append((s,m,'comment sign in the new text',b))
            pl.append((i,j,b))
        pl.sort()
        for p,q in zip(pl,pl[1:]):
            if p[1]>q[0]: bad.append(('',m,'two changes overlap',t[q[0]:q[1]]))
        u=t
        for i,j,b in reversed(pl): u=u[:i]+b+u[j:]
        if code(u)!=code(t): bad.append(('',m,'the code would change',''))
        out[m]=u
    g=subprocess.run(['git','-C',R,'status','--porcelain','--']+[D+m+'.lean' for m in out],capture_output=True,text=True).stdout
    for l in g.splitlines(): bad.append(('',l,'uncommitted changes in this file',''))
    return bad,out
if __name__=='__main__':
    c=sys.argv[1] if len(sys.argv)>1 else ''
    if c=='list':
        print('| From | File `RoadCrossRoot…` | Line | Old | New |\n|---|---|---|---|---|')
        for s,m,a,b in F:
            t=load(m);print(f"| {s} | `{m}` | {t[:t.index(a)].count(chr(10))+1} | {' '.join(a.split())} | {' '.join(b.split())} |")
    elif c=='applied':
        print('| From | File `RoadCrossRoot…` | Line | Old | New |\n|---|---|---|---|---|');ok=0
        for s,m,a,b in F:
            t=load(m);n=t.count(b);assert n>=1 and (a in b or a not in t),(m,b);i=t.index(b);assert any(x<=i and i+len(b)<=y for x,y in spans(t)),(m,b);ok+=1
            print(f"| {s} | `{m}` | {t[:i].count(chr(10))+1} | {' '.join(a.split())} | {' '.join(b.split())} |")
        print(ok,'of',len(F),'changes are in the modules',file=sys.stderr)
    elif c=='modules': print(' '.join('LogicUnity.CrossRepo.RoadCrossRoot'+m for m in dict.fromkeys(m for _,m,_,_ in F)))
    elif c in ('check','apply'):
        bad,out=changed()
        for x in bad: print('BAD',*x)
        print(len(F),'changes in',len(out),'modules,',len(bad),'objections')
        if c=='apply':
            if bad: sys.exit('nothing written')
            for m,u in out.items(): open(D+m+'.lean','w').write(u)
            print('written:',len(out),'files')
        sys.exit(1 if bad else 0)
    else: sys.exit(__doc__)
