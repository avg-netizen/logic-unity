"""Corrections of the seventh audit. Each old text occurs exactly once. `python3 fix7.py apply [labels]` edits; `python3 fix7.py list` prints the list for NOTE.md."""
import sys,fcntl,glob
R='/home/other/storage/projects/palace2/'; L=R+'projects/logic-unity/lanes/main/'; A=L+'agents-2026-12-23/'
def C(l): return glob.glob(R+'_Inbox/gemini/logic-unity/claims/*-claude-opus56-'+l+'.md')[0]
LOG=L+'cross-root/LOG.md'; G=L+'cross-root/README.md'
def N(l): return A+l+'/NOTE.md'
SZ,TH,WX,WY,PT,PC,PW=N('short-in-ordz'),N('tape-hardy'),N('wide-class'),N('wide-reader'),N('plain-terms'),N('plain-classes'),N('plain-written')
F=[
('W1',LOG,"The difference has no bound (`joint_gap`).","The difference has no bound: this follows from `eps_joint` and `class_ranks` (`joint_gap_both` in `audit-7/scratch/Gap7.lean` [Lean], not in the library). The statement of `joint_gap` does not say that the recursive class has a tape of the rank in question, and holds already at rank 1, where it has none."),
('W1',SZ,"- `joint_gap`: for every `n` there is a rank at which `OrdZ` has a stable tape at least `n` rows shorter than every tape of the recursive class.",
 "- `joint_gap`: for every `n` there is a rank at which `OrdZ` has a stable tape at least `n` rows shorter than every tape of the recursive class. The statement does not say that the recursive class has a tape of this rank, and without that it is empty: it holds\n  already at rank 1 (`gap_empty`). With such a tape it is `joint_gap_both`, from `eps_joint` and `class_ranks` (both in `../audit-7/scratch/Gap7.lean` [Lean], not in the library)."),
('W1',C('short-in-ordz'),"`OrdZ` has shorter tapes than the recursive class, by any number of rows.","`OrdZ` has shorter tapes than the recursive class, by any number of rows (for this use `eps_joint` with `class_ranks`; `joint_gap` alone does not say that the class has a tape of the rank)."),
('W1',G,"`UniqBack` (`eps_joint`, `joint_gap`): `OrdZ` has shorter tapes for every rank `ε_n`, `n ≥ 1`, and for `ε₀` (`seed_joint`), and the difference has no bound.","`UniqBack` (`eps_joint`): `OrdZ` has shorter tapes for every rank `ε_n`, `n ≥ 1`, and for `ε₀` (`seed_joint`); by `eps_joint` the difference has no bound (`joint_gap` does not say that the class has a tape of its rank)."),
('W2',N('name-parts'),"`ord_leadP`; 0 for 0.","`ord_headP`; 0 for 0."),
('W3',LOG,"If only rule 3 raises k, it ends exactly at the Hardy function of the rank (`run_hardy`; on the chain cones the `hardy` of the names, `run_name`);","For a tape in the cone of a `Root`, with the Hardy functions along the sequences of this cone: if only rule 3 raises k, the run ends exactly at the Hardy function of the rank (`run_hardy`; on the chain cones the `hardy` of the names, `run_name`; without a common cone the end does not depend on the rank alone, already at ω: `run_two_seqs` in `audit-7/scratch/Gap7.lean` [Lean], not in the library);"),
('W3',C('tape-hardy'),"the run of a tape ends exactly at the Hardy function if only rule 3 raises the counter,","the run of a tape in the cone of a `Root` ends exactly at the Hardy function of this cone if only rule 3 raises the counter,"),
('U1',LOG,"Runs increase strictly in the counter for every way of counting (`run_strict`), and in the first two ways a tape of larger rank runs longer from some counter on (`run_lt`).","Runs of a `Root` increase strictly in the counter for every way of counting (`run_strict`), and in the first two ways, of two tapes in one cone the one of larger rank runs longer from some counter on (`run_lt`)."),
('U2',LOG,"the tapes named there take 1, 2, 3, 6, 20, 135 steps from k = 0 (`steps_small`).","the tapes named there take 1, 2, 3, 6, 20, 135 steps from k = 0 if every step raises k (`steps_small`)."),
('U3',LOG,"Sums: `(u+v)[n] = u' + v[n]`, with","Sums, for a limit `v`: `(u+v)[n] = u' + v[n]`, with"),
('U4',LOG,"and they are the least set with 0, ω and the seed that is closed","and they are the least set with 0, ω and the seed C = `coreBound` that is closed"),
('U4',LOG,"infinite such `c` as points of steps with position and coefficient in the set, epsilon numbers from the seed on; and the first point of a step with printable position and coefficient.","infinite such `c` as points of steps with position and coefficient in the set, epsilon numbers from the seed on; and the first point of a step with position and coefficient printable at its stage (`Pri`). In both point steps the coefficient, and in the first also `c`, must be smaller than the point."),
('U5',LOG,"are written with it and proved equal to the old ones; `runW`","are written with it and proved equal to the old ones (for the decision: the leaf tests are equal, `leafWBF_eq`); `runW`"),
('U5',WY,"- `decWF`, `valWF`, `termWF`, `canonWF`, `cmpWF`, `addWF`, `timWF`, `powWF`, `readWF`: the programs of `wide-class` with `rdF`; each is proved equal to the old one (`…_eq`).","- `valWF`, `termWF`, `canonWF`, `cmpWF`, `addWF`, `timWF`, `powWF`, `readWF`: the programs of `wide-class` with `rdF`; each is proved equal to the old one (`…_eq`). `decWF`: the decision with the new leaf test, which equals the old one (`leafWBF_eq`)."),
('U6',LOG,"Search [computation; reduction by hand; many tapes stay undecided at the caps]:","Search [computation; reduction by hand; undecided at the caps: 8 of 112 tapes with 4 rows, 17 % with 5, 20 % with 6, 21 % with 7, 16 % of the list with 8]:"),
('U6',SZ,"For `ε₀` and `ε₁` all shorter tapes were listed, so 5 and 7 are least in `OrdZ` up to the capped tapes.","For `ε₀` and `ε₁` all shorter tapes were listed: no decided one is in `OrdZ` with this rank. This does not show that 5 and 7 are least, since 8 of the 112 tapes with 4 rows, 17 % with 5 rows and 20 % with 6 rows are undecided."),
('U6',SZ,"`near.cpp` lists valid tapes and follows deletion and M calls to a limit tape. Tapes over a cap are **undecided**.","`near.cpp` lists valid tapes and follows deletion and M calls to a limit tape. Tapes over a cap are **undecided**: 7 % of the tapes with 4 rows, 17 % with 5, 20 % with 6, 21 % with 7, 16 % of the list with 8.\nThe caps (rows, steps) are not the same in all lines of the table: 4 rows 60000, 100000; 5 rows 200, 5000; 6 and 7 rows 90, 400 (the default); 8 rows 60, 200."),
('U6',C('short-in-ordz'),"Search [computation]: nothing shorter than 5, 7, 9, 9, 11 rows found at ranks ε₀ to ε₄; rank ε_(ω^ω) with 8 rows (class 9).","Search [computation; reduction by hand; 7 to 21 % of the listed tapes undecided, and from 8 rows on only restricted lists]: nothing shorter than 5, 7, 9, 9, 11 rows found at ranks ε₀ to ε₄; rank ε_(ω^ω) with 8 rows (class 9)."),
('U7',LOG,"New: a tape of `OrdZ` of rank `ε_(ω^ω)` with 8 rows (class 9), where","New [computation, tape tool]: a tape of `OrdZ` of rank `ε_(ω^ω)` with 8 rows (class 9), where"),
('U8',LOG,"and with the assembled blocks these are all leaves (`leaves_iff`).","and with the assembled blocks whose rank is an epsilon number these are all leaves with a description (`leaves_iff`)."),
('U8',G,"`leaves_iff`: together with the assembled blocks these are all leaves;","`leaves_iff`: together with the assembled blocks whose rank is an epsilon number these are all leaves with a description;"),
('O1',LOG,"Not covered: a usable reader (the programs read wide blocks with `rdX`, a finite search that was not run), a class with both `OrdW` and `OrdC`, a program from","Not covered: a usable reader (the programs read wide blocks with `rdX`, a finite search that was not run) and a class with both `OrdW` and `OrdC` (both done later, 625f42d: `rdF`, `OrdA`), a program from"),
('O1',WX,"They prove decidability; they are not usable programs and were not run.**","They prove decidability; they are not usable programs and were not run.** (Since 625f42d there are equal programs that run, `../wide-reader/NOTE.md`.)"),
('O1',C('wide-class'),"No usable reader for wide blocks.","No usable reader for wide blocks (done later in wide-reader, 625f42d)."),
('O2',LOG,"except those read by `describe` and the `src` leaves, which the text does not define.","except those read by `describe` and the `src` leaves, which the text did not define then (it does since 5eaadc6, `leaves_iff`)."),
('O2',PT,"**Not covered.**\n","**Not covered.** (Since 5eaadc6 the two kinds of leaves and the classes `OrdP`, `OrdK`, `OrdC` are defined in the text and in Lean: `../plain-classes/NOTE.md`.)\n"),
('O2',C('plain-terms'),"`OrdK`, `OrdP`, `OrdC` not restated.","`OrdK`, `OrdP`, `OrdC` not restated (the last two points were done later in plain-classes, 5eaadc6)."),
('O3',LOG,"bounds for k, a rule in words for the rank of a block read by `describe`.","bounds for k, a rule in words for the rank of a block read by `describe` (done later, e5058ff: `written_rank`)."),
('O3',PC,"- The rank of a written block is not given by a rule in words, only that it is the value of the description from `describe`.","- The rank of a written block is not given by a rule in words, only that it is the value of the description from `describe`. (Done since: `../plain-written/NOTE.md`.)"),
('O4',PW,"the 17 others are older citations from other modules and were not checked again.","the 17 others are older citations from other modules and were not checked again (they were in `../exposition-review-2`: all exist and match the text)."),
('O4',PW,"- Lanes that were running (wide-reader, tape-hardy, census, short-in-ordz) are not in the text.","- Lanes that were running (wide-reader, tape-hardy, census, short-in-ordz) are not in the text. (The first two are since 8dd472a.)"),
('O5',G,"`Ops{Block,Class,Closed,Place,Tab,Facts,Cone,Unique,Names,Meet,New,Nam,Law,NamTape}`. This page","`Ops{Block,Class,Closed,Place,Tab,Facts,Cone,Unique,Names,Meet,New,Nam,Law,NamTape,Part,Nsum,Quot,PartTape}`, on sequences, Hardy functions and runs, `Ops{Fund,FundSum,Hardy,FundEx,Sys,Run,ConeRun,RunName}`, and on `OrdW` and `OrdA`, `WqoX{ar,cls,ops,least,low,fast,out}`, `WqoY{prog,wrd,cmp,blk,run,all}`. This page"),
('O5',G,"| What lies in `JointInput WideZ` but not in `OrdZ`? |","""| Additive parts, natural sum, left multiplication and division by ω and by n > 0, on canonical names and on tapes of `OrdK` | `OpsPart` (`parts_unique`, `lt_cnt`), `OpsNsum` (`ord_nsum`), `OpsQuot` (`divW_unique`, `divN_unique`), on tapes with a proof of `OrdK P`: `OpsPartTape` (`partsK_unique`, `nsumK_spec`) | |
| What are the fundamental sequences of names, and the Hardy and fast-growing functions along them? | `OpsFund` (`fs_strict`, `fs_lub`, `bachmann`; `fs_any`: every limit tape of the rank in a chain cone gives the same sequence, not every tape of `OrdK`: `two_seqs` in `OpsFundEx`), sums in `OpsFundSum` (`fs_add`, `fs_add_all`), `OpsHardy` (`hardy_strict`, `hardy_lt`, `hardy_add`, `fast_lt`) | |
| The same on tapes in the cone of any root, and how long does a tape run? | `OpsConeRun` (`cone_system`, `run_hardy`, `run_between`, `run_lt`), over the systems of sequences in `OpsSys`; `OpsRun` (`run_ends` for every ranked tape, `run_sum`, `steps_small`); for the chain cones and the BO root `OpsRunName` (`run_name`, `steps_name`, `full_not_rank`, `bo_runs`) | |
| Is there a class over the wider blocks, and one that also contains `OrdC`? | `OrdW` in `WqoXcls`; it contains `OrdP` (`ordP_ordW`). Its ranks: `WqoXops` (`ordW_ranks`), as a least set `WqoXleast` (`rankW_least`), all of them ranks of `OrdK`: `WqoXlow` (`rankW_ordK`, existence). Arithmetic without a condition, comparison, canonical tapes: `WqoXops`. Neither of `OrdW`, `OrdC` contains the other: `WqoXout` (`ordW_ordC`). Programs that run: `WqoYrun` (`runW_iff`). `OrdA` in `WqoYall` contains both (`ordA_ranks`, `newA_spec`) | |
| What lies in `JointInput WideZ` but not in `OrdZ`? |"""),
('O6',LOG,"Not covered: an upper bound for the number of all steps, programs for the bounds in the domination theorems.","Not covered: an upper bound for the number of all steps (since 9cf16e6 there is one, explicit in the chain cones), programs for the bounds in the domination theorems."),
('O6',TH,"- An upper bound for the number of all steps; `run_lt` for `t = 1`.","- An upper bound for the number of all steps (since 9cf16e6: `../slow-growing/NOTE.md`); `run_lt` for `t = 1`."),
]
def files():
    o={}
    for n,f,a,b in F:
        if len(sys.argv)<3 or n in sys.argv[2:]: o.setdefault(f,[]).append((a,b))
    return o
if sys.argv[1]=='list':
    for n,f,a,b in F: print(f"- **{n}** {f[len(R):].replace('projects/logic-unity/lanes/main/','')}\n  - old: {' '.join(a.split())}\n  - new: {' '.join(b.split())}")
else:
    with open('/home/other/.cache/logic-unity-commit.lock','w') as k:
        fcntl.flock(k,fcntl.LOCK_EX)
        T={}
        for f,l in files().items():
            s=open(f).read()
            for a,b in l: assert s.count(a)==1,(f,s.count(a),a)
            for a,b in l: s=s.replace(a,b)
            T[f]=s
        if sys.argv[1]=='apply':
            for f,s in T.items(): open(f,'w').write(s)
        print(sum(map(len,files().values())),'replacements in',len(T),'files',sys.argv[1])
