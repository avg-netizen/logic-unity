"""All comments in Lean modules that are to be changed, from audits 6 to 9, plain-classes and plain-written. Only comments, no code.
`python3 comments9.py list`: table with file, line, old and new text. `python3 comments9.py check`: each old text occurs once, inside a comment.
`python3 comments9.py apply`: makes the changes (NOT run by the ninth audit; needs a build of the changed modules and of what imports them)."""
import sys,re
D='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadCrossRoot'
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
]
def load(m): return open(D+m+'.lean').read()
def incom(t,i):
    return any(m.start()<=i<m.end() for m in re.finditer(r'/-.*?-/',t,flags=re.S))
bad=0
for s,m,a,b in F:
    t=load(m)
    if t.count(a)!=1 or not incom(t,t.index(a) if a in t else 0): bad+=1; print('NOT UNIQUE',m,t.count(a),a)
if sys.argv[1]=='check': print(len(F),'changes in',len({m for _,m,_,_ in F}),'modules,',bad,'bad')
if sys.argv[1]=='list':
    print('| From | File `RoadCrossRoot…` | Line | Old | New |\n|---|---|---|---|---|')
    for s,m,a,b in F:
        t=load(m); print(f"| {s} | `{m}` | {t[:t.index(a)].count(chr(10))+1} | {' '.join(a.split())} | {' '.join(b.split())} |")
if sys.argv[1]=='apply' and not bad:
    for s,m,a,b in F:
        t=load(m).replace(a,b); open(D+m+'.lean','w').write(t)
