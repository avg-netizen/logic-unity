"""Corrections of the ninth audit. Each old text occurs exactly once. `python3 fix9.py apply [labels]` edits; `python3 fix9.py list` prints the list for NOTE.md."""
import sys,fcntl,glob
R='/home/other/storage/projects/palace2/'; L=R+'projects/logic-unity/lanes/main/'; A=L+'agents-2026-12-23/'
def C(l): return glob.glob(R+'_Inbox/gemini/logic-unity/claims/*-claude-opus56-'+l+'.md')[0]
LOG=L+'cross-root/LOG.md'; G=L+'cross-root/README.md'; X=L+'cross-root/EXPOSITION.md'
def N(l): return A+l+'/NOTE.md'
NS,FC=N('new-saving'),N('fast-compare')
g=open(G).read(); i=g.index("Its proofs only apply the theorems named in them. It imports"); j=g.index("This page says where the proofs are.",i); OLDG=g[i:j]
x=open(X).read()
def cut(a,b): i=x.index(a); return x[i:x.index(b,i)]
F=[
('W1',NS,"which begin every tape of the class.","which begin a shortest tape of the class at every attained `ε_f` (`tape_first`), but not every tape of the class: `S(0,1,2,3,4,5)/3(0,1,2,3,5,6)/3(3,5,6,7)(3,5,6,7,8)` of rank ε₀ is in the class [ninth audit, tape tool]. The theorem asks for them."),
('U1',NS,"- The savings do not add up in one tape. `rows_stay`","- At most one row is new, so the two kinds of row do not both occur in one tape that leads by unary calls to a tape of the class; whether one row can do both in several calls is open. `rows_stay`"),
('U1',LOG,"The two savings do not add up in one tape that leads by unary calls to a tape of the class: only its last row can be new (`rows_stay`; conclusion by hand).","A tape that leads by unary calls to a tape of the class has at most one new row, the last (`rows_stay`; conclusion by hand), so the two kinds of row do not both occur in it; whether one row can do both in several calls is open."),
('U2',LOG,"at a tower of `i+1` letters `ω` the class needs `i+9` rows and","at a tower of `i+1` letters `ω`, `i ≥ 2`, the class needs `i+9` rows and"),
('W2',FC,"`fast_log_le` (`F_(log u) ≤ H_u`)","`fast_log_le` (`F_(log u) ≤ H_u` for `u ≠ 0`; at 0 it fails)"),
('W3',FC,"(`tapeP_ok`)","(`tapeW_ok`)"),
('X0',X,"`RoadCrossRootMain` collects 52 main theorems;","`RoadCrossRootMain` collects 70 main theorems;"),
('X0',X,"Appendices A to E, for sections 1, 2, 3, 4 and 6, hold","Appendices A to F, for sections 1, 2, 3, 4, 6 and 5, hold"),
('X0',X," `tape.sh` does not ask about this class.",""),
('X5',X,cut("Merging the parts of two names in this order","\n\n**Fundamental sequences.**"),"For products and powers in general there is no program on names. Appendix F has more operations."),
('X5',X,cut("The fast-growing functions, too, increase"," Nothing is claimed about theories"),"The *fast-growing functions* g_x begin with g_0(n) = n+1; g_(x+1)(n) is the result of applying g_x to n, n+1 times in a row, and g_x(n) = g_(x[n])(n) for a limit x [`fast`]. They too increase and dominate each other in this way [`fast_strict`, `fast_lt`]."),
('X5',X,"\n## 6. Names at other bases",'''
**Comparison with mathlib.** The library mathlib has notations for the ordinals below ε₀, with fundamental sequences and fast-growing functions g′_x. The names below ε₀ are the same order as these notations [`noteIso`]. For a limit x < ε₀ the ordinal x[n] is member 2^(n+1) − 1 + s, counted from 0, of mathlib's sequence for x. Here s is 0 or 1, depends on x only, and is computed by a program [`fs_note`].
For ω ≤ x < ε₀ the functions have the same index: g′_x(n+1) ≤ g_x(n) + 1 and g_x(n) < g′_x(2^(n+1)) [`fast_between`]. Let a tape of rank ω^a, ω ≤ a < ε₀, be reached from the chain, and let every step raise the counter. Then the run ends between g_a(n) and g_a(2^(m²+3m+4)), with m the larger of n and the number of rows [`run_power`]. Appendix F has the details.

## 6. Names at other bases'''),
('X8',X,"The words \"of the class\" are needed. The following tapes are outside the class [`half_not_class`, `seed_not_class`], and nothing here says that they are the shortest of all.","The following tapes are outside the class [`half_not_class`, `seed_not_class`], and nothing here says that they are the shortest of all."),
('X8',X,cut("- For every m > 0 there is a valid stable tape of rank ε_(2m)","- There is a valid stable tape of rank ε₀ with 5 rows"),"- For every m > 0 there is a valid tape of rank ε_(2m) with 2m+7 rows, while the class has a tape of this rank with 4m+6 rows and none with fewer [`shorter_both`]. So the difference has no bound.\n"),
('X8',X,"(7,9,10)     (9 rows)   recursive class: no   rank: e_2\n```\n",'''(7,9,10)     (9 rows)   recursive class: no   rank: e_2
S (0,1,2,3,4,5)/3 (3,4,5,6)(0,1,2,5,6,7)/3 (3,4,7,8)(3,4,6,7,8,9)/3         (8 rows)   recursive class: no   rank: e_(w^w)
```

*In the joint class.* For every f < ω^ω except ω and ω² the joint class has a tape of rank ε_f with fewer rows than the shortest tapes of the recursive class with this rank [`low_save`]. In the tapes used for this the last row can be copied and stands for several rows. Two kinds of such rows are:

- *Repeating:* the tape without this row ends in equal groups of rows, and the row writes some of them once more. The tape of rank ε₂ above is of this kind [`eps_joint`, `digits_save`].
- *Moving:* the row (s,a,b,u,n+1,n+2)/3 after n rows writes the rows a, …, b−1 once more, and puts them over the row u instead of s, under conditions on these numbers and rows [`move_joint`]. At ε_(ω^ω) this gives 8 rows, where the recursive class needs 9 [`omega_joint`, `tape8_joint`]; this is the last tape above. Let f be the tower ω^(ω^(…)) of i+1 letters ω, with i = q+k and 2 ≤ k < q. Then the recursive class needs i+9 rows for ε_f, and the joint class has a tape with q+10 [`tower_joint`]. So this kind alone also gives differences without a bound [`tower_gap`].

For the joint class no least number of rows is proved.
'''),
('X6',X,"from no T_n of any supported base [`short_outside`].",'''from no T_n of any supported base [`short_outside`].

## F. To section 5: computing with names

**More operations.** Merging the parts of two names in non-increasing order gives the natural sum [`ord_nsum`]. From the left a name can be multiplied by ω and by a number n [`ord_wmul`, `ord_lmulN`] and divided by them, with remainder [`divW_unique`, `divN_unique`; n > 0]. Most of the operations on names also exist for tapes of `OrdK`; the results are the tapes of canonical names [`tapeC_canon`], not those of section 3.

**Names and notations.** In this part x is an ordinal below ε₀. mathlib writes these ordinals in Cantor normal form, as the type `NONote`. A program takes such a notation to the canonical name of the same ordinal [`ord_ofN`]. This is an isomorphism of orders [`noteIso`]; for the way back no program is given.

**The sequences.** Let x⟨i⟩ be member i of mathlib's sequence for the limit x, counted from 0. In mathlib ω^(b+1)⟨i⟩ = ω^b·(i+1), ω^b⟨i⟩ = ω^(b⟨i⟩) for a limit b, and in a sum only the last term changes. Then x[n] = x⟨2^(n+1) − 1 + s⟩ [`fs_note`].
The number s is found as follows [`shift`, `lateN`]. Let ω^a be the last term of x. Go from a to the exponent of its last term, from there again to the exponent of the last term, and so on. If one of the ordinals after a is T·ω with T one of 1, ω, ω^ω, …, then s = 1, otherwise s = 0. Some values, for the tapes reached from the chain:

| x | ω | ω^ω | ω^(ω^ω) | ω^(ω^ω + ω) | ω^(ω^(ω²)) | ω^(ω^(ω³)) |
|---|---|---|---|---|---|---|
| s | 0 | 0 | 1 | 0 | 1 | 0 |
| x[0] | 2 | ω² | ω^(ω³) | ω^(ω^ω + 2) | ω^(ω^(ω·3)) | ω^(ω^(ω²·2)) |

So (ω^a)[n] is not always ω^(a[n]) [`fs_www`]. The restriction to the chain matters: `S (0,1,2,3,4,5)/3 (0,1,2,4,5,6)/3 (0,1,2,5,6,7)/3` also has rank ω^(ω^ω), is not reached from the chain, and its call 0 has rank ω^(ω²). mathlib's sequences, too, have Bachmann's property [`mf_bach`].

**The functions.** For mathlib's g′_x the start is g′_0(n) = n+1; g′_(x+1)(n) is the result of applying g′_x to n, n times in a row, and g′_x(n) = g′_(x⟨n⟩)(n) for a limit x. For all n:

- g′_x(n+1) ≤ g_x(n) + 1 [`mathlib_le_fast`], with equality if x is finite [`fast_finite`];
- 2^(g_x(n)+1) ≤ g′_(1+x)(2^(n+1)) [`fast_le_mathlib`]; for x ≥ ω the index 1+x is x;
- g′_ω(2^(n+1) − 2) ≤ g_ω(n) for n ≥ 1 [`fast_omega_ge`]. So at ω an exponential change of the argument is needed in the second line.

**Runs.** Let a tape of rank x be reached from the chain, and let r be the end of the counter that starts at k and is raised by every step. Let m be the larger of k and the number of rows, and e the leading exponent of x.

| Rank | r is not small | r is not large | |
|---|---|---|---|
| x ≥ ω | h_x(k) ≤ r | r + 4 ≤ g_x(m²+3m+4) | [`run_chain_name`] |
| ω ≤ x < ε₀ | g′_e(k+1) ≤ r + 1 | r + 4 < g′_x(2^(m²+3m+5)) | [`run_mathlib`] |
| x = ω^a, ω ≤ a < ε₀ | g_a(k) ≤ r | 2^(r+4) ≤ g_a(2^(m²+3m+4)) | [`run_power`] |
| x < ε₀, e ≥ ω | g_e(k) ≤ r | 2^(r+4) ≤ g_(e+1)(2^(m²+3m+4)) if m ≥ K | [`run_log`] |

In the last line K depends on x only; that there is one is proved, but none is computed.'''),
('G',G,"52 main theorems, each","70 main theorems, each"),
('G',G,"in three files: `RoadCrossRootMainClass`, `RoadCrossRootMainJoint`, `RoadCrossRootMainNames`.","in four files: `RoadCrossRootMainClass`, `RoadCrossRootMainJoint`, `RoadCrossRootMainNames`, `RoadCrossRootMainMore`."),
('G',G,"appendices A to E","appendices A to F"),
('G',G,OLDG,"Its proofs only apply the theorems named in them. It imports the modules behind these theorems; not the tool, `Uniq{Move,Tall,Range}`, `FastWalk`, `Ops{SlowEx,Tab,Names,Meet,New}` and `OpsCount*`, `Plain{Ops,Names,Levels,Blocks,Trees,Leaves,Read,Written,Classes,Answers,Wit,WitRun,WitLimit,WitSlow}`, the examples `WqoWex`, the further modules on `OrdW` and `OrdA`, `WqoX{low,fast,out}`, `WqoY{prog,wrd,cmp,blk,run,all}`, and some modules of examples and earlier programs. "),
('G',G,"`class_least`: the least number of rows in the class occurs. | `shorter_outside` |","`class_least`: the least number of rows in the class occurs. Rows that move a segment, and more ranks: `UniqMove` (`move_joint`), `UniqTall` (`Saves`, `digits_save`, `terms_save`, `tower_joint`), `UniqRange` (`low_save`: every `ε_f`, `f < ω^ω`, except `f = ω, ω^2`; `tower_gap`). No lower bound for `OrdZ`. | `shorter_outside`, `shorter_both` |"),
('G',G,"| Can the hypotheses of these theorems hold,","| How do names, sequences and fast-growing functions below ε₀ compare with mathlib's `ONote`? | `OpsNoteLaw` (`noteIso`, `fs_note`, `fs_www`), `OpsNoteFast` (`fast_between`, `fast_finite`), runs in `OpsNoteRun` (`run_mathlib`, `run_power`, `run_log`); mathlib's sequences as a system in `OpsNote` (`mf_bach`); the shift in `OpsLate`; the calls of literal blocks in `OpsCall`, `OpsBlockCall` | `sequence_mathlib`, `fast_mathlib` |\n| Can the hypotheses of these theorems hold,"),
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
