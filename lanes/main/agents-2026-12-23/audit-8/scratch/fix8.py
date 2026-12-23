"""Corrections of the eighth audit. Each old text occurs exactly once. `python3 fix8.py apply [labels]` edits; `python3 fix8.py list` prints the list for NOTE.md."""
import sys,fcntl,glob
R='/home/other/storage/projects/palace2/'; L=R+'projects/logic-unity/lanes/main/'; A=L+'agents-2026-12-23/'
def C(l): return glob.glob(R+'_Inbox/gemini/logic-unity/claims/*-claude-opus56-'+l+'.md')[0]
LOG=L+'cross-root/LOG.md'; G=L+'cross-root/README.md'
def N(l): return A+l+'/NOTE.md'
SZ,SB,SL,A7=N('short-in-ordz'),N('shortest-beyond'),N('slow-growing'),N('audit-7'); X=L+'cross-root/EXPOSITION.md'
F=[
('C1',LOG,"(`joint_gap_both` in `audit-7/scratch/Gap7.lean` [Lean], not in the library)","(`joint_gap_both` in `RoadCrossRootUniqGap`)"),
('C1',LOG,"(`joint_gap_both`, `audit-7/scratch/Gap7.lean` [Lean], not in the library)","(`joint_gap_both`, now in `RoadCrossRootUniqGap`)"),
('C1',LOG,"(`run_two_seqs`, same file)","(`run_two_seqs`, now in `RoadCrossRootPlainWitRun`)"),
('C1',LOG,"`run_two_seqs` in `audit-7/scratch/Gap7.lean` [Lean], not in the library","`run_two_seqs` in `RoadCrossRootPlainWitRun`"),
('C1',SZ,"(both in `../audit-7/scratch/Gap7.lean` [Lean], not in the library)","(both in `RoadCrossRootUniqGap`)"),
('C1',C('short-in-ordz'),"(for this use `eps_joint` with `class_ranks`; `joint_gap` alone","(`joint_gap_both` in `RoadCrossRootUniqGap`; `joint_gap` alone"),
('C1',A7,"Both in `scratch/Gap7.lean`, three usual axioms, not in the library.","Both in `scratch/Gap7.lean`, three usual axioms; since audit-8 in the library, `RoadCrossRootUniqGap`."),
('C1',A7,"(**`run_two_seqs`** [Lean], `Gap7.lean`)","(**`run_two_seqs`** [Lean], `Gap7.lean`; since audit-8 `RoadCrossRootPlainWitRun`)"),
('C1',C('audit-7'),"in `audit-7/scratch/Gap7.lean` [Lean], not in the library","in `audit-7/scratch/Gap7.lean` [Lean], since audit-8 in `RoadCrossRootUniqGap`"),
('W1',LOG,"and the saving has no bound (`gap_unbounded`)","and the saving has no bound (`shorter_both` in `RoadCrossRootUniqGap`: the class has a tape of this rank with exactly `4m+6` rows; `gap_unbounded` and `shorter_outside` do not say that the class has a tape of the rank)"),
('W1',SB,"`gap_unbounded`: the saving has no bound.","`gap_unbounded`: against the length of `stem ++ tapeS (.low f)` the saving has no bound. That this tape is a shortest one of the class at its rank is `class_least` in `RoadCrossRootUniqGap`; both together: `shorter_both`."),
('W1',X,"for other ranks the difference has no bound [`shorter_outside`; appendix B.8]","for other ranks the difference has no bound [`shorter_both`; appendix B.8]"),
('W1',X,"while every tape of the class with this rank has at least 4m+6 [`half_nat`, `shorter_outside`].","while a shortest tape of the class with this rank has 4m+6 [`half_nat`, `shorter_both`]."),
('W1',G,"by `eps_joint` the difference has no bound (`joint_gap` does not say that the class has a tape of its rank).","`UniqGap`: with a tape of the class at the same rank, the difference has no bound (`shorter_both` for all valid tapes, `joint_gap_both` for `OrdZ`); `class_least`: the least number of rows in the class occurs."),
('W2',LOG,"with equality at rank ω; there is no equation:","with equality for the ω-pointer of one leaf (`rows_omega`), not for every tape of rank ω (`rows_omega_strict` in `RoadCrossRootPlainWitSlow`: `3·2^(n+1)+2` rows, value `4·2^(n+1)`); there is no equation:"),
('W2',SL,"- `rows_omega`: equality for all `n` at rank ω. `rows_square`: ω², `2·2^(n+1)+2` rows, value `(2^(n+1))²`. **`rows_ww`**: ω^ω, with","- `rows_omega`: equality for all `n` for one tape of rank ω, the ω-pointer of a leaf; not for every tape of rank ω (`rows_omega_strict`, eighth audit). `rows_square`: `tapW2` of rank ω², `2·2^(n+1)+2` rows, value `(2^(n+1))²`. **`rows_ww`**: `wwT` of rank ω^ω, with"),
('U1',SL,"the largest rows/L² was 0.34","the largest rows/L² was 0.33"),
('O1',X,"It is not determined by the rank [`full_not_rank`], and no upper bound is proved.","It is not determined by the rank [`full_not_rank`]. In the chain cones, for ranks from ω on, it is below a value of the fast-growing function of the same rank [`run_chain_name`]; for other roots only the existence of an upper bound is proved [`run_upper_ex`]."),
('O2',G,"not the tool, `UniqBack`, ","not the tool, `UniqBack`, `UniqGap`, "),
('O2',G,"Written,Classes,Answers}`, the modules","Written,Classes,Answers,Wit,WitRun,WitLimit,WitSlow}`, the modules"),
('O2',G,"`Ops{Fund,FundSum,Hardy,FundEx,Sys,Run,ConeRun,RunName}`, and","`Ops{Fund,FundSum,Hardy,FundEx,Sys,Run,ConeRun,RunName,Slow,SlowName,Upper,Stretch,ChainRun,SlowEx}`, and"),
('O2',G,"| Is there a class over the wider blocks, and one that also contains `OrdC`? |","""| Slow-growing functions, the rows of the calls, and an upper bound for a run in which every step counts | `OpsSlow` (`gO_lt`, `slowT_eq`, `rows_le_slow`, `rows_call`), on names `OpsSlowName` (`slow_add`, `slow_mulW`), examples `OpsSlowEx` (`rows_not_value`) and `PlainWitSlow`; for any root relative to a bound for stretches `OpsUpper` (`run_upper`), explicit in the chain cones `OpsStretch`, `OpsChainRun` (`stretch_chain`, `run_chain_name`) | |
| Can the hypotheses of these theorems hold, and are the witnesses more than trivial? | `PlainWit` (`above_seed`: attained ranks for `letter_new`, `large_power_ex`, `large_product_ex`), `PlainWitLimit` (targets in the classes of the limit programs), `PlainWitRun` (`run_two_seqs`); table in `lanes/main/agents-2026-12-23/audit-8/NOTE.md` | |
| Is there a class over the wider blocks, and one that also contains `OrdC`? |"""),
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
