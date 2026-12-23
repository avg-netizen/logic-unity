# step 2: the corrections of NOTE.md, points 1 to 10 and section C, and those in the STATE files
import re,datetime
N=open('lanes/main/agents-2026-12-23/roadmap-audit/NOTE.md').read()
def sec(a,b): return N.split(a)[1].split(b)[0]
def quotes(x): return ['\n'.join(l[2:] for l in m.strip().split('\n')) for m in re.findall(r'(?:^> .*\n?)+',x,re.M)]
s=open('ROADMAP.md').read()
def r(a,b,k=1):
    global s
    assert s.count(a)==k,(s.count(a),a[:90]); s=s.replace(a,b)
def cut(a,b,new):   # replace from a up to, not including, b
    global s
    assert s.count(a)==1,a[:90]
    i=s.index(a); j=s.index(b,i+1); s=s[:i]+new+s[j:]
now=datetime.datetime.now().strftime('%H:%M')
# 7 header
h=quotes(sec('### 7.','### 8.'))
cut('State brought up to A-R2422','Full arguments and the entry-by-entry',h[0].replace('14:08 CST',now+' CST').replace('are uncommitted and quoted as such','are uncommitted, not audited, and quoted as such')+'\n')
r('PROGRESS.md`](lanes/main/full-i1-2026-12-20/PROGRESS.md). Who','PROGRESS.md`](lanes/main/full-i1-2026-12-20/PROGRESS.md), and for CROSS-ROOT, stage 3 and Track A in [`lanes/main/cross-root/LOG.md`](lanes/main/cross-root/LOG.md). Who')
r('the standing user decisions listed under Pruned stand','the user\'s decisions (the section of 23 December, and those listed under Pruned) stand')
r(' Neither of us rebuilt the sources. Items marked **(user)** are recommendations waiting for a decision; the user\'s decisions are collected at the end.',' '+h[1].replace('`recheck/NOTE.md`','`lanes/main/agents-2026-12-23/recheck/NOTE.md`').replace('Rows were read against their theorems in audits 5 to 22.','Rows were read against their theorems in audits 5 to 22 (`lanes/main/agents-2026-12-23/audit-*`). The user\'s decisions are collected near the end, with what is still to be asked.'))
# C5 grades, components
r('· [conj] conjecture.','· [conj] conjecture · [computation] result of a program, not proved · [inbox] checked where it was made, not filed here · uncommitted: in the working tree only, not audited.\nComponents are those of `I1-PROGRAMME.md`, section 4. "Blocked" means: not to be given to Opus 5.6 agents (`lanes/main/BLOCKED-OPUS56.md`); it closes nothing.')
# C1 footnote
r('The theorem behind each entry of "Has", except stage 2a and the entries on RECOVER: `RoadCrossRootMainStage*`, table in `lanes/main/agents-2026-12-23/stages/NOTE.md`.','The theorem behind each entry of "Has" as of 23 December 12:15 CST, except stage 2a and the entries on RECOVER: `RoadCrossRootMainStage*`, table in `lanes/main/agents-2026-12-23/stages/NOTE.md`. Later entries name theirs.')
# C6, C7 stage 2b
r('(blocked on an open exact value, see MIXED-MINIMA); a weak-base strength result (FINITE PROOF, at its stopping point);','(waits for an open exact value, see MIXED-MINIMA); a weak-base strength result (FINITE PROOF, at its stopping point); strength bounds from both sides; an account of comparison under iteration;')
# 4 CLOSURE: taken out here, put back under "Parked, open"
i=s.index('### 1. CLOSURE'); j=s.index('### 2. RANK'); clo=s[i:j]; s=s[:i]+s[j:]
q=quotes(sec('### 4.','### 5.'))[0].replace('`ClosureEStraddle','`ClosureEStraddle').replace('partial by their own account.','partial by their own account, not audited.')
clo=clo.replace('### 1. CLOSURE','### CLOSURE')
a=clo.index('- **Next deliverable.**'); b=clo.index('- **Settles.**'); clo=clo[:a]+clo[b:]
clo=clo[:clo.index('- **Stop rule (user).**')]+q+'\n'
r('### 2. RANK','### 1. RANK'); r('### 3. WITNESSES','### 2. WITNESSES')
r('Claim in `_Inbox/gemini/logic-unity/claims/` before starting. Release the claim when you stop.','Claim in `_Inbox/gemini/logic-unity/claims/` before starting. Release the claim when you stop. Targets that are open and wait for a new idea are under "Parked, open".')
# 9 RANK
k=quotes(sec('### 9.','### 10.'))
r('(W) yes: test (b) negative, R < b₈.',k[0])
cut('(a′) An upper bound for R, or','\n- **Next deliverable.** An upper bound is where',k[1]+' No candidate and no invariant found; nothing in the two move laws uses row length.')
r('leaves `w(n) < R` to prove.','leaves `w(n) < R` to prove (that R is then additively principal is `available_principal`).')
cut('- **Held by** Dot: a uniform','- **Not wanted.** Further attained','')
# 3 WITNESSES
w=quotes(sec('### 3.','### 4.'))
r('on nonminimal inputs (A-R2391)',w[0])
cut('- **Open, universal over valid tapes.** (F)','- **Next deliverable.** (F)','- '+w[1].replace('A-R2440–2457 uncommitted;','A-R2440–2457 uncommitted, not audited;')+'\n')
r('a failure of (R) says a dominated old chart is indispensable.','the failure of (R) says that a dominated old chart can be indispensable.')
cut('- **(F), lane result 2026-12-21','\n## Queue','- '+w[2]+'\n')
# parked section with the two parked rows; 5 ONE MEASURE
L=s.split('\n')
def take(p):
    x=[l for l in L if l.startswith(p)]; assert len(x)==1; L.remove(x[0]); return x[0]
mm=take('| MIXED-MINIMA |'); fp=take('| FINITE PROOF |'); wb=take('| WILKEN-BRIDGE and')
f=quotes(sec('### 2. FINITE','### 3.'))[0]
f=f.replace('the user has not been asked)','the user has not been asked, see "Still to be asked")').replace('(`GeminiFiniteProofWired.wo_of_tree_wqo_uncond`; uncommitted; one lemma','(`GeminiFiniteProofWired.wo_of_tree_wqo_uncond`; uncommitted, statement and axioms read, not audited; one lemma')
c=re.sub(r'^\| | \|$','',fp).split(' | '); fp='| '+' | '.join([c[0],f]+c[2:])+' |'
mm=mm.replace('two incomparable minimal charts |','two incomparable minimal charts (unlabelled score, decision 3) |')
one=quotes(sec('### 5.','### 6.'))[0]
i=next(i for i,l in enumerate(L) if l.startswith('| RECOVER |')); L.insert(i+1,one)
i=L.index('## Later, each behind a gate')
L[i:i]=['## Parked, open','','Open questions with a written state. A new round needs a new idea; work that is under way is not stopped.','']+clo.strip().split('\n')+['','### Two rows from the queue','','| Name | Target | Needed by | Settled by |','|---|---|---|---|',mm,fp,'']
i=next(i for i,l in enumerate(L) if l.startswith('| TRACK A |')); L.insert(i+1,quotes(sec('### 6.','### 7.'))[0])
s='\n'.join(L)
# 5, 6, 10 Pruned
r('| a named consumer needs more |','| a named consumer needs more; for MEASURE and COITERATE this is ONE MEASURE |')
r('formalizing Carlson or Wilken without a consumer;','formalizing Carlson or Wilken without a consumer (WILKEN-BRIDGE: see Later);')
r('never; the finite minimal front replaces it, and named decks keep their own leastness theorem','never; '+quotes(sec('### 10.','## B.'))[0])
# C3 TRACK A
r('under total F the same laws are stated and proved for the four families (`RoadCrossRootMainTrack`: `Laws`, `Common`); one construction is not; `Same` waits for `Limit.Exact`, and patterns of resemblance for an action of words on them','`Limit.Exact` for the strong form `Same`; an action of words on patterns of resemblance. State: under total F the same laws are stated and proved for four families over ℕ (pins, table idempotents, ordered-list idempotents, critical names; `RoadCrossRootMainTrack`: `Laws`, `Common`). This is not the charter\'s list, which has patterns of resemblance and ptykes, and it is not one construction')
# C4 RECOVER
cut('The main thread\'s claim on the cross-rank half','**Open:** whether two movers','One later attempt was paused, nothing proved (`lanes/main/agents-2026-12-23/recover-pair/NOTE.md`). ')
# 1, 2: what waits for the user
r('then a new decision.\n','then a new decision.\n\n**Still to be asked:** FINITE PROOF was re-scoped on 22 December to a paper proof, graded [hand], in place of a formal one. Does that stand? A proposal for the rule on changing course also waits, in the next section.\n')
s=s.rstrip('\n')+'\n\n**Proposed on 23 December, waiting for the user:** '+quotes(sec('### 1.','### 2. FINITE'))[0]+'\n'
open('ROADMAP.md','w').write(s)
# STATE files
def st(p,reps):
    t=open(p).read()
    for a,b in reps:
        assert t.count(a)==1,a[:80]; t=t.replace(a,b)
    open(p,'w').write(t)
st('lanes/main/cross-root/STATE.md',[
 ('Bold that opens in one item may close in a later one.\n','Bold that opens in one item may close in a later one. Corrected after the move: the date of the state and the list of audits; the notes on "uninscribed steps" and "two cuts"; the bases of `CompositeInput`; the condition for an upper bound for R.\n'),
 ('- State 23 December 01:40 CST, all [Lean]','- State 23 December 14:00 CST (parts 1 to 4 were written at 01:40, part 5 at 06:15, with additions until 14:00), all [Lean]'),
 ('and in the two audits `claims-audit/`, `claims-audit-2/REPORT.md`','and in the audits (`claims-audit` to `claims-audit-4`, `audit-5` to `audit-18` except `audit-10`, in `lanes/main/agents-2026-12-23/`)'),
 ('names with comparison on the class `CompositeInput` at the epsilon base (A-R2419, 2420).','names with comparison on the class `CompositeInput`, at the epsilon base (A-R2419, 2420) and at every supported base (`BasesName`).'),
 ('an upper bound for R without a measure, or one with a notation','an upper bound for R without a measure or I3, or one with a notation'),
])
t=open('lanes/main/cross-root/STATE.md').read()
print([l for l in t.split('\n') if 'two cuts' in l or 'uninscribed steps of stage' in l])
