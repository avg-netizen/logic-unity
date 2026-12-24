# texts.py: old -> new for the four files; each old text must occur exactly once. Nothing is written into them.
import os
d=os.path.dirname(os.path.abspath(__file__)); R=os.path.join(d,'../../../../..')
P='lanes/main/track-a/EXPOSITION.md'
T=[
('1. Track A page, section 2: F(4)',P,
"F(0), …, F(3) are 0, 1, 2, 4 *(known)*, and F(4) ≥ 22 *(computed from the tables with up to 2²² elements: `lanes/main/agents-2026-12-23/audit-combined-2/scratch/laver2.c`; Dougherty's bound is far larger, F(4) > Ack(9, Ack(8, Ack(8, 254))) with the Ackermann function Ack, as quoted in the introduction of Qi's paper)*.",
"F(0), …, F(3) are 0, 1, 2, 4, and F(4) ≥ 256 [`kappa_root_0`, …, `kappa_root_3`, `kappa_root_4_ge_256`]; Dougherty's bound is far larger, F(4) > Ack(9, Ack(8, Ack(8, 254))) with the Ackermann function Ack *(known, as quoted in the introduction of Qi's paper)*."),
('2. Track A page, section 4: the open question',P,
"[`Limit.Exact`, `exact_iff`] We do not know, and this page says no more about it. The following are equivalent to the answer yes:",
"[`Limit.Exact`, `exact_iff`] We do not know. What is proved covers very little: the answer is yes for n ≤ 6 and n = 8 at every i, and for n = 7 at every i except 0 [`counterexample_lower_bound`]. If it is yes for n at every i, it is yes for every uⱼ(n) [`good_step`]; so only those n matter that are not uⱼ(m) for any j and any m < n [`exact_iff_primitive_care`]. From 4 up to κ₄, which is at least 256, these are all numbers except 4, 5, 6 and 8 [`band`\\*\\*]. For n ≥ 4 and i ≤ 2 both places are κ₄ or later, so no table with 2^κ₄ or fewer elements shows whether they are the same. The following are equivalent to the answer yes:"),
('3. Track A page, Appendix B: files and reader',P,
"Names with a star are in `Extra.lean` beside the first: the numbers in the examples, and three small theorems.",
"Names with a star are in `Extra.lean` beside the first: the numbers in the examples, and three small theorems. The name with two stars is in `Check.lean` in `lanes/main/agents-2026-12-23/check-limit-exact/scratch/`. The partial results on the open question in section 4 and the values of F are in `GeminiTrackALimitExact` and `GeminiTrackALimitExact2`, written by Gemini; second reader N:check-limit-exact."),
('4. ROADMAP-DETAILS, TRACK A, gate','ROADMAP-DETAILS.md',
"Whether the condition on R₁ is needed is open; it is not if `Limit.Exact` holds.",
"Whether the condition on R₁ is needed is open; it is not if `Limit.Exact` holds. Partial results on `Limit.Exact` under total F (Gemini, `GeminiTrackALimitExact`, `…2` [Lean], second reader N:check-limit-exact): it holds at every pair (i, n) with n ≤ 6 or n = 8, and at (i, 7) for i ≠ 0; it suffices to prove it for the n that are not uⱼ(m) with m < n. Below κ₄ ≥ 256 the pair (0, 7) and all pairs (i, n) with i ≤ 2 and n ≥ 9 are left, except those that the transfer lemmas may give; from κ₄ on, the n that the modules settle at every i are those that come from 0 and 3 by the maps uⱼ. Nothing in the stage table changes."),
('5. BLOCKED-OPUS56, row 20, last column','lanes/main/BLOCKED-OPUS56.md',
"`2026-12-23-1235-claude-opus56-exact` and the agent's report; the notice gave no category | open; nothing committed |",
"`2026-12-23-1235-claude-opus56-exact` and the agent's report; the notice gave no category | open. Gemini's two modules `GeminiTrackALimitExact`, `…2` hold (second reader N:check-limit-exact): settled for n ≤ 6, n = 8, and (i, 7) with i ≠ 0; what is left stands there, section 3 |"),
('6. BLOCKED-OPUS56, list of trials','lanes/main/BLOCKED-OPUS56.md',
"| Gemini's partial result on `Limit.Exact`, checked (`check-limit-exact`) | 20 | B | running since 13:54 |",
"| Gemini's partial result on `Limit.Exact`, checked (`check-limit-exact`) | 20 | B | no stop; both modules hold, the question stays open; '(0, 7)' is the first pair not settled, not the only one |"),
('7. PROVISIONAL-GEMINI, row 20','lanes/main/PROVISIONAL-GEMINI.md',
"| 20 | filed 23 December | partial: the smallest open pair is (0, 7) |",
"| 20 | `GeminiTrackALimitExact`, `…2` | partial, `Limit.Exact` stays open. **Checked 24 December, N:check-limit-exact: the Lean statements hold as stated, under total F (`Leveled`); the memos say more.** (0, 7) is the first pair that is not settled; from 9 on nearly every n is left too. The 'finite-table barrier' has content for n < 4 only. A third round (claim of 23 December, 20:03) gave no result |"),
]
out=[]
for t,f,o,n in T:
    c=open(os.path.join(R,f)).read().count(o); print(c,t); assert c==1
    out.append('**%s** (`%s`)\n\nOld: %s\n\nNew: %s'%(t,f,o,n))
open(os.path.join(d,'texts.md'),'w').write('\n\n'.join(out)+'\n')
