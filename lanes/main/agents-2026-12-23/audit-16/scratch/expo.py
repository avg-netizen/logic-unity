# the edits of EXPOSITION.md for audit 16; each old text must occur once
import re
f='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/cross-root/EXPOSITION.md'
s=open(f).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:70]); s=s.replace(a,b)
def para(start,new):
    global s
    i=s.index(start); assert s.count(start)==1,start; j=s.index("\n\n",i); s=s[:i]+new+s[j:]
r("`RoadCrossRootMain` collects 85 main theorems; the guide","`RoadCrossRootMain` collects 85 main theorems, `RoadCrossRootMainOrder` 15 more; the guide")
# section 4
para("**Embeddings.** `OrdP` and `OrdW` each have","""**Embeddings.** For tapes of `OrdP` there is a decidable relation "P is covered by Q", in the manner of Kruskal's theorem [`covL`, `covL_joins`]. It implies that the rank of P is at most that of Q, and two tapes cover each other exactly if they have the same rank. In every infinite sequence of tapes of the class some tape is covered by a later one; but there are arbitrarily many tapes of which none is covered by another [`anti_tapesL`]. The relation is also defined on `OrdW`, with the same properties [`covL_rank`, `covL_wqo`, `covL_equiv`].""")
para("**Calls can leave a class.** The 8 rows of C","""**Calls and classes.** In each of the seven classes a call by rule 2, 3 or 5 leads from a tape of the class to a tape of the class. So a tape can be followed down to the first tape under rule 4 without leaving its class [`first_limit`].
Calls by rule 4 can leave it: this happens for all classes but `OrdK` and `OrdC`, where it is open [`class_closed5`]. For example, the 8 rows of C are in the recursive class, but from some number on their calls have ranks between ε_(ε₀) and C, and no tape of `OrdW` has such a rank [`seed_out`]. Appendix D has the table for other operations.""")
# section 5
r("and c(x,k) is at least k^(k/2604) for all large k [`growth_gap`]. So C is the turning point.","""and c(x,k) is at least k^(k/2604) for all large k [`growth_gap`].

**An order read from the rows.** For tapes reached from the chain there is also a decidable relation "P embeds in Q" that is defined by the rows alone: an increasing map of the rows of P to those of Q that respects their form and the rows they point to [`NestEmb`]. If P has a rank below C and embeds in Q, then its rank is at most that of Q [`nest_rank`].
For each x < C, in every infinite sequence of such tapes with ranks below x some tape embeds in a later one [`nest_wqo`]; for all ranks below C together this is false [`nest_antichain`]. So C is a turning point here too. A wider relation is a partial order on all names below C, and it holds only if the first name is at most the second [`liftC_ord`, `liftC_antisymm`]. Whether it has the property of sequences there is open (section 7).""")
r("- The condition is not necessary [`fit_not_tame`]. Appendix F has the tapes and a weaker condition.","""- The condition is not necessary [`fit_not_tame`]. In general the answers are right exactly if they are right between any two calls of each unstable tape under rule 4 that is reached [`fit_iff`]; no test for this is known. Another program is never wrong, at any root, but does not always answer [`ncmp_sound`]. Appendix F has more.""")
# section 7
i=s.index("- **One root.** For which roots"); j=s.index("\n",i)
s=s[:i]+"""- **One root.** Is there a test for the exact condition of section 5, or a comparison that is right and always answers, at every root? Without a hypothesis it is open whether the two tapes with five rows have a rank.
- **Calls by rule 4.** Do they lead from tapes of `OrdK` to tapes of `OrdK`, and the same for `OrdC`? For the other five classes the answer is no (section 4).
- **The order read from the rows.** Is the wider relation of section 5 a well-quasi-order on the names below C? This would follow from a statement on finite ordered trees with labelled edges [`lift_names`]. Statement: `GapLaw`, in `RoadCrossRootOpsLiftStat`."""+s[j:]
# appendix D
r("**Calls that leave a class.** The classes are closed when one goes from a call under rule 2, 3 or 5 back to the tape, but not from a tape to its calls. With N = 2^(n+1):","""**Under what the classes are closed** [`class_closed5`; `rec.` is the recursive class].

| operation | rec. | `OrdZ` | `OrdP` | `OrdW` | `OrdK` | `OrdC` | `OrdA` |
|---|---|---|---|---|---|---|---|
| call by rule 2 or 3 | (yes) | yes | yes | yes | yes | yes | yes |
| call by rule 5 | yes | yes | yes | yes | yes | yes | yes |
| every call by rule 4 | no | no | no | no | open | open | no |
| the first k rows, k ≥ 2 | no | no | no | no | no | no | no |
| completing all rows of odd length above 3 | yes | no | no | no | no | no | no |
| the sum of section 1 | no | yes | yes | yes | yes | yes | yes |
| from such a sum to its two parts | (yes) | yes | yes | yes | yes | yes | yes |

In brackets: there is no such tape in the class. In the last line the left part has more than two rows, and both parts are as in section 1, the right one not empty. A tape of `OrdW` with 12 rows has a call outside `OrdA` [`call_out`]. For one tape with 5 rows rule 5 stays in the class, while completing the tape itself leads out of `OrdA` [`comp_trans`].

**Ranks of the calls under rule 4.** With N = 2^(n+1):""")
# appendix F
r("**The sequences at epsilon numbers.** Let N = 2^(n+1), a number here.","""**The order read from the rows.** Between a row and the rows it points to there may be rows of a smaller form; the embeddings of section 5 also have a condition on these, as in the theorems on trees with gaps. Without it the ranks are not respected [`gap_needed`].

- The first relation holds in both directions only for equal names, below C [`nestC_antisymm`]. Neither of it and the relation `covL` of section 4 contains the other [`nest_covL`].
- That it fails below C as a whole has a simple reason: there are infinitely many names of which none has its rows, form by form, among those of another [`names_antichain`].
- In the wider relation a row may also go to one of larger form [`LiftEmb`]. For tapes in general one kind of row, `V`, must not occur in Q [`lift_rank`, `noV_needed`]; in the tapes with the least number of rows of ranks below C it does not occur [`least_noV`].

**The sequences at epsilon numbers.** Let N = 2^(n+1), a number here.""")
r("- For two addresses with a common beginning that leads to a stable tape the comparison is right at every root [`common_compare`].","""- For two addresses with a common beginning that leads to a stable tape the comparison is right at every root [`common_compare`]. This is behind the exact condition of section 5. The weaker condition above is not necessary either: with six rows there are tapes that violate it and give right answers, if they have a rank [`sound_not_needed`].
- *The other program* follows both addresses only through equal calls. Where they part at an unstable tape, it looks below one of the two calls for a tape that has the rank of the other call by a finite check, and goes on from there [`ncmp`]. It always answers for the root with six rows above [`limR_law`], and does not for the tape with five rows and c = 4, if this has a rank [`four_no_answer`]; for c = 3 this is not known.""")
r("**The two embeddings.** For P and Q in `OrdP`","**The covering, made from two.** The relation `covL` of section 4 comes from two smaller ones. For P and Q in `OrdP`")
open(f,'w').write(s)
