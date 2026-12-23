f='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/cross-root/EXPOSITION.md'
s=open(f).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80]); s=s.replace(a,b)
def line(start,new):
    global s
    assert s.count("\n"+start)==1,start
    i=s.index("\n"+start)+1; j=s.index("\n",i); old=s[i:j]; s=s[:i]+new+s[j:]; return old
line("- **One root.**","- **One root.** Is there a test for the exact condition of section 5, or a comparison that is right and always answers, at every root? Have the two tapes with five rows a rank, without a hypothesis?")
line("- **Calls by rule 4.**","- **Calls by rule 4.** Do they lead out of `OrdK` or `OrdC`? For the other five classes the answer is yes (section 4).")
line("- **The order read from the rows.**","- **The order read from the rows.** Has the wider relation of section 5 the property of sequences for all names below C? A statement on finite trees with labelled edges implies it [`lift_names`]. Statement: `GapLaw`, in `RoadCrossRootOpsLiftStat`.")
line("- **Tapes outside the classes.**","- **Tapes outside the classes.** Has the tape with four rows in section 4 a rank, and which? Of the valid tapes with four rows, 4 are known to be outside `OrdA`, and for 14 no proof puts them inside [`fourExact_iff`]. Statements: `FourRanked`, `FourExact`, `SearchEnds`.")
line("- **The largest classes.**","- **The largest classes.** Does the comparison answer for all pairs of tapes of `OrdC` or `OrdA`, and is there a program that names all their tapes? Statements: `CompareC`, `CompareA`, `NamesC`, `NamesA`.")
old=line("- **Least length.**","- **Least length.** The least number of rows among *all* valid tapes of a given rank is not known, not even for ε₀; appendix B.8 has a lower bound for some ranks. Statements: `LeastAll`, `LeastJoint`, `LeastEps0`, `JointEps0`, and `ThirdAll`, `ThirdJoint` for the lower bound.")
line("- **Running time.**","- **Running time.** For the larger classes no bounds are known. Statements, on the depth of the search for `OrdZ`: `DepthByRows`, `DepthByTape`. If every valid tape has a rank, both have the answer yes, by a search and without a closed form [`depth_ranked`].")
# section 4
r(" In every infinite sequence of tapes of the class some tape is covered by a later one; but there are arbitrarily many tapes of which none is covered by another [`anti_tapesL`]. The relation is also defined on `OrdW`, with the same properties [`covL_rank`, `covL_wqo`, `covL_equiv`].",
  " In every infinite sequence of tapes of the class some tape is covered by a later one; but there are arbitrarily many tapes of which none is covered by another [`anti_tapesL`]. The same holds in `OrdW` [`covL_rank`, `covL_wqo`, `covL_equiv`].")
r("In each of the seven classes a call by rule 2, 3 or 5 leads from a tape of the class to a tape of the class. So a tape can be followed down to the first tape under rule 4 without leaving its class [`first_limit`].\nCalls by rule 4 can leave it: this happens for all classes but `OrdK` and `OrdC`, where it is open [`class_closed5`]. For example, the 8 rows",
  "Calls by the rules 2, 3 and 5 never lead out of one of the seven classes. So a tape can be followed down to the first tape under rule 4 without leaving its class [`first_limit`].\nCalls by rule 4 can lead out of every class but `OrdK` and `OrdC`, where this is open [`class_closed5`]. For example, the 8 rows")
# section 5
r("In general the answers are right exactly if they are right between any two calls of each unstable tape under rule 4 that is reached [`fit_iff`]; no test for this is known. Another program is never wrong, at any root, but does not always answer [`ncmp_sound`]. Appendix F has more.",
  "In general it is enough, and needed, that the answers are right between any two calls of each unstable tape under rule 4 that is reached [`fit_iff`]; no test for this is known. Another program is never wrong, but does not always answer [`ncmp_sound`]; see appendix F.")
old2=line("- Every tape of the same rank that is reached from the chain and falls under rule 4","- Every tape of the same rank that is reached from the chain and falls under rule 4 gives the same sequence [`fs_any`]; other tapes can give others [`two_seqs`].")
# section 3 and 2
r("It need not be the shortest one (appendix C).","")
r("**The functions.** For mathlib's g′_x","**The functions.** The functions g_x lie between two of mathlib's with near indices [`fast_between`]. For mathlib's g′_x") if '`fast_between`' not in s else None
open(f,'w').write(s); print(old); print(old2)
