f='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/cross-root/EXPOSITION.md'
s=open(f).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80]); s=s.replace(a,b)
def line(start,new):   # replace the line beginning with start (new=None: take it away); returns the old line
    global s
    assert s.count("\n"+start)==1,start
    i=s.index("\n"+start)+1; j=s.index("\n",i); old=s[i:j]
    s=s[:i]+new+s[j:] if new is not None else s[:i]+s[j+1:]
    return old
a=line("- For a limit u the name u[n] is the largest one below u",None)
b=line("- Let v be a limit, and let no part of u be smaller",None)
r("- Under the condition on parts in section 5, h_(u+v) is h_u after h_v","- If v is a limit and no part of u is smaller than the first part of v, then (u + v)[n] = u + v[n] [`fs_add`]. Under this condition on the parts h_(u+v) is h_u after h_v")
r("- For a limit u there are numbers z < m with N(u[n])",a+"\n- For a limit u there are numbers z < m with N(u[n])")
line("**Comparison with mathlib.** The names below",None)
r("\n\n\n**Tapes with one root.**","\n\n**Tapes with one root.**") if "\n\n\n**Tapes with one root.**" in s else None
c=line("- If every step raises it by 1, it ends at n plus the number of steps.","- If every step raises it by 1, it ends at n plus the number of steps. This is at least h_x(n) [`steps_name`], but it is not determined by the rank [`full_not_rank`].")
r("Appendix F has sharper bounds and runs of several tapes.","Appendix F has upper bounds, runs of several tapes, and a comparison with mathlib's notations below ε₀.")
# shorter wording
r("**An order read from the rows.** For tapes reached from the chain there is also a decidable relation \"P embeds in Q\" that is defined by the rows alone: an increasing map of the rows of P to those of Q that respects their form and the rows they point to [`NestEmb`]. If P has a rank below C and embeds in Q, then its rank is at most that of Q [`nest_rank`].",
  "**An order read from the rows.** For tapes reached from the chain there is a decidable relation \"P embeds in Q\" that speaks only of the rows: an increasing map of rows that respects their form and the rows they point to [`NestEmb`]. If it holds and P has a rank below C, then this rank is at most that of Q [`nest_rank`].")
r("For each x < C, in every infinite sequence of such tapes with ranks below x some tape embeds in a later one [`nest_wqo`]; for all ranks below C together this is false [`nest_antichain`]. So C is a turning point here too.","For each x < C, every infinite sequence of such tapes with ranks below x has a tape that embeds in a later one [`nest_wqo`]; for all ranks below C together this is false [`nest_antichain`].")
r("Is the wider relation of section 5 a well-quasi-order on the names below C? This would follow","Has the wider relation of section 5 the property of sequences for the names below C? This would follow")
r("**Embeddings.** For tapes of `OrdP` there is","**One covering.** For tapes of `OrdP` there is")
open(f,'w').write(s)
print(a);print(b);print(c)
