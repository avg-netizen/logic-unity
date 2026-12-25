p='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/weak-base/EXPOSITION.md'
s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:80]); s=s.replace(a,b)
r("except the last row of the table below.)","except the last three rows of the table below.)")
r("- each finite set of names lies in a closed one, and an increasing tuple of names is closed if and only if it is a copy of a pattern [`hull`, `rep_names`];","- each finite set of names lies in a copy of a pattern [`hull`, `rep_names`];")
r("the first fact below says that the copies of the patterns are the closed sets.","by the representation theorem below, the copies of the patterns are the closed sets.")
r("if and only if it is a copy of a pattern (the representation theorem);","if and only if it is a copy of a pattern (the *representation theorem*, `rep_names`);")
r("It proves without KT(Σ) that they are linearly ordered (section 2).","It proves without KT(Σ) that they are linearly ordered. The same holds when the tapes are written over any other base (section 2; this last part has had no second reader).")
open(p,'w').write(s)
