s=open('MainCoitMnyMore.lean').read()
s=s.replace("""  constructor
  · intro h; ext x
    exact ⟨fun hx => (key x).mpr ((h ⟨x""","""  refine Iff.intro ?_ ?_
  · intro h; ext x
    exact ⟨fun hx => (key x).mpr ((h ⟨x""")
s=s.replace("using Ordinal.induction with","using WellFoundedLT.induction with").replace("    | h j ih =>","    | ind j ih =>").replace("push_neg; rfl","push Not; rfl")
open('MainCoitMnyMore.lean','w').write(s)
