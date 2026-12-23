p='MeasMemIter.lean'; s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
r("    rw [h1, h2, h3, h4]; exact hW\n","    exact (iff_of_eq (congr (congr (congr (congrArg W h1) h2) h3) h4)).mpr hW\n")
r("along every J (for any other measure) with an injective\nmap from I to J.","along every J with an injective map from I\nto J.")
open(p,'w').write(s)
