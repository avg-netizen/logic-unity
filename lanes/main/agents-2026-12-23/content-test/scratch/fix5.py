p='MainBenchCttZero.lean'; s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r("""  exact InitialSeg.le_relEmbedding (β := L.Pt v) I ((OrderEmbedding.ofStrictMono d hd).ltEmbedding) i
""","""  have hd : StrictMono d := hd
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_contra k
    obtain ⟨j, e⟩ := I.mem_range_of_rel (not_le.mp k)
    have l : j < i := I.map_rel_iff.mp (by rw [e]; exact not_le.mp k)
    exact absurd (ih j l) (not_le.mpr (by change d j < I j; rw [e]; exact hd l))
""")
r("n.own ord_least⟩","n.own (@ord_least zero.{u} w ⟨w.B.wf⟩)⟩")
open(p,'w').write(s)
