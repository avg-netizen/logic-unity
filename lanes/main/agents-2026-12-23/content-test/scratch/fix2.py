p='MainBenchCttTab.lean'; s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r("""  have := iso.monotone (fin_le (f := iso.symm ∘ d) (iso.symm.strictMono.comp hd) i.val i.2)
  simpa using this
""","""  have : iso i.val ≤ iso (iso.symm (d i)) := iso.monotone (fin_le (f := iso.symm ∘ d) (iso.symm.strictMono.comp hd) i.val i.2)
  exact this.trans_eq (iso.apply_symm_apply _)
""")
r("theorem fix_ge (h : ω ≤ α) {ρ","theorem fix_ge {ρ"); r("fix_ge h.le m E","fix_ge m E")
open(p,'w').write(s)
