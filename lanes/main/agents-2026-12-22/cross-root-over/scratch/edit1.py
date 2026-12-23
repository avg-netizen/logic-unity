import re
def load(f): return open(f).read()
def save(f,s): open(f,'w').write(s)
class E:
    def __init__(s,f): s.f=f; s.t=load(f)
    def rep(s,a,b,cnt=1):
        assert s.t.count(a)==cnt,(s.f,s.t.count(a),a[:120]); s.t=s.t.replace(a,b)
    def before(s,a,b): s.rep(a,b+a)
    def after(s,a,b): s.rep(a,a+b)
    def done(s): save(s.f,s.t)
# ---- Syn
e=E('TreeSyn.lean')
e.t=re.sub(r'^import TreeStep\s*$','import OverStep',e.t,count=1,flags=re.M)
print(re.findall(r'^import.*$',e.t,flags=re.M))
e.after("  | ptr (s : Sp) (a b : Wd)\n","  | ovr (s : Sp) (a : Wd) (X : Pat) (n : ℕ)\n")
e.after("  | .ptr _ a b => ptrStep a.den b.den\n","  | .ovr _ a X _ => Product.placed a.den X\n")
e.after("  | .ptr _ a b => a.has X || b.has X\n","  | .ovr _ a _ _ => a.has X\n")
e.after("  | .ptr _ _ _ => true\n","  | .ovr _ _ _ _ => true\n")
e.after("""      if (cnfAdd c d).isEmpty = true then none else absorbS D k k' (cnfMulPow (cnfAdd c d) omegaNote)
""","""  | .ovr s a X n, D, k => s.key.bind fun k' => (a.inc D k').bind fun c => (smallG n X).bind fun f =>
      if c.isEmpty = true ∨ f = 0 then none else absorbS D k k' (cnfMulPow c f)
""")
e.after("  | .ptr s _ _, k => (s.key.map (sameS k)).getD false\n","  | .ovr s _ _ _, k => (s.key.map (sameS k)).getD false\n")
e.after("""      (segment_ptr ma.seg mb.seg) (by rw [vv]; exact mul_pos ps (opow_pos _ omega0_pos))) x h
""","""  | .ovr s a X n, D, k, L, c, z, ok, g, jl, dz, ez, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨ne,f0⟩ := not_or.mp ne
    obtain ⟨g',j'⟩ := Sp.jumps s hk
    have gc := (Wd.spec a ok g' j' dz ez hc).good
    have vv := (cnfMulPow_spec gc.sorted f).2
    have ps := val_pos_ne ne
    rw [Wd.den,Wd.fin,key_fin hk]
    have x : ∀ r, z ≤ r → (ω:O)^r = r → Exact (fnS k') r (Product.placed a.den X) (cnfVal εF
        (cnfMulPow c' f)) := fun r zr er => by
      rw [vv]
      exact (Wd.spec a ok g' j' (dz.trans zr) er hc).pass.over j' er ps (smallG_block hf)
        (small_ne_one f0)
    have sg := (Wd.spec a ok g' j' dz ez hc).pass.seg.placed X
    exact absorbS_spec ok g g' jl j' dz ez (gc.mul _) (fun r zr er => (x r zr er).pass j' er sg
      (by rw [vv]; exact mul_pos ps (opow_pos _ omega0_pos))) x h
""")
mv="""  | .ovr s a X n, D, k, c, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves a hc
    exact ⟨_,by rw [Wd.den]; exact mf.over (smallG_block ht),fun X ρ hX hs r er =>
      (rf hX hs r er).trans ((powF_zero f r).symm.le.trans (powF_le mf.mono mf.le zero_le r))⟩
"""
e.before("/-- **A closed row acts the same over every base up to its largest part.** -/\n",mv)
sh="""  | .ovr s a X n, D, k, c, _, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨f,mf,rf⟩ := Wd.moves a hc
    refine ⟨_,by rw [Wd.den]; exact mf.over (smallG_block ht),fun X ρ hX hs r er l =>
      mf.pow_const (small_log (not_or.mp ne).2) l (rf hX hs r er)⟩
"""
i=e.t.rindex("end\n\nend LogicUnity"); e.t=e.t[:i]+sh+e.t[i:]
e.before("/-! ## Soundness -/\n","""theorem small_ne_one {f : NONote} (h : f ≠ 0) : (ω:O)^f.repr ≠ 1 := fun q => h (by
  have r : f.repr = 0 := by
    by_contra n
    exact absurd q (one_lt_opow.mpr ⟨one_lt_omega0,n⟩).ne'
  exact NONote.repr_inj.mp (r.trans NONote.repr_zero.symm))

theorem small_log {f : NONote} (h : f ≠ 0) : Ordinal.log ω ((ω:O)^f.repr) ≠ 0 := by
  rw [log_pow]
  exact fun r => h (NONote.repr_inj.mp (r.trans NONote.repr_zero.symm))

""")
e.done()
