s=open('JJump.lean').read()
i=s.index("theorem BZ.dl");j=s.index("theorem pow_fr")
b=s[i:j].replace("fun v => by rw [a","fun v => by beta_reduce; rw [a").replace("fun v => by rw [b","fun v => by beta_reduce; rw [b").replace("      rw [b]; exact ⟨fun h y","      beta_reduce; rw [b]; exact ⟨fun h y")
s=s[:i]+b+s[j:]
for n in ("truth_mem","truth_not","full_iff","goo_lz","mem_lz","gc_mem"): s=s.replace("MainCoitPart.Rel."+n,"MainCoitPart.Stg."+n)
s=s.replace("Name `x`","")
open('JJump.lean','w').write(s)
