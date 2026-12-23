python3 - <<'P'
s=open('FastProg.lean').read()
s=s.replace("  tk : ℕ\n","  tk : ℕ\n  nw : ℕ := 0\n  na : ℕ := 0\n  nt : ℕ := 0\n",1)
s=s.replace("(r.1,{r.2 with wd := s.wd, ra := s.ra, rt := s.rt})","(r.1,{r.2 with wd := s.wd, ra := s.ra, rt := s.rt, nw := r.2.nw+Tri.size r.2.wd, na := r.2.na+Tri.size r.2.ra, nt := r.2.nt+Tri.size r.2.rt})")
s=s.replace("structure Mem where","def Tri.size {β : Type} : Tri β → ℕ | .lf l => l.length | .nd a b => a.size+b.size\nstructure Mem where")
s=s.replace("⟨.nil,.nil,.nil,.nil,.nil,0⟩","⟨.nil,.nil,.nil,.nil,.nil,0,0,0,0⟩")
open('Probe.lean','w').write(s)
P
