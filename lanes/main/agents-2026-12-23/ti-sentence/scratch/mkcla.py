s=open('RoadWeakBaseRamCla.lean').read()
F="""two:01 irr:0 tr:012 lin:01 fl:01 fr:01 pa:0123 pb:0123 pc:0123 pr:0123 dec:0124567 add:0124567 nz:0 nb1:04567 nb2:0456 nb3:0456 nc1:014567 nc2:01456 nc3:0156 nc4:01456 nc5:01456 nc6:0156
l1:012456 l2:01256 l3:0126 t1:01234567 t2:01237 j1:01 j2:0 j3:012 j4:01 j5:0123""".split()
V="xyzwabcr"
fw=[];bw=[]
for f in F:
    n,ix=f.split(':')
    vs=["u%s"%i for i in ix]
    a=" ".join("u%d"%i if str(i) in ix else "0" for i in range(8))
    fw.append(f"      {n} {' '.join(vs)} := by have := h_{n} (f8 {a}); simp only [f8] at this; tauto\n")
    bw.append(f"fun σ => by have := h.{n} {' '.join('(σ %s)'%i for i in ix)}; tauto")
i=s.index("  constructor\n  · intro H\n"); j=s.index("end LogicUnity.CrossRepo",i)
s=s[:i]+"  constructor\n  · rintro ⟨-, "+", ".join("h_"+f.split(':')[0] for f in F)+"⟩\n    exact {\n"+"".join(fw)+"    }\n  · intro h\n    refine ⟨fun σ => ?_, "+",\n      ".join(bw)+"⟩\n    by_cases a : σ 0 = σ 1\n    · by_cases b : σ 2 = σ 3; exacts [.inr (.inr (by rw [a, b])), .inr (.inl b)]\n    · exact .inl a\n"+s[j:]
open('RoadWeakBaseRamCla.lean','w').write(s)
