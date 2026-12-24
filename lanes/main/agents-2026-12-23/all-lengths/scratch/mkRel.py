from mk import *
s=rd('DirRel')
i=s.index("include hL\ntheorem rl_one"); j=s.index("end LogicUnity.CrossRepo.MainCoitPart",i)
m=s[i:j]
m=rep(m,'''  obtain ⟨⟨a, ha, h⟩, -⟩ := rl_sect hL h; exact lev_mono ha.le (h s)''','''  obtain ⟨⟨a, ha, h⟩, -⟩ := rl_sect hL h; exact lev_mono ha.le (h s)''')
a=m.index("theorem ZL.inter"); b=m.index("theorem ZL.tail")
m=m[:a]+'''theorem ZL.inter {X Y : Set (Iio c)} (h : ZL V X) (k : ZL V Y) : ZL V (X ∩ Y) := ZL.of_one hL (RL.inter hL (rl_one hL h) (rl_one hL k))
theorem ZL.compl {X : Set (Iio c)} (h : ZL V X) : ZL V Xᶜ := ZL.of_one hL (RL.compl hL (rl_one hL h))
'''+m[b:]
a=m.index("  obtain ⟨b, b1, b2, b3⟩ := hL _ (typein_lt_type _ c)\n  have h : RL V {s : Fin 2"); b=m.index("  have := h.sec hL fun _ => a")
m=m[:a]+"  have h : RL V {s : Fin 2 → Iio c | s 0 < s 1} := KF.lt hL (sfun_co hL 0 : KF V fun s => s 0) (sfun_co hL 1 : KF V fun s => s 1)\n  have := RL.sec hL h fun _ => a"+m[b+len("  have := h.sec hL fun _ => a"):]
a=m.index("omit hL\ninclude H\ntheorem NormalAt.not_both"); b=m.index("include hL\ntheorem NormalAt.up")
m=m[:a]+"include H\n"+m[b+len("include hL\n"):]
m=m.replace("(h2.compl hL)","(ZL.compl hL h2)").replace("h.compl hL","ZL.compl hL h").replace("h1.inter hL h1'","ZL.inter hL h1 h1'").replace("H.up hL h1 h h3 h2","NormalAt.up hL H h1 h h3 h2")
m=m.replace("hf.lt hL","KF.lt hL hf").replace("hf.eq hL","KF.eq hL hf").replace("RL.sec hL (n := 0) h Fin.elim0","RL.sec hL (n := 0) h Fin.elim0")
m=m.replace("no numbers, δ any limit of limit ordinals","δ is any limit ordinal").replace("omit hL H in\ntheorem sn_init","omit hL H in\ntheorem sn_init")
doc=open('AleRel.head').read()
open('AleRel.lean','w').write(doc+m+TAIL.lstrip('\n'))
