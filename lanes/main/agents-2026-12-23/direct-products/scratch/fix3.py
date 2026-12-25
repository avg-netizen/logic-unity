p='RoadCrossRootMainCoitDirRel.lean'
s=open(p).read()
s=s.replace("    rw [(q x).mp a2]\n","    exact congrArg (fun x : Iio c => (place x.1).toZFSet) ((q x).mp a2)\n")
s=s.replace("""    rwa [← show {s : Fin n → Iio c | {x | sn s x ∈ R} ∈ dfil hL H} = _ from Set.ext fun s => mem_dfil hL H (RL.sec hL h s)] at this""",
"""    have e : {s : Fin n → Iio c | {x | sn s x ∈ R} ∈ dfil hL H} = {s | zs c {x | sn s x ∈ R} ∈ V} := Set.ext fun s => mem_dfil hL H (RL.sec hL h s)
    rw [e]; exact this""")
s=s.replace("""      ext t
      conv_rhs => rw [← sn_init t]
      rw [mem_setOf_eq, mem_setOf_eq]
      sorry""","""      ext t
      have := sec (t ∘ Fin.castSucc) (t (Fin.last n))
      rw [sn_init] at this
      rw [mem_setOf_eq, mem_setOf_eq, this]""")
open(p,'w').write(s)
