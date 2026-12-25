p='RoadCrossRootMainCoitDirRel.lean'
s=open(p).read()
s=s.replace("rintro ⟨-, h3, -, h4⟩","rintro ⟨-, h3, _, h4⟩")
s=s.replace("obtain ⟨-, h3, Q, h4, h5⟩ := h2 b b1 b3","obtain ⟨_, h3, Q, h4, h5⟩ := h2 b b1 b3")
s=s.replace("obtain ⟨-, Q, h4, h5⟩ := h2 b b1 b3","obtain ⟨_, Q, h4, h5⟩ := h2 b b1 b3")
s=s.replace("Fin.snoc_castSucc]]","Fin.snoc_castSucc] ]").replace("Subsingleton.elim i 0]]","Subsingleton.elim i 0] ]")
s=s.replace("""    have := (rl_sect hL h).2
    convert this using 1
    ext s; exact mem_dfil hL H (RL.sec hL h s)""","""    have := (rl_sect hL h).2
    rwa [← show {s : Fin n → Iio c | {x | sn s x ∈ R} ∈ dfil hL H} = _ from Set.ext fun s => mem_dfil hL H (RL.sec hL h s)] at this""")
s=s.replace("""      convert this using 6 with t
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]
    have sec""","""      have e : (fun t : Fin (n+2) → Iio c => f (sn (fun i : Fin n => t i.castSucc.castSucc) (t (Fin.last _)))) =
          fun t => f (t ∘ (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last _) : Fin (n+1) → Fin (n+2))) := by
        funext t; refine congrArg f (funext fun i => ?_); refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]
      rw [e]; exact this
    have sec""")
s=s.replace("""        convert this using 6 with t
        funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]
""","""        have e : (fun t : Fin 1 → Iio c => f (sn s (t 0))) = fun t => f fun i => (sn (fun i (_ : Fin 1 → Iio c) => s i) (fun t : Fin 1 → Iio c => t 0) :
            Fin (n+1) → (Fin 1 → Iio c) → Iio c) i t := by
          funext t; refine congrArg f (funext fun i => ?_); refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]
        rw [e]; exact this
""")
s=s.replace("""      conv_rhs => rw [← sn_init t]
      rw [mem_setOf_eq, mem_setOf_eq, sec]""","""      conv_rhs => rw [← sn_init t]
      rw [mem_setOf_eq, mem_setOf_eq]
      sorry""")
s=s.replace("theorem sn_init {Ω","omit hL H in\ntheorem sn_init {Ω")
open(p,'w').write(s)
