f='RoadCrossRootNamesOrdEJump.lean'
t=open(f).read()
i=t.index("  let p : ℕ → CutAddr → Option CutAddr := fun s i => (N (s"); j=t.index("  have facts : ∀ n, ∃ a, Block (A n)")
t=t[:i]+"""  obtain ⟨G,cG,hG⟩ : ∃ G : ℕ → Option CutAddr, Computable G ∧ ∀ s, G s = N (s.unpair.2,stem++A s.unpair.1) := by
    have t1 : Computable fun U : Pat => stem++U := by comp
    have s1 : Computable fun s : ℕ => s.unpair.1 := (Primrec.fst.comp Primrec.unpair).to_comp
    have s2 : Computable fun s : ℕ => s.unpair.2 := (Primrec.snd.comp Primrec.unpair).to_comp
    have h : Computable fun s : ℕ => (s.unpair.2,stem++A s.unpair.1) := s2.pair (t1.comp (c.comp s1))
    exact ⟨_,cN.comp h,fun _ => rfl⟩
  obtain ⟨G',cG',hG'⟩ : ∃ G : ℕ → Option CutAddr, Computable G ∧ ∀ s, G s = N (s.unpair.2,stem++Product.advance (A s.unpair.1)) := by
    have t1 : Computable fun U : Pat => stem++Product.advance U := by comp
    have s1 : Computable fun s : ℕ => s.unpair.1 := (Primrec.fst.comp Primrec.unpair).to_comp
    have s2 : Computable fun s : ℕ => s.unpair.2 := (Primrec.snd.comp Primrec.unpair).to_comp
    have h : Computable fun s : ℕ => (s.unpair.2,stem++Product.advance (A s.unpair.1)) := s2.pair (t1.comp (c.comp s1))
    exact ⟨_,cN.comp h,fun _ => rfl⟩
  let p : ℕ → CutAddr → Option CutAddr := fun s i => (G s).bind fun u => (G' s).bind fun v => cond (!(ord3 (i,u) == 0) && ord3 (i,v) == 0) (some v) none
  have cp : Computable₂ p := by
    have i1 : Computable fun q : ((ℕ × CutAddr) × CutAddr) × CutAddr => q.1.1.2 := Computable.snd.comp (Computable.fst.comp .fst)
    have i2 : Computable fun q : ((ℕ × CutAddr) × CutAddr) × CutAddr => q.1.2 := Computable.snd.comp .fst
    have g' : Computable fun q : (ℕ × CutAddr) × CutAddr => G' q.1.1 := cG'.comp (Computable.fst.comp .fst)
    have last : Computable fun q : ((ℕ × CutAddr) × CutAddr) × CutAddr => cond (!(ord3 (q.1.1.2,q.1.2) == 0) && ord3 (q.1.1.2,q.2) == 0) (some q.2) none :=
      Computable.cond (Primrec.and.to_comp.comp (Primrec.not.to_comp.comp (beq_comp (ord3_computable.comp (i1.pair i2)) 0))
        (beq_comp (ord3_computable.comp (i1.pair .snd)) 0)) (Computable.option_some.comp .snd) (Computable.const none)
    have mid : Computable fun q : (ℕ × CutAddr) × CutAddr => (G' q.1.1).bind fun v => cond (!(ord3 (q.1.2,q.2) == 0) && ord3 (q.1.2,v) == 0) (some v) none :=
      Computable.option_bind g' last.to₂
    exact Computable.option_bind (cG.comp .fst) mid.to₂
"""+t[j:]
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
r("    dsimp only at e\n    cases w : !","    rw [hG] at hu; rw [hG'] at hv\n    dsimp only at e\n    cases w : !")
r("""    dsimp only [p]
    rw [Nat.unpair_pair]
    dsimp only
    rw [hu""","""    dsimp only [p]
    rw [hG,hG',Nat.unpair_pair]
    dsimp only
    rw [hu""")
open(f,'w').write(t)
