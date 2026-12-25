f='RoadCrossRootNamesOrdE.lean'
t=open(f).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
r("∃ T F m k v, Law T F m k","∃ T F m k v, OutsideFour.Law T F m k")
r("(h : Law T F m k')","(h : OutsideFour.Law T F m k')")
r("(Obj In Law BlkE","(Obj In BlkE")
r("""theorem degN_computable : Computable degN :=
  computable_foldr (h:=fun q => lm (dgN q.1) q.2) _ (lm_computable.comp ((Computable.cond (beq_comp (Computable.fst.comp .fst) 4)
    (Computable.option_some.comp (Computable.snd.comp (Computable.snd.comp .fst))) (Computable.const none)).pair .snd))""",
"""theorem dgN_computable : Computable dgN := Computable.cond (beq_comp .fst 4) (Computable.option_some.comp (Computable.snd.comp .snd)) (Computable.const none)
omit T in
theorem degN_computable : Computable degN := by
  have h : Computable fun q : SC × Option (ℕ × ℕ) => lm (dgN q.1) q.2 := by
    have a : Computable fun q : SC × Option (ℕ × ℕ) => (dgN q.1,q.2) := (dgN_computable.comp .fst).pair .snd
    exact lm_computable.comp a
  exact computable_foldr none h""")
r("""      split at h
      next p =>
        have p := Back.preB_iff.mp p
        have s := Back.next5_iff.mp h
        obtain""","""      by_cases p : Back.preB U = true
      · rw [if_pos p] at h
        have p := Back.preB_iff.mp p
        have s := Back.next5_iff.mp h
        obtain""")
r("      next => cases h\n  · obtain ⟨a,U⟩ := a\n    obtain ⟨b,W⟩ := v","      · rw [if_neg p] at h; cases h\n  · obtain ⟨a,U⟩ := a\n    obtain ⟨b,W⟩ := v")
open(f,'w').write(t)
