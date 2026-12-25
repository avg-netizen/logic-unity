p='MainBenchCttTrick.lean'; s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
i=s.index("theorem plc_succ (P"); j=s.index("theorem plc_lt (P")
t=s[i:j]; s=s[:i]+s[j:]
r("/-- The parity of the block. -/",t+"/-- The parity of the block. -/")
r("""    change (if _ then _ else _ : ℕ × ℕ).1 % 2 = 0 ↔ _
    split_ifs with h
    · exact ih.trans h
""","""    rw [plc_succ]
    by_cases h : (i, i) ∈ P.2 ↔ (i+1, i+1) ∈ P.2
    · rw [if_pos h]; exact ih.trans h
""")
r("""      · have b : (i+1, i+1) ∉ P.2 := fun b => h (iff_of_true a b)
""","""      · have b : (i+1, i+1) ∉ P.2 := fun b => h (iff_of_true a b)
        rw [if_neg h]
""")
r("""by by_contra b; exact h (iff_of_false a b)
""","""by by_contra b; exact h (iff_of_false a b)
        rw [if_neg h]
""")
r("""    · dsimp only
      by_cases a : (i, i) ∈ P.2
""","""    · by_cases a : (i, i) ∈ P.2
""")
r("""  Level.passes_of (fun w => computablePred_of ok_primrec.decide.to_comp fun _ => decide_eq_true_iff.trans ⟨fun h => ⟨_, plc_copy h w⟩, fun ⟨_, hc⟩ => copy_ok hc⟩) blk_uniform blk_recover""","""  have ⟨_, k⟩ := ok_primrec
  Level.passes_of (fun w => computablePred_of k.to_comp fun _ => decide_eq_true_iff.trans ⟨fun h => ⟨_, plc_copy h w⟩, fun ⟨_, hc⟩ => copy_ok hc⟩) blk_uniform blk_recover""")
r("dsimp only; have := Nat.mod_lt (ofLex p).1 two_pos; omega","dsimp only; have := Nat.mod_lt (ofLex p).1 two_pos; have h' : (ofLex p).2 < (ofLex q).2 := h'; exact (show (ofLex p).2 + (ofLex p).1 % 2 ≤ (ofLex q).2 by omega)")
open(p,'w').write(s)
