f='RoadCrossRootNamesOrdEJump.lean'
t=open(f).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
r("open OutsideFour (lim sp lim_self)\n","open OutsideFour (lim sp lim_self)\nopen BOGainMultiplication (stub)\n")
r("⟨run p,run_partrec cp","⟨Open.run p,run_partrec cp")
r("""  exact t i x n a d b l r
end Log""","""  exact t i x n a d b l r

/-- **One table is enough for all three**: a computable table for the epsilon numbers in [φ(ω,0), C) would give `NextP`, and with it `NamesC` and names for `OrdJ`. This is a hypothesis; no such table is known here. -/
theorem next_of_table (h : ∃ B : ℕ → Pat, Computable B ∧ AtomsOk epsStep B ∧ ∀ a, Vph ≤ ε_ a → ε_ a < coreBound → ∃ k, Block (B k) (ε_ a)) : NextP := by
  obtain ⟨B,cB,okB,allB⟩ := h
  obtain ⟨cT,okT,allT⟩ := GeminiCrossRootEpsLevel.tabPhiOm_spec
  obtain ⟨g1,c1,s1,t1⟩ := next_table (zipTab_comp cT cB) (zipTab_ok okT okB)
  obtain ⟨z,hz⟩ := ex_name (Wide.height_index (omega0_pos.trans om_low))
  have ci : Computable fun i : CutAddr => isName i := by comp
  have ce : Computable fun i : CutAddr => ord3 (i,z) == 0 := beq_comp (ord3_computable.comp (Computable.id.pair (Computable.const z))) 0
  obtain ⟨g,cg,hg⟩ := total_of_partial (t:=fun i => isName i && !(ord3 (i,z) == 0)) c1 (Primrec.and.to_comp.comp ci (Primrec.not.to_comp.comp ce)) z fun i e => by
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at e
    obtain ⟨x,d⟩ := isName_iff.mp e.1
    rcases ix_cases x with h|⟨c,h,l⟩
    · exact absurd (ord_lt (lt_iff.mpr h.le) d hz) e.2
    · have all : ∃ n, Block (zipTab GeminiCrossRootEpsLevel.tabPhiOm B n) (ε_ c) := by
        by_cases q : ε_ c < Vph ∨ coreBound ≤ ε_ c
        · obtain ⟨n,b⟩ := allT c (l.trans_lt (low d)) q
          exact ⟨2*n,by rw [zipTab_left]; exact b⟩
        · rw [not_or,not_lt,not_le] at q
          obtain ⟨n,b⟩ := allB c q.1 q.2
          exact ⟨2*n+1,by rw [zipTab_right]; exact b⟩
      obtain ⟨n,b⟩ := all
      exact t1 i x n c d b l (h ▸ ix_lt x)
  refine ⟨fun i => cond (ord3 (i,z) == 0) z (g i),Computable.cond ce (Computable.const z) cg,fun i x _ d => ?_⟩
  dsimp only
  cases q : ord3 (i,z) == 0 with
  | true =>
    have := lt_iff.mp (lt_of (beq_iff_eq.mp q) d hz)
    rw [nonpos_iff_eq_zero.mp this]; exact hz
  | false => exact s1 i x _ d (hg i (by simp [isName_iff.mpr ⟨x,d⟩,q]))
theorem ordJ_of_table (h : ∃ B : ℕ → Pat, Computable B ∧ AtomsOk epsStep B ∧ ∀ a, Vph ≤ ε_ a → ε_ a < coreBound → ∃ k, Block (B k) (ε_ a)) : Names Entry.OrdJ :=
  ordJ_iff.mpr ⟨GeminiCrossRootEpsLevel.namesC_of_phiOm_gap h,next_of_table h⟩
end Log""")
r("Nothing is said about blocks","* `next_of_table`, `ordJ_of_table`: with a table for the rest, which is a hypothesis, `NextP` and names for `OrdJ` follow.\n\nNothing is said about blocks")
open(f,'w').write(t+"#print axioms LogicUnity.CrossRepo.RoadCrossRoot.NOrdE.ordJ_of_table\n")
