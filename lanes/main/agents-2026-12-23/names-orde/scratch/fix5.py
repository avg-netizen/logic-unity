f='RoadCrossRootNamesOrdEJump.lean'
t=open(f).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
r(".of (Wide.BlkA.toX (Wide.BlkC.toA mU))",".of (.of (Wide.BlkC.toA mU))")
r("""  · rw [← Order.succ_eq_add_one] at *
    refine""","""  · refine""")
r("""        simp [isName_iff.mpr ⟨c,dj⟩,a,b]
""","""        have v : (isName j && (!(ord3 (i,E j) == 0) && ord3 (i,E (S (j,u))) == 0)) = true := by
          rw [isName_iff.mpr ⟨c,dj⟩,beq_eq_false_iff_ne.mpr a,beq_iff_eq.mpr b]; rfl
        rw [Encodable.encodek]
        change (cond (isName j && (!(ord3 (i,E j) == 0) && ord3 (i,E (S (j,u))) == 0)) (some (S (j,u))) none).isSome = true
        rw [v]; rfl
""")
r("""  let N : ℕ × Pat → Option CutAddr := fun q => nameCl tabS q.1 q.2
  have cN : Computable N := nameCl_computable
  have sN : ∀ m P x j, N (m,P) = some j → HasRankRaw P x → Nm j x := fun m P x j e r => by
    obtain ⟨_,y,s,d⟩ := nameCl_sound tabS_ok e
    exact hasRankRaw_unique s r ▸ d
""","""  obtain ⟨N,cN,sN,tN⟩ : ∃ N : ℕ × Pat → Option CutAddr, Computable N ∧ (∀ m P x j, N (m,P) = some j → HasRankRaw P x → Nm j x) ∧
      ∀ P, OrdK P → ∃ M, ∀ m, M ≤ m → ∃ j, N (m,P) = some j :=
    ⟨fun q => nameCl tabS q.1 q.2,nameCl_computable,fun m P x j e r => by
      obtain ⟨_,y,s,d⟩ := nameCl_sound tabS_ok e
      exact hasRankRaw_unique s r ▸ d,fun P k => (nameCl_halts tabS_ok k.named).imp fun M h m l => Option.isSome_iff_exists.mp (h m l)⟩
""")
r("nameCl_halts tabS_ok k1.named","tN _ k1"); r("nameCl_halts tabS_ok k2.named","tN _ k2")
r("Option.isSome_iff_exists.mp (h1 (max N1 N2) (le_max_left _ _))","h1 (max N1 N2) (le_max_left _ _)")
r("Option.isSome_iff_exists.mp (h2 (max N1 N2) (le_max_right _ _))","h2 (max N1 N2) (le_max_right _ _)")
r("rw [show N (max N1 N2,stem++A n) = some u from hu,Option.bind_some,show N (max N1 N2,stem++Product.advance (A n)) = some v from hv,Option.bind_some]","rw [hu,Option.bind_some,hv,Option.bind_some]")
open(f,'w').write(t)
