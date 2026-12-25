f='RoadCrossRootNamesOrdE.lean'
t=open(f).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
r("""  have h : Computable fun q : SC × Option (ℕ × ℕ) => lm (dgN q.1) q.2 := by
    have a : Computable fun q : SC × Option (ℕ × ℕ) => (dgN q.1,q.2) := (dgN_computable.comp .fst).pair .snd
    exact lm_computable.comp a
  exact computable_foldr none h""","""  obtain ⟨L,cL,hL⟩ : ∃ L : Option (ℕ × ℕ) × Option (ℕ × ℕ) → Option (ℕ × ℕ), Computable L ∧ ∀ a b, L (a,b) = lm a b := ⟨_,lm_computable,fun _ _ => rfl⟩
  obtain ⟨G,cG,hG⟩ : ∃ G : SC → Option (ℕ × ℕ), Computable G ∧ ∀ c, G c = dgN c := ⟨_,dgN_computable,fun _ => rfl⟩
  have h : Computable fun q : SC × Option (ℕ × ℕ) => L (G q.1,q.2) := cL.comp ((cG.comp .fst).pair .snd)
  exact (computable_foldr none h).of_eq fun l => by unfold degN; simp only [hL,hG]""")
i=t.index("  · obtain ⟨a,U⟩ := a\n    cases a with"); j=t.index("  · obtain ⟨a,U⟩ := a\n    obtain ⟨b,W⟩ := v")
s=t[i:j].replace("obtain ⟨W,h,rfl⟩ := Option","obtain ⟨W,h2,q2⟩ := Option").replace("(show (if","(show (if").replace("rw [if_pos p] at h\n","rw [if_pos p] at h2\n").replace("Back.next5_iff.mp h\n","Back.next5_iff.mp h2\n").replace("        obtain ⟨x,b,n⟩","        subst q2\n        obtain ⟨x,b,n⟩").replace("rw [if_neg p] at h; cases h","rw [if_neg p] at h2; cases h2")
t=t[:i]+s+t[j:]
open(f,'w').write(t)
