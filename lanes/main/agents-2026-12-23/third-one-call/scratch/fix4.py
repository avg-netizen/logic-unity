s=open('ThirdCall.lean').read()
i=s.index("    have k := fun c : List ℕ => Grows.more"); j=s.index("theorem fold_grows")
s=s[:i]+"""    have key : ∀ (u z : ℕ) (c : List ℕ), u = s'.length+1 → 8 ≤ z → Grows (s'.length::a) (u::z::(c++lens R)) := by
      rintro _ z c rfl h; exact .more _ _ _ s5.1 h g
    change Grows _ (_::_::(_++(_::lens R)))
    rw [List.append_cons]
    exact key _ _ _ (by simp; omega) (by simp; omega)

"""+s[j:]
s=s.replace("      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> (cases hq; simp at l7)","      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> (cases hq; cases l7)")
s=s.replace("RawBLPWellFormed.Increasing","LogicUnity.CrossRepo.BLPWellFormed.Increasing")
open('ThirdCall.lean','w').write(s)
