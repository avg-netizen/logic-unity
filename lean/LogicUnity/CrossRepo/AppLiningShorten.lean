import LogicUnity.CrossRepo.AppSourceSupply

/-! Compress a positive finite lining without changing either endpoint. -/
namespace LogicUnity.CrossRepo.AppLiningShorten

open LogicUnity.TrackA LaverFBridge AppSourceSupply

variable (E : EmbeddingAlgebra ℕ)

theorem shorten_one {c x y n : ℕ} (H : LinedC E c (n+2) x y) :
    LinedC E c (n+1) x y := by
  obtain ⟨z',⟨z,H,a,ac,az,azz⟩,b,bc,bz,bzy⟩ := H
  let t := E.app b a
  have tz' : E.crit t = z' := by dsimp [t]; rw [E.crit_app,ac,bz]
  have tz : E.act t z' = E.act b z := by
    rw [← bz]
    change E.act (E.app b a) (E.act b c) = E.act b z
    rw [E.act_app,az]
  have ty : E.act t (E.act b z) = y := by
    change E.act (E.app b a) (E.act b z) = y
    rw [E.act_app,azz,bzy]
  have cz : c < z := by simpa only [ac,az] using E.crit_lt a
  have zz' : z < z' := by rw [← az, ← azz]; exact E.act_strictMono a cz
  have tf : E.act t z = z := E.crit_fix t z (tz' ▸ zz')
  obtain ⟨w,hw⟩ := approximate_comp E t a z
  obtain ⟨q,hq⟩ := approximate_comp E t w z
  have qact : ∀ i ≤ z, E.act q i = E.act t (E.act t (E.act a i)) := by
    intro i hi
    rw [hq i hi, hw i hi]
  have qc : E.act q c = z := by rw [qact c cz.le,az,tf,tf]
  have qz : E.act q z = y := by rw [qact z le_rfl,azz,tz,ty]
  have qcrit : E.crit q = c := by
    apply le_antisymm
    · by_contra! lt
      have e := E.crit_fix q c lt
      omega
    · by_contra! lt
      have ih := qact (E.crit q) (lt.le.trans cz.le)
      have f : E.act t (E.crit q) = E.crit q :=
        E.crit_fix t _ (tz'.symm ▸ lt.trans (cz.trans zz'))
      simp only [E.crit_fix a _ (ac.symm ▸ lt), f] at ih
      have move := E.crit_lt q
      omega
  exact ⟨z,H,q,qcrit,qc,qz⟩

theorem shorten {c x y m B : ℕ} (hm : 0 < m) (hB : m ≤ B)
    (H : LinedC E c B x y) : LinedC E c m x y := by
  induction B with
  | zero => omega
  | succ B ih =>
    rcases eq_or_lt_of_le hB with rfl|lt
    · exact H
    · have mB : m ≤ B := by omega
      cases B with
      | zero => omega
      | succ B => exact ih mB (shorten_one E H)

end LogicUnity.CrossRepo.AppLiningShorten

#print axioms LogicUnity.CrossRepo.AppLiningShorten.shorten_one
#print axioms LogicUnity.CrossRepo.AppLiningShorten.shorten
