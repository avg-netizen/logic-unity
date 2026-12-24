import LogicUnity.CrossRepo.RoadWeakBaseSklWord
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Skl RCA0
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
-- the hypotheses of `sm_digs` hold for the sum with the terms (e, 1), (e, 0), both with the atom e, and the kids [e, e]
example (e : 𝔐.N) : sm (cons e (cons e 0)) (rd (leng (cons e (cons e 0))) (digs (leng (cons e (cons e 0))) 0 (tm (e + 1) (om 0 0 0) (tm (e + 1) 0 0)))) = tm (e + 1) (om 0 0 0) (tm (e + 1) 0 0) := by
  have g : Go (tm (e + 1) (om 0 0 0) (tm (e + 1) 0 (0 : 𝔐.N))) := by
    refine go_iff.mpr (.inr ⟨by simp, by simpa using nf_one, .inr ?_, by simpa using go_one nf_zero⟩)
    rw [tl_tm, ST_eq, xp_tm, xp_tm, ((cN_zero (om 0 0 0 : 𝔐.N)).resolve_left (fun h => om_ne _ _ _ h.2)).1]; simp [cA, cE_refl, one_ne]
  refine sm_digs g (by simp [tm]) fun k l => ?_
  have l : k < 1 + 1 := by simpa [tm] using l
  rcases ((lt_succ_le _ _).mp l).lt_or_eq with h | rfl
  · have : k = 0 := le_antisymm ((lt_succ_le _ _).mp (by simpa using h)) (by simp)
    subst this; simp [tm]
  · have : nth (cons e (cons e 0)) (0 + 1) = e := by rw [nth_succ, nth_zero]
    have h2 (a b : 𝔐.N) : nth (cons a (cons b 0)) 1 = b := by rw [← _root_.zero_add (1 : 𝔐.N), nth_succ, nth_zero]
    simp [tm, h2]
#print axioms sm_digs
#print axioms oc_rd_lt
#print axioms sk_rd
#print axioms cf_join
#print axioms raise_spec
#print axioms pwW_spec
#print axioms sk_sap
#print axioms sap_assoc
