import LogicUnity.CrossRepo.RealizeRestrictionVisible

/-!
# Two distinct pure actions which agree on the entire original orbit

The third map R creates a point δ in a gap. A and B differ there.
Both act as the same elementary insertion on the original orbit.
-/

namespace LogicUnity.CrossRepo.RealizeFresh

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    (C : ComposeLaws E) (j : E.A) {a b : Code} {i k n m p : ℕ}

local notation "κ" => kappa E j

def K := E.app j j
def R := E.app (K j) j
def gapPoint := E.act (R j) (κ 1)
def A := E.app (R j) (K j)
def B := uWord E j 3

theorem k_old (i : ℕ) : E.act (K j) (κ i) = κ (if i < 1 then i else i+1) := orbit_shift j 1 i

theorem k_zero : E.act (K j) (κ 0) = κ 0 := by rw [k_old];rfl

theorem k_next (i : ℕ) : E.act (K j) (κ (i+1)) = κ (i+2) := by
  rw [k_old,if_neg (by omega : ¬i+1 < 1)]

theorem r_zero : E.act (R j) (κ 0) = κ 2 := by
  have h := E.act_app (K j) j (κ 0)
  rw [k_zero] at h
  exact h.trans (k_next j 0)

theorem r_late (i : ℕ) : E.act (R j) (κ (i+2)) = κ (i+3) := by
  rw [R,←k_next j i,E.act_app]
  exact k_next j (i+1)

theorem gap : κ 2 < gapPoint j ∧ gapPoint j < κ 3 :=
  ⟨(r_zero j).symm.trans_lt (E.act_strictMono _ (kappa_strictMono E j (by decide : 0 < 1))),
    (E.act_strictMono _ (kappa_strictMono E j (by decide : 1 < 2))).trans_eq (r_late j 0)⟩

theorem new_point : gapPoint j ∉ Set.range κ := off (gap j).1 (gap j).2

theorem cut_a : E.crit (A j) = gapPoint j := by
  rw [A,E.crit_app,K,E.crit_app];rfl

theorem cut_b : E.crit (B j) = κ 3 := crit_uWord E j 3

theorem a_new : E.act (A j) (gapPoint j) = κ 3 := by
  rw [A,gapPoint,E.act_app,k_next]
  exact r_late j 0

theorem b_new : E.act (B j) (gapPoint j) = gapPoint j :=
  E.crit_fix _ _ ((gap j).2.trans_eq (cut_b j).symm)

theorem different : E.act (A j) ≠ E.act (B j) := by
  intro h
  have b := a_new j
  rw [h,b_new] at b
  exact (gap j).2.ne b

theorem a_late (i : ℕ) : E.act (A j) (κ (i+3)) = κ (i+4) := by
  rw [A,←r_late j i,E.act_app,k_old,if_neg (by omega : ¬i+2 < 1)]
  exact r_late j (i+1)

theorem a_early (l : i < 3) : E.act (A j) (κ i) = κ i := by
  apply E.crit_fix
  rw [cut_a]
  exact ((kappa_strictMono E j).monotone (by omega : i ≤ 2)).trans_lt (gap j).1

theorem b_early (l : i < 3) : E.act (B j) (κ i) = κ i := by
  rw [B,orbit_shift,if_pos l]

theorem agree (i : ℕ) : E.act (A j) (κ i) = E.act (B j) (κ i) := by
  by_cases l : i < 3
  · rw [a_early j l,b_early j l]
  obtain ⟨n,rfl⟩ : ∃ n, i = n+3 := ⟨i-3,by omega⟩
  rw [a_late,B,orbit_shift,if_neg l]

theorem exits : ¬Hit E j (R j) 1 := new_point j

theorem returns : E.act (C.comp (A j) (R j)) (κ 1) = κ 3 := by
  rw [C.act_comp];exact a_new j

theorem stays_out : ¬Hit E j (C.comp (B j) (R j)) 1 := by
  rw [Hit,C.act_comp,←gapPoint,b_new]
  exact new_point j

theorem apply_returns : E.act (E.app (A j) (R j)) (κ 1) = κ 3 := by
  have t := E.act_app (A j) (R j) (κ 1)
  rw [a_early j (by decide : 1 < 3)] at t
  exact t.trans (a_new j)

theorem apply_out : ¬Hit E j (E.app (B j) (R j)) 1 := by
  have t := E.act_app (B j) (R j) (κ 1)
  rw [b_early j (by decide : 1 < 3)] at t
  rw [Hit,t,←gapPoint,b_new]
  exact new_point j

end LogicUnity.CrossRepo.RealizeFresh

#print axioms LogicUnity.CrossRepo.RealizeFresh.gap
#print axioms LogicUnity.CrossRepo.RealizeFresh.different
#print axioms LogicUnity.CrossRepo.RealizeFresh.agree
#print axioms LogicUnity.CrossRepo.RealizeFresh.exits
#print axioms LogicUnity.CrossRepo.RealizeFresh.returns
#print axioms LogicUnity.CrossRepo.RealizeFresh.stays_out
#print axioms LogicUnity.CrossRepo.RealizeFresh.apply_returns
#print axioms LogicUnity.CrossRepo.RealizeFresh.apply_out
