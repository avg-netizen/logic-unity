import LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints

namespace LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
  (floorBase floorBase_IsE1 floorBase_le floorBase_cover)
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero)
noncomputable section

private theorem interior_data {a : O} (e : IsEps a) (n : ¬ ∃ i, a=upsilon i) :
    floorBase a < a ∧ segmentMu a = muBase (floorBase a) a ∧
      globalLambda a = lambdaOp (baseΩ (floorBase a)) (baseΩ a) a := by
  have p := one_lt_of_eps e
  have sp := upsilonSeg_spec a
  have lo := sp.2.1.lt_of_ne (fun h => n ⟨_,h.symm⟩)
  have lb : floorBase a < a := max_lt lo p
  have ns : ¬∃ i, a=upsilon (i+1) := fun ⟨i,h⟩ => n ⟨i+1,h⟩
  refine ⟨lb,?_,?_⟩
  · rw [segmentMu,dif_neg ns]
    rfl
  · rw [globalLambda_nonroot n,segmentLambda,if_neg ns]

private theorem root_cases (i : O) : i=0 ∨ IsSuccLimit i ∨ ∃ j, i=j+1 := by
  by_cases z : i=0
  · exact .inl z
  · right
    by_cases h : IsSuccLimit i
    · exact .inl h
    · right
      have np : ¬IsSuccPrelimit i := fun b => h ((isSuccLimit_iff_of_orderBot).2 ⟨z,b⟩)
      obtain ⟨j,_,eq⟩ := not_isSuccPrelimit_iff_succ_eq.1 np
      rw [Order.succ_eq_add_one] at eq
      exact ⟨j,eq.symm⟩

theorem tailCritical_global {a z : O} (e : IsEps a) (n : ¬ IsLimitUpsilonRoot a) :
    tailCritical a z ≤ globalLambda a+1 := by
  by_cases root : ∃ i, a=upsilon i
  · obtain ⟨i,rfl⟩ := root
    rcases root_cases i with rfl | hl | ⟨j,rfl⟩
    · rw [upsilon_zero] at e
      exact ((one_lt_of_eps e).not_ge zero_le).elim
    · exact (n ⟨i,hl,rfl⟩).elim
    · rw [globalLambda_successor,upsilon_add_one (j+1),max_eq_left (one_lt_of_eps (upsilon_succ_eps j)).le,← segmentLambda_endpoint]
      exact tailCritical_endpoint j z
  · obtain ⟨lb,μ,lam⟩ := interior_data e root
    let B := floorBase a
    have bE := floorBase_IsE1 a
    have T := evalTheta bE (epsP₁₉ e) lb.le (floorBase_cover a)
    have d := epsilon_delta_ne_zero bE e lb T
    have law := lemma_3_14b (baseLadder bE) (baseLadder (.inr e)) (baseΩ_zero a) T d
    have m := (lemma_3_7_bounds (baseLadder bE) (baseLadder (.inr e)) (baseΩ_zero a) T d).2
    have L := globalLambda_nonroot root
    unfold tailCritical
    rw [← L,lam]
    by_cases zμ : z < segmentMu a
    · have h : z < muOp (baseΩ B) (baseΩ a) a := by rw [μ] at zμ; exact zμ
      have j : z < oneInf (baseΩ a) := h.trans m
      rw [if_pos zμ,rhoExt_of_ne j.ne,chiExt_of_ne j.ne]
      split
      · rename_i k
        exact (law.2 z h k).trans le_self_add
      · exact add_le_add_left (law.1 z h.le) 1
    · rw [if_neg zμ]

theorem epsilon_below_globalLambda {a b : O} (aE : IsEps a) (bE : IsEps b) (ab : a < b)
    (m : b ≤ segmentMu a) (n : ¬ IsLimitUpsilonRoot a) : b ≤ globalLambda a := by
  by_cases root : ∃ i, a=upsilon i
  · obtain ⟨i,rfl⟩ := root
    rcases root_cases i with rfl | hl | ⟨j,rfl⟩
    · rw [upsilon_zero] at aE
      exact ((one_lt_of_eps aE).not_ge zero_le).elim
    · exact (n ⟨i,hl,rfl⟩).elim
    · rwa [globalLambda_successor,← segmentMu_endpoint]
  · obtain ⟨lb,μ,lam⟩ := interior_data aE root
    have fE := floorBase_IsE1 a
    have T := evalTheta fE (epsP₁₉ aE) lb.le (floorBase_cover a)
    have d := epsilon_delta_ne_zero fE aE lb T
    rw [μ] at m
    rw [lam]
    exact ((lemma_3_14c (baseLadder fE) (baseLadder (.inr aE)) (baseΩ_zero a) T d).2
      (ab.le.trans m) b bE).1 m

theorem next_row_global_cap {r : Grid} (h : KappaRegularRows r) {i : ℕ}
    (lo : 1 ≤ i) (hi : i < r.length) (w : 1 < (rowAt r i).length)
    (e : IsEps (maxBase r i).value) (n : ¬IsLimitUpsilonRoot (maxBase r i).value) :
    nth r (i+1) 1 ≤ globalLambda (maxBase r i).value := by
  have L := (h.2 i lo hi).1
  rw [critical,if_neg w.not_ge] at L
  exact Order.lt_add_one_iff.1 (L.trans_le (tailCritical_global e n))

end
end LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap

open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
#print axioms tailCritical_global
#print axioms epsilon_below_globalLambda
#print axioms next_row_global_cap
