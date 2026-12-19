import LogicUnity.CrossRepo.RealizeOrbitTapes
import LogicUnity.CrossRepo.AppSingleLevelQiEvaluator

/-!
# Exact interface between unlabelled recognition and finite Qi descent

An admitted chart confined below K is equivalent to a width-one
single-level certificate at K. We preserve the entire address list.
-/

namespace LogicUnity.CrossRepo.RealizeAdmittedChart
open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply AppFiniteLimitTransport
open AppSingleLevelPathBudget AppSingleLevelQiEvaluator RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum
open AppMixedSuffix (valid_bounded)

variable {K m : ℕ} {P : Pat} {xs : List ℕ}

theorem read_at (h : Admitted P xs) (i : ℕ) (a : i ≤ P.length+1) :
    read xs i = xs[i]'(by rw [h.length];omega) :=
  List.getD_eq_getElem _ _ _

theorem read_last (h : Admitted P xs) : read xs (P.length+1) = last xs := by
  have a := h.length
  let i := P.length+1
  have iw : i < xs.length := by unfold i;omega
  rw [read_at h _ le_rfl]
  apply le_antisymm (le_last h (List.getElem_mem _))
  obtain ⟨j,b,e⟩ := List.mem_iff_getElem.mp (last_mem h)
  rw [← e]
  rcases lt_or_eq_of_le (show j ≤ P.length+1 by omega) with l|rfl
  · exact (List.pairwise_iff_getElem.mp h.sorted _ _ b iw l).le
  · exact le_rfl

theorem to_chart (h : Admitted P xs) (b : last xs < K) :
    ∃ C : Chart K 1 P, C.theta = read xs ∧ C.top = last xs := by
  have g : Good K (read xs) (P.length+1) := by
    refine ⟨?_,(read_last h).trans_lt b⟩
    intro i j ij jN
    rw [read_at h _ (ij.le.trans jN),read_at h _ jN]
    exact List.pairwise_iff_getElem.mp h.sorted _ _ _ _ ij
  have a : ∀ r ∈ P, ∃ w, AppFiniteSourceSupply.Row K w (r.1.map (read xs)) r.2 := by
    intro r m
    refine (witness_at ?_ _).mp (h.rows r m)
    intro i p
    obtain ⟨j,u,rfl⟩ := List.mem_map.mp p
    exact (g.le (valid_bounded h.valid r m j u) le_rfl).trans_lt g.active
  obtain ⟨ws,rows⟩ := make_rows a
  obtain ⟨w,e⟩ := rows_last_exists rows h.valid
  obtain ⟨u,⟨_,s⟩,r⟩ := a ([0,1,2],1) (h.valid.starts.mem (by simp [base]))
  have z : Lined K (read xs 0) 1 (read xs 1) (read xs 2) :=
    ⟨_,⟨g.mono (by decide) (by omega),rfl⟩,u,s,r 0 (by simp),r 1 (by simp)⟩
  exact ⟨⟨h.valid,_,g,_,rows,_,e,z⟩,rfl,read_last h⟩

def listOf (C : Chart K m P) := (List.range (P.length+2)).map C.theta

theorem read_listOf (C : Chart K m P) (i : ℕ) (hi : i ≤ P.length+1) :
    read (listOf C) i = C.theta i := by
  rw [RealizeTapeRecognition.read,List.getD_eq_getElem _ _ (by simp [listOf];omega)]
  simp only [listOf,List.getElem_map,List.getElem_range]

theorem admitted (C : Chart K m P) : Admitted P (listOf C) := by
  refine ⟨C.valid,by simp [listOf],?_,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j u w l
    simp only [listOf,List.length_map,List.length_range] at w
    simp only [listOf,List.getElem_map,List.getElem_range]
    exact C.good.mono l (by omega)
  · intro r m
    have e : r.1.map (read (listOf C)) = r.1.map C.theta :=
      List.map_congr_left (fun i u => read_listOf C i (valid_bounded C.valid r m i u))
    unfold test
    rw [e]
    have b : ∀ j ∈ r.1.map C.theta, j < K := by
      intro j p
      obtain ⟨i,u,rfl⟩ := List.mem_map.mp p
      exact (C.good.le (valid_bounded C.valid r m i u) le_rfl).trans_lt C.good.active
    rw [witness_at b]
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    exact get_row C.rows hi

theorem list_top (C : Chart K m P) : last (listOf C) = C.top :=
  (read_last (admitted C)).symm.trans (read_listOf C _ le_rfl)

theorem recognized :
    RealizeTapeMinimum.pool P K ≠ [] ↔ Nonempty (Chart (K+1) 1 P) := by
  constructor
  · intro e
    obtain ⟨h,t⟩ := selected e
    obtain ⟨C,_⟩ := to_chart h (Nat.lt_succ_of_le t)
    exact ⟨C⟩
  · rintro ⟨C⟩
    have a : listOf C ∈ pool P K := pool_iff.mpr
      ⟨admitted C,by rw [list_top];exact Nat.le_of_lt_succ C.good.active⟩
    exact List.ne_nil_of_mem a

theorem budget (p : Admitted P xs) :
    ∃ u, QiEvaluator.eval (2^(last xs+1)) P 1 = some u ∧ QiEvaluator.Computes P 1 u ∧
      read xs 0 + 2^u ≤ last xs ∧ Acc (Move 1) P := by
  obtain ⟨C,h,t⟩ := to_chart p (Nat.lt_succ_self _)
  obtain ⟨u,r,l⟩ := eval_chart _ C (by decide) C.key_lt_table
  have g := lined_pow l C.good.active
  change C.theta 0 + 2^u ≤ C.top at g
  rw [t,h] at g
  exact ⟨u,r,QiEvaluator.eval_sound r,g,C.acces⟩

end LogicUnity.CrossRepo.RealizeAdmittedChart

#print axioms LogicUnity.CrossRepo.RealizeAdmittedChart.to_chart
#print axioms LogicUnity.CrossRepo.RealizeAdmittedChart.admitted
#print axioms LogicUnity.CrossRepo.RealizeAdmittedChart.recognized
#print axioms LogicUnity.CrossRepo.RealizeAdmittedChart.budget
