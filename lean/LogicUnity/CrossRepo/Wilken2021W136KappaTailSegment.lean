import LogicUnity.CrossRepo.Wilken2021W135WideTailHeadNonroot

namespace LogicUnity.CrossRepo.Wilken2021W136KappaTailSegment
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W132KappaRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W135WideTailHeadNonroot
noncomputable section

def roofIndex (a : O) : O := (upsilonSeg a).1+((upsilonSeg a).2:O)+1

theorem below_roof_segment {x a : O} (h : x < upsilon (roofIndex a)) :
    segLE (upsilonSeg x) (upsilonSeg a) := by
  by_cases L : upsilon ((upsilonSeg a).1+((upsilonSeg a).2:O)) ≤ x
  · have E := upsilonSeg_unique (upsilonSeg_spec a).1 L h
    apply le_of_eq
    exact congrArg toLex (E.trans (Prod.eta _))
  · exact upsilonSeg_mono ((lt_of_not_ge L).le.trans (upsilonSeg_spec a).2.1)

theorem no_root_interior {a x : O} (nr : a ∉ range upsilon) (L : a ≤ x)
    (H : x < upsilon (roofIndex a)) : x ∉ range upsilon := by
  rintro ⟨j,rfl⟩
  have S := (upsilonSeg_spec a).2.1
  have strict := S.lt_of_ne (fun e => nr ⟨_,e⟩)
  have P := (upsilon_strictMono.lt_iff_lt.1 (strict.trans_le L))
  have Q := upsilon_strictMono.lt_iff_lt.1 H
  exact P.not_ge (Order.lt_add_one_iff.1 Q)

theorem later_nonfinal_below_roof (c : IndexChain) (K : KappaNuUpsilon c)
    (md : MuDefinedOnRows c.rows) (nz : c.rows ≠ [[0]]) {i : ℕ}
    (P : 1 < i) (I : i ≤ c.rows.length) (W : 1 < (rowAt c.rows i).length) :
    ∀ j,1 ≤ j → j < (rowAt c.rows i).length → endpoint c.rows i j < upsilon (roofIndex (endpoint c.rows i 1)) := by
  let g := c.rows
  let a := endpoint g i 1
  let roof := upsilon (roofIndex a)
  have nr := later_wide_head_nonroot c K md nz P I W
  have G := good_regular c K nz
  intro j jl jh
  change endpoint g i j < roof
  induction j,jl using Nat.le_induction with
  | base => exact (upsilonSeg_spec a).2.2
  | succ j J ih =>
    have jg : j+1 < (rowAt g i).length := jh
    have E := edge_current K.1 (by omega : 1 ≤ i) I J (by omega : j < (rowAt g i).length)
    have B : a ≤ endpoint g i j := nonfinal_mono K (by omega) I le_rfl J (by omega)
    have U := ih (by omega)
    have N := no_root_interior nr B U
    have H := (interior_mu_lambda_lt E.1 N).1.trans_le (infinity_below_root (.inr E.1) U)
    have n : nth g i (j+1) ≠ 0 := by
      rw [nth_current (by omega) I (by omega) jg.le]
      exact G.pos _ (List.mem_of_getElem? (row_lookup (by omega) I)) _ (List.getElem_mem _)
    exact ((tEnd_le n).trans E.2).trans_lt H

theorem later_kappa_bound (c : IndexChain) (K : KappaNuUpsilon c)
    (md : MuDefinedOnRows c.rows) (nz : c.rows ≠ [[0]]) (P : 1 < c.rows.length)
    {y : O} (step : indexOf c=some (.kappa y)) :
    y < upsilon (roofIndex (endpoint c.rows c.rows.length 1)) := by
  let g := c.rows
  let i := g.length
  let w := (rowAt g i).length
  have il : 1 ≤ i := by change 1 ≤ g.length; exact P.le
  have R := row_lookup il (by rfl : i ≤ g.length)
  have N := c.nonemptyRow _ (List.mem_of_getElem? R)
  have Hz := last_critical_choice N
    (fun h => (epsP₁₉ (wide_base_eps K.1 il (by rfl : i ≤ g.length) h)).2.bot_lt) step
  have K1 : y < critical g i := Hz.1
  have K2 : (maxBase g i).value <  lastEnd g i → IsEps (lastEnd g i) → y ≠ lastEnd g i := Hz.2
  by_cases small : w ≤ 1
  · rw [critical,if_pos small] at K1
    have le : endpoint g i 1 / (unit g i).value ≤ endpoint g i 1 :=
      Ordinal.div_le_of_le_mul (le_mul_of_one_le_left bot_le (unit_one_le K.1 (by rfl : i ≤ g.length)))
    exact (((Order.lt_add_one_iff.1 K1).trans ((log_le_self _ _).trans le)).trans_lt
      (upsilonSeg_spec (endpoint g i 1)).2.2)
  · let j := w-1
    have j0 : 1 ≤ j := by omega
    have jh : j < (rowAt g i).length := by change j < w; omega
    have jw : j+1 ≤ (rowAt g i).length := by change j+1 ≤ w; omega
    have U : (maxBase g i).value=endpoint g i j := by
      change (baseAt g i w).value=_
      rw [base_previous_column _ _ _ (by omega : 1 < w)]
    have F : lastEnd g i=endpoint g i (j+1) := by
      rw [lastEnd,endpoint,nth_current il (by rfl) (by omega) jw]
      rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast N]
      simp [List.getLast_eq_getElem,j,w]
    obtain ⟨E,B⟩ := edge_current K.1 il (by rfl : i ≤ g.length) j0 jh
    have H := later_nonfinal_below_roof c K md nz P (by rfl : i ≤ g.length)
      (by omega : 1 < w) j j0 jh
    have vn : nth g i (j+1) ≠ 0 := by
      rw [nth_current il (by rfl) (by omega) jw]
      exact (good_regular c K nz).pos _ (List.mem_of_getElem? R) _ (List.getElem_mem _)
    rw [critical,if_neg small,U,F] at K1
    rw [U,F] at K2
    exact wide_root_barrier E (md i j il (by rfl) j0 jh) H ((tEnd_le vn).trans B) K1 K2

theorem later_kappa_segments (c : IndexChain) (K : KappaNuUpsilon c)
    (md : MuDefinedOnRows c.rows) (nz : c.rows ≠ [[0]]) (P : 1 < c.rows.length)
    {y : O} (step : indexOf c=some (.kappa y)) (yn : y ≠ 0) :
    segLE (upsilonSeg y) (upsilonSeg (nth c.rows c.rows.length 1)) ∧
      segLE (upsilonSeg (tEnd y)) (upsilonSeg (endpoint c.rows c.rows.length 1)) := by
  have H := below_roof_segment (later_kappa_bound c K md nz P step)
  have R := row_lookup (by omega : 1 ≤ c.rows.length) (by rfl : c.rows.length ≤ c.rows.length)
  have N : nth c.rows c.rows.length 1 ≠ 0 := by
    rw [nth_current (by omega) (by rfl) (by omega) (List.length_pos_iff.2 (c.nonemptyRow _ (List.mem_of_getElem? R)))]
    exact (good_regular c K nz).pos _ (List.mem_of_getElem? R) _ (List.getElem_mem _)
  exact ⟨H.trans (upsilonSeg_mono (tEnd_le N)),(upsilonSeg_mono (tEnd_le yn)).trans H⟩

end
end LogicUnity.CrossRepo.Wilken2021W136KappaTailSegment
open LogicUnity.CrossRepo.Wilken2021W136KappaTailSegment
#print axioms later_nonfinal_below_roof
#print axioms later_kappa_segments
