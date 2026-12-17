import LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation

namespace LogicUnity.CrossRepo.Wilken2021W132KappaRegularityPreservation
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation
noncomputable section

theorem choose_critical {w : ℕ} {a b y : O}
    (W : 0 < w) (A : 1 < w → 0 < a) (H : choose w a b=some (.kappa y)) :
    y < (if w ≤ 1 then log ω (b/a)+1 else tailCritical a b) ∧
      (a < b → IsEps b → y ≠ b) := by
  by_cases root : a < b ∧ b∈range upsilon
  · simp [choose,root] at H
  unfold choose at H
  rw [if_neg root] at H
  by_cases one : w=1
  · rw [if_pos one] at H
    rw [if_pos (by omega)]
    by_cases ab : a=b
    · simp [ab] at H
    · rw [if_neg ab] at H
      by_cases eps : a < b ∧ IsEps b
      · simp [eps] at H
      · rw [if_neg eps] at H
        have E : log ω (b/a)=y := Next.kappa.inj (Option.some.inj H)
        exact ⟨E ▸ lt_add_one _,fun p q => (eps ⟨p,q⟩).elim⟩
  · have wpos : 1 < w := by omega
    rw [if_neg one] at H
    rw [if_neg wpos.not_ge]
    by_cases b1 : b=1
    · simp [b1] at H
    rw [if_neg b1] at H
    by_cases eps : a < b ∧ IsEps b
    · rw [if_pos eps] at H
      by_cases t : b=segmentMu a ∧ b < segmentLambda a
      · rw [if_pos t] at H
        have E : segmentLambda a=y := Next.kappa.inj (Option.some.inj H)
        rw [tailCritical,if_neg (t.1 ▸ lt_irrefl _)]
        exact ⟨E ▸ lt_add_one _,fun _ _ => (E ▸ t.2).ne'⟩
      · simp [t] at H
    · rw [if_neg eps] at H
      by_cases low : b < segmentMu a
      · rw [if_pos low] at H
        have E : rhoExt (baseΩ a) b=y := Next.kappa.inj (Option.some.inj H)
        refine ⟨?_,fun p q => (eps ⟨p,q⟩).elim⟩
        rw [← E,tailCritical,if_pos low]
        split
        · exact lt_add_of_pos_right _ (A wpos)
        · exact lt_add_one _
      · rw [if_neg low] at H
        have E : segmentLambda a=y := Next.kappa.inj (Option.some.inj H)
        rw [tailCritical,if_neg low]
        exact ⟨E ▸ lt_add_one _,fun p q => (eps ⟨p,q⟩).elim⟩

theorem endpoint_old_append {g : Grid} (h : Grid) {i : ℕ}
    (P : 1 ≤ i) (I : i ≤ g.length) (j : ℕ) :
    endpoint (g++h) i j=endpoint g i j := by
  unfold endpoint nth entryAt
  rw [List.getElem?_append_left (by omega)]

theorem critical_old_append {g : Grid} (N : g ≠ []) (h : Grid) {i : ℕ}
    (P : 1 ≤ i) (I : i ≤ g.length) :
    critical (g++h) i=critical g i ∧
      maxBase (g++h) i=maxBase g i ∧ lastEnd (g++h) i=lastEnd g i := by
  have R := rowAt_append h P I
  have U := unit_append N h P I
  have M : maxBase (g++h) i=maxBase g i := by
    change baseAt (g++h) i (rowAt (g++h) i).length=baseAt g i (rowAt g i).length
    rw [R]
    unfold baseAt
    rw [U,endpoint_old_append h P I]
  have E : lastEnd (g++h) i=lastEnd g i := by simp [lastEnd,R]
  exact ⟨by rw [critical,critical,R,endpoint_old_append h P I,U,M,E],M,E⟩

theorem kappa_append_of_bound {g : Grid} (N : g ≠ []) (y : O) (K : KappaRegularRows g)
    (bound : y < critical g g.length)
    (eps : (maxBase g g.length).value < lastEnd g g.length → IsEps (lastEnd g g.length) →
      y ≠ lastEnd g g.length) : KappaRegularRows (g++[[y]]) := by
  have len : (g++[[y]] : Grid).length=g.length+1 := by simp
  constructor
  · intro i P I W
    by_cases l : i ≤ g.length
    · exact (unit_append N [[y]] P l ▸ endpoint_old_append [[y]] P l 1 ▸
        K.1 i P l ((rowAt_append [[y]] P l) ▸ W))
    · have E : i=g.length+1 := by omega
      rw [E] at W
      simp [rowAt] at W
  · intro i P I
    have l : i ≤ g.length := by omega
    obtain ⟨C,M,E⟩ := critical_old_append N [[y]] P l
    rw [C,M,E]
    by_cases li : i < g.length
    · have H := K.2 i P li
      rw [nth_head,rowAt_append [[y]] (by omega) (by omega),← nth_head]
      exact H
    · have j : i=g.length := by omega
      rw [j,nth_head]
      have R : rowAt (g++[[y]]) (g.length+1)=[y] := by simp [rowAt]
      rw [R]
      exact ⟨bound,eps⟩

theorem last_critical_choice {g : Grid} (R : (rowAt g g.length) ≠ [])
    (A : 1 < (rowAt g g.length).length → 0 < (maxBase g g.length).value)
    {y : O}
    (H : choose (rowAt g g.length).length (maxBase g g.length).value (lastEnd g g.length)=some (.kappa y)) :
    y < critical g g.length ∧
      ((maxBase g g.length).value < lastEnd g g.length → IsEps (lastEnd g g.length) →
        y ≠ lastEnd g g.length) := by
  obtain ⟨B,E⟩ := choose_critical (List.length_pos_iff.2 R) A H
  refine ⟨?_,E⟩
  unfold critical
  by_cases k : (rowAt g g.length).length ≤ 1
  · rw [if_pos k] at B ⊢
    have w : (rowAt g g.length).length=1 := by
      have z := List.length_pos_iff.2 R; omega
    obtain ⟨u,U⟩ := List.length_eq_one_iff.1 w
    have M : maxBase g g.length=unit g g.length := by
      change baseAt g g.length (rowAt g g.length).length=_
      rw [w]; rfl
    have T : lastEnd g g.length=endpoint g g.length 1 := by rw [lastEnd,endpoint,nth_head,U]; rfl
    simpa [M,T] using B
  · simpa [k] using B

theorem wide_base_eps {g : Grid} (N : NuRegularRows g) {i : ℕ}
    (P : 1 ≤ i) (I : i ≤ g.length) (W : 1 < (rowAt g i).length) :
    IsEps (maxBase g i).value := by
  let r := rowAt g i
  let w := r.length
  have L : i-1 < g.length := by omega
  have R : g[i-1]?=some r := by simp [rowAt,List.getElem?_eq_getElem L,r]
  have E := (List.isChain_iff_getElem.1 (N r (List.mem_of_getElem? R)).2)
    (w-2) (by change w-2+1 < w; change 1 < w at W; omega)
  have M : (maxBase g i).value=endpoint g i (w-1) := by
    change (baseAt g i w).value=_
    rw [base_previous_column _ _ _ W]
  rw [M,endpoint,nth,entryAt,R,show w-1-1=w-2 by omega]
  change IsEps (tEnd (r[w-2]?.getD 0))
  rw [List.getElem?_eq_getElem (by change 1 < w at W; omega),Option.getD_some]
  exact E.1

theorem kappa_regular_extension (c : IndexChain) (K : KappaNuUpsilon c) {y : O}
    (H : indexOf c=some (.kappa y)) :
    KappaRegularRows (c.rows++[[y]]) := by
  have h := List.length_pos_iff.2 c.nonempty
  have R : (rowAt c.rows c.rows.length) ≠ [] := by
    apply c.nonemptyRow
    unfold rowAt
    rw [List.getElem?_eq_getElem (by omega : c.rows.length-1 < c.rows.length)]
    simp
  obtain ⟨B,E⟩ := last_critical_choice R (fun w => (epsP₁₉ (wide_base_eps K.1 h le_rfl w)).2.bot_lt) H
  exact kappa_append_of_bound c.nonempty y K.2.2 B E

end
end LogicUnity.CrossRepo.Wilken2021W132KappaRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W132KappaRegularityPreservation
#print axioms choose_critical
#print axioms wide_base_eps
#print axioms kappa_regular_extension
