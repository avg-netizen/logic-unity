import LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier

namespace LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W132KappaRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
noncomputable section

theorem row_lookup {g : Grid} {i : ℕ} (P : 1 ≤ i) (I : i ≤ g.length) :
    g[i-1]?=some (rowAt g i) := by
  simp [rowAt,List.getElem?_eq_getElem (by omega : i-1 < g.length)]

theorem nth_current {g : Grid} {i j : ℕ} (P : 1 ≤ i) (I : i ≤ g.length) (J : 1 ≤ j)
    (h : j ≤ (rowAt g i).length) :
    nth g i j=(rowAt g i)[j-1]'(by omega) := by
  unfold nth entryAt
  rw [row_lookup P I]
  simp [List.getElem?_eq_getElem (by omega : j-1 < (rowAt g i).length)]

theorem edge_current {g : Grid} (N : NuRegularRows g) {i j : ℕ}
    (P : 1 ≤ i) (I : i ≤ g.length) (J : 1 ≤ j) (h : j < (rowAt g i).length) :
    IsEps (endpoint g i j) ∧ nth g i (j+1) ≤ segmentMu (endpoint g i j) := by
  have E := List.isChain_iff_getElem.1 (N _ (List.mem_of_getElem? (row_lookup P I))).2
    (j-1) (by omega)
  change IsEps (tEnd _) ∧ _ ≤ segmentMu (tEnd _) at E
  rw [endpoint,nth_current P I J h.le,nth_current P I (by omega) (by omega)]
  simpa [Nat.sub_add_cancel J] using E

theorem unit_one_le {g : Grid} (N : NuRegularRows g) {i : ℕ} (I : i ≤ g.length) :
    1 ≤ (unit g i).value := by
  by_cases M : (candidates g i).Nonempty
  · obtain ⟨a,⟨r,R,li,lj,V⟩,_,_,eq⟩ := unit_max M
    have H : rowAt g (a.1+1)=r := by simp [rowAt,R]
    have E := (edge_current N (by omega : 1 ≤ a.1+1) (li.le.trans I)
      (by omega : 1 ≤ a.2+1) (H.symm ▸ lj)).1
    exact eq.symm ▸ (one_lt_of_eps E).le
  · rw [unit_virtual M,fallback]
    split <;> exact le_self_add

theorem row_nonfinal_below {g : Grid} (G : Good g) (md : MuDefinedOnRows g) {i : ℕ}
    (P : 1 ≤ i) (I : i ≤ g.length) (root : O) (start : endpoint g i 1 < upsilon root)
    (miss : ∀ j,1 ≤ j → j < (rowAt g i).length → endpoint g i j ≠ upsilon root) :
    ∀ j, 1 ≤ j → j < (rowAt g i).length → endpoint g i j < upsilon root := by
  intro j p h
  induction j,p using Nat.le_induction with
  | base => exact start
  | succ j jp ih =>
    obtain ⟨E,B⟩ := edge_current G.nu P I jp (by omega)
    have L := (segmentMu_le_inf E (md i j P I jp (by omega))).trans
      (infinity_below_root (.inr E) (ih (by omega)))
    have nz : nth g i (j+1) ≠ 0 := by
      rw [nth_current P I (by omega) h.le]
      exact G.pos _ (List.mem_of_getElem? (row_lookup P I)) _ (List.getElem_mem _)
    exact ((tEnd_le nz).trans (B.trans L)).lt_of_ne (miss (j+1) (by omega) h)

theorem following_below {c : IndexChain} (K : KappaNuUpsilon c) (md : MuDefinedOnRows c.rows)
    (nz : c.rows ≠ [[0]]) {i : ℕ} (P : 1 ≤ i) (I : i < c.rows.length)
    (root : O) (start : endpoint c.rows i 1 < upsilon root)
    (miss : ∀ j,1 ≤ j → j < (rowAt c.rows i).length → endpoint c.rows i j ≠ upsilon root) :
    nth c.rows (i+1) 1 < upsilon root ∧ endpoint c.rows (i+1) 1 < upsilon root := by
  let g := c.rows
  have gi : i < g.length := I
  have G := good_regular c K nz
  have H := K.2.2.2 i P I
  have raw : nth g (i+1) 1 < upsilon root := by
    let w := (rowAt g i).length
    by_cases small : w ≤ 1
    · rw [critical,if_pos small] at H
      have le : endpoint g i 1 / (unit g i).value ≤ endpoint g i 1 :=
        Ordinal.div_le_of_le_mul (le_mul_of_one_le_left bot_le (unit_one_le G.nu I.le))
      exact ((Order.lt_add_one_iff.1 H.1).trans ((log_le_self _ _).trans le)).trans_lt start
    · let j := w-1
      have jl : 1 ≤ j := by omega
      have jh : j < (rowAt g i).length := by change j < w; omega
      have M : (maxBase g i).value=endpoint g i j := by
        change (baseAt g i w).value=_
        rw [base_previous_column _ _ _ (by omega : 1 < w)]
      have jle : j+1 ≤ (rowAt g i).length := by change j+1 ≤ w; omega
      have Se : lastEnd g i=endpoint g i (j+1) := by
        rw [lastEnd,endpoint,nth_current P gi.le (by omega) jle]
        rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast
          (List.length_pos_iff.1 (by change 0<w; omega))]
        simp [List.getLast_eq_getElem,j,w]
      obtain ⟨E,B⟩ := edge_current G.nu P I.le jl jh
      have nz' : nth g i (j+1) ≠ 0 := by
        rw [nth_current P gi.le (by omega) jle]
        exact G.pos _ (List.mem_of_getElem? (row_lookup P gi.le)) _ (List.getElem_mem _)
      have below := row_nonfinal_below G md P I.le root start miss j jl jh
      rw [critical,if_neg small,M,Se] at H
      exact wide_root_barrier E (md i j P I.le jl jh) below ((tEnd_le nz').trans B)
        H.1 H.2
  have n : nth g (i+1) 1 ≠ 0 := by
    have row : rowAt g (i+1)∈g := List.mem_of_getElem? (row_lookup (by omega) (by omega))
    have P' := List.length_pos_iff.2 (G.rows _ row)
    rw [nth_current (by omega) (by omega) (by omega) P']
    exact G.pos _ row _ (List.getElem_mem _)
  exact ⟨raw,(tEnd_le n).trans_lt raw⟩

theorem root_arrival_trace (c : IndexChain) (K : KappaNuUpsilon c) (md : MuDefinedOnRows c.rows)
    (nz : c.rows ≠ [[0]]) {i : ℕ} (P : 1 < i) (I : i ≤ c.rows.length)
    (root : O) (first : endpoint c.rows 1 1 < upsilon root)
    (arrive : upsilon root ≤ nth c.rows i 1) :
    ∃ k j, 1 ≤ k ∧ k < i ∧ 1 ≤ j ∧ j < (rowAt c.rows k).length ∧
      endpoint c.rows k j=upsilon root := by
  by_contra! no
  have aux (k : ℕ) (L : 1 ≤ k) (U : k ≤ i) :
      endpoint c.rows k 1 < upsilon root ∧ (1 < k → nth c.rows k 1 < upsilon root) := by
    induction k,L using Nat.le_induction with
    | base => exact ⟨first,by omega⟩
    | succ k kl ih =>
      obtain ⟨R,S⟩ := following_below K md nz kl (by omega) root (ih (by omega)).1
        (fun j jl jh => no k j kl (by omega) jl jh)
      exact ⟨S,fun _ => R⟩
  exact (aux i (by omega) le_rfl).2 P |>.not_ge arrive
end
end LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
#print axioms following_below
#print axioms root_arrival_trace
