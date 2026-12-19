import LogicUnity.CrossRepo.DotWilkenBridgePaperEnumeration
import LogicUnity.CrossRepo.Wilken2021W52TrackingChain

namespace LogicUnity.CrossRepo.DotWilkenBridgeLaterRows
open Ordinal Wilken2021
open scoped Ordinal Classical
open Wilken2021W48IndexSegmentation Wilken2021W49UnitsBases Wilken2021W50CriticalKappa
open DotWilkenBridgePaperEnumeration
noncomputable section
set_option maxHeartbeats 600000

private theorem tend_zero : tEnd (0:O)=0 := by
  have no : ¬∃ a b, IsLastSplit a b (0:O) := by
    rintro ⟨a,b,H⟩
    have h : b ≤ a+b := le_add_self
    rw [← H.1] at h
    exact H.2.2.1 (le_antisymm h zero_le)
  simp [tEnd,lastSplit,no]

private theorem endpoint_lt_of_nth_lt {r : Grid} {i j : ℕ} {a : O}
    (ha : 0 < a) (h : nth r i j < a) : endpoint r i j < a := by
  unfold endpoint
  by_cases n : nth r i j=0
  · simpa [n,tend_zero] using ha
  exact (tEnd_le n).trans_lt h

private theorem ih_mu {a x y : O} (ea : IsEps a)
    (A : a ≤ DotWilkenHeight.towerID 1) (xA : x < a) (E : NuEdge x y) :
    y < a := by
  obtain ⟨ex,L⟩ := E
  have X : tEnd x < a := by
    by_cases z : x=0
    · simp [z,tend_zero,IsEps] at ex
    · exact (tEnd_le z).trans_lt xA
  have X1 := one_lt_of_eps ex
  have Xi : tEnd x < infOp 1 := by
    rw [infOp_one]
    exact X.trans (A.trans_lt (DotWilkenHeight.towerID_lt_W 1))
  rw [segmentMu_one_of X1 Xi] at L
  exact L.trans_lt (all_earlier_arith_caps_lt_epsilon_below_BHO ex ea X A).1

theorem row_lt_of_head_lt {a x : O} {xs : List O} (ea : IsEps a)
    (A : a ≤ DotWilkenHeight.towerID 1) (h : x < a) (C : (x::xs).IsChain NuEdge) :
    ∀ y∈x::xs, y < a := by
  induction xs generalizing x with
  | nil => simpa using h
  | cons z zs IH =>
    rw [List.isChain_cons_cons] at C
    intro y M
    rcases List.mem_cons.1 M with rfl | M
    · exact h
    exact IH (ih_mu ea A h C.1) C.2 y M

private theorem eligible_eps {r : Grid} {i : ℕ} {p : ℕ × ℕ}
    (N : NuRegularRows r) (E : Eligible r i p) :
    IsEps (endpoint r (p.1+1) (p.2+1)) := by
  obtain ⟨row,R,_,B,_⟩ := E
  have P := (N row (List.mem_of_getElem? R)).2
  have edge := (List.isChain_iff_getElem.1 P) p.2 B
  have eq : nth r (p.1+1) (p.2+1)=row[p.2] := by
    simp [nth,entryAt,R,List.getElem?_eq_getElem (show p.2 < row.length by omega)]
  rw [endpoint,eq]
  exact edge.1

theorem unit_one_excludes_any_eligible {r : Grid} {i : ℕ}
    (N : NuRegularRows r) (U : (unit r i).value=1) :
    ∀ p, ¬Eligible r i p := by
  intro p E
  have ne : (candidates r i).Nonempty := ⟨_,candidate_exact.2 E⟩
  obtain ⟨q,Q,_,_,V⟩ := unit_max ne
  have e := one_lt_of_eps (eligible_eps N Q)
  rw [←V,U] at e
  exact (lt_irrefl _ e)

theorem unit_one_later_head_end_lt {r : Grid} {i : ℕ} {a : O} {xs : List O}
    (N : NuRegularRows r) (R : r[0]?=some (a::xs)) (ep : IsEps a)
    (L : 1 < (a::xs).length) (i2 : 1 < i) (U : (unit r i).value=1) :
    endpoint r i 1 < a := by
  by_contra! H
  apply unit_one_excludes_any_eligible N U (0,0)
  refine ⟨a::xs,R,i2,L,?_⟩
  have n : nth r 1 1=a := by simp [nth,entryAt,R]
  rw [show endpoint r (0+1) (0+1)=tEnd a by exact congrArg tEnd n,
    tEnd_of_principal (principal_of_eps ep) (one_lt_of_eps ep).pos.ne']
  exact H

private theorem core_unit_one_le {r : Grid} {i : ℕ} (N : NuRegularRows r)
    (seg : (initialSegment r).1=0) : 1 ≤ (unit r i).value := by
  by_cases ne : (candidates r i).Nonempty
  · obtain ⟨p,E,_,_,V⟩ := unit_max ne
    exact V ▸ (one_lt_of_eps (eligible_eps N E)).le
  · simp [unit_virtual ne,core_fallback_unit seg]

private theorem row_lookup {g : Grid} {i : ℕ} (P : 1 ≤ i) (I : i ≤ g.length) :
    g[i-1]?=some (rowAt g i) := by
  simp [rowAt,List.getElem?_eq_getElem (by omega : i-1 < g.length)]

private theorem nth_current {g : Grid} {i j : ℕ} (P : 1 ≤ i) (I : i ≤ g.length) (J : 1 ≤ j)
    (h : j ≤ (rowAt g i).length) :
    nth g i j=(rowAt g i)[j-1]'(by omega) := by
  unfold nth entryAt
  rw [row_lookup P I]
  simp [List.getElem?_eq_getElem (by omega : j-1 < (rowAt g i).length)]

private theorem head_row_lt {c : IndexChain} {i : ℕ} {a : O}
    (N : NuRegularRows c.rows) (P : 1 ≤ i) (I : i ≤ c.rows.length)
    (ea : IsEps a) (A : a ≤ DotWilkenHeight.towerID 1) (H : nth c.rows i 1 < a) :
    ∀ y∈rowAt c.rows i, y < a := by
  have mem := List.mem_of_getElem? (row_lookup P I)
  have ne := c.nonemptyRow _ mem
  have L : 1 ≤ (rowAt c.rows i).length := by
    cases C : rowAt c.rows i with
    | nil => exact (ne C).elim
    | cons => simp
  have X := nth_current P I (by decide : 1 ≤ (1:ℕ)) L
  have C := (N _ mem).2
  cases R : rowAt c.rows i with
  | nil => exact (ne R).elim
  | cons x xs =>
    simp [R] at X
    exact row_lt_of_head_lt ea A (X ▸ H) (R ▸ C)

private theorem small_row_next_head {g : Grid} {i : ℕ} {a : O}
    (N : NuRegularRows g) (K : KappaRegularRows g)
    (seg : (initialSegment g).1=0) (P : 1 ≤ i) (I : i < g.length)
    (ea : IsEps a) (A : a ≤ DotWilkenHeight.towerID 1)
    (B : ∀ x∈rowAt g i, x < a) (H : nth g i 1 < a) :
    nth g (i+1) 1 < a := by
  have L := (K.2 i P I).1
  by_cases W : 1 < (rowAt g i).length
  · let w := (rowAt g i).length
    have M : (maxBase g i).value=endpoint g i (w-1) := by
      change (baseAt g i w).value=_
      rw [base_previous_column _ _ _ W]
    have J : 1 ≤ w-1 := by change 1 < w at W; omega
    have Q : w-1 ≤ (rowAt g i).length := Nat.sub_le _ _
    have X := nth_current P I.le J Q
    have XA : nth g i (w-1) < a := X.symm ▸ B _ (List.getElem_mem _)
    have E := (List.isChain_iff_getElem.1 (N _ (List.mem_of_getElem? (row_lookup P I.le))).2)
      (w-2) (by change w-2+1 < w; change 1 < w at W; omega)
    have eps : IsEps (endpoint g i (w-1)) := by
      rw [endpoint,X]
      simpa only [show w-1-1=w-2 by omega] using E.1
    have ep := endpoint_lt_of_nth_lt (one_lt_of_eps ea).pos XA
    have lim : endpoint g i (w-1) < infOp 1 := by
      rw [infOp_one]
      exact ep.trans (A.trans_lt (DotWilkenHeight.towerID_lt_W 1))
    have bound := (all_earlier_arith_caps_lt_epsilon_below_BHO eps ea ep A).2
    have crit := tailCritical_core (z:=lastEnd g i) eps (one_lt_of_eps eps) lim
    rw [segmentLambda_core lim,baseΩ_one] at crit
    rw [critical,if_neg (not_le.2 W),M] at L
    exact ((Order.lt_add_one_iff.1 (L.trans_le crit))).trans_lt bound
  · exact (critical_singleton_bound (not_lt.1 W) (core_unit_one_le N seg) L).trans_lt
      (endpoint_lt_of_nth_lt (one_lt_of_eps ea).pos H)

theorem smaller_after_first_singleton {c : IndexChain} {a : O}
    (N : NuRegularRows c.rows) (K : KappaRegularRows c.rows)
    (seg : (initialSegment c.rows).1=0)
    (R : c.rows[0]?=some [a]) (ea : IsEps a) (A : a ≤ DotWilkenHeight.towerID 1) :
    ∀ i, 1 < i → i ≤ c.rows.length → ∀ x∈rowAt c.rows i, x < a := by
  have row1 : rowAt c.rows 1=[a] := by simp [rowAt,R]
  have end1 : endpoint c.rows 1 1=a := by
    simpa [endpoint,nth,entryAt,R] using tEnd_of_principal (principal_of_eps ea) (one_lt_of_eps ea).pos.ne'
  have unit1 : unit c.rows 1=⟨(1,0),1⟩ := by
    have e : ¬(candidates c.rows 1).Nonempty := by
      rintro ⟨b,B⟩
      obtain ⟨p,rfl⟩ := toLex.surjective b
      obtain ⟨_,_,L,_,_⟩ := candidate_exact.1 B
      omega
    rw [unit_virtual e,core_fallback_unit seg]
  have m1 : (maxBase c.rows 1).value=1 := by
    simp [maxBase,R,baseAt,unit1]
  have last1 : lastEnd c.rows 1=a := by
    simpa [lastEnd,row1] using tEnd_of_principal (principal_of_eps ea) (one_lt_of_eps ea).pos.ne'
  have init (length : 2 ≤ c.rows.length) : nth c.rows 2 1 < a := by
    have h := K.2 1 (by decide) (by omega)
    have L := critical_singleton_bound (by simp [row1]) (by simp [unit1]) h.1
    rw [end1] at L
    rw [m1,last1] at h
    exact L.lt_of_ne (h.2 (one_lt_of_eps ea) ea)
  have heads (n : ℕ) (H : n+2 ≤ c.rows.length) : nth c.rows (n+2) 1 < a := by
    induction n with
    | zero => exact init H
    | succ n IH =>
      have Ni : 1 ≤ n+2 := by omega
      have Nr : n+2 < c.rows.length := by omega
      have h := IH Nr.le
      exact small_row_next_head N K seg Ni Nr ea A (head_row_lt N Ni Nr.le ea A h) h
  intro i G I
  have h := heads (i-2) (by omega)
  rw [Nat.sub_add_cancel (show 2 ≤ i by omega)] at h
  exact head_row_lt N (by omega) I ea A h

#print axioms smaller_after_first_singleton
#print axioms row_lt_of_head_lt
#print axioms unit_one_later_head_end_lt
end
end LogicUnity.CrossRepo.DotWilkenBridgeLaterRows
