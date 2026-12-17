import LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant

namespace LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (floorBase)
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility (rs_append)
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W121FreshVirtualFloor
open LogicUnity.CrossRepo.Wilken2021W122NoNamedDestination
open LogicUnity.CrossRepo.Wilken2021W123CompleteKappaDestination
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
noncomputable section

theorem stack_last_full {C : Block} (r : Stack C) (ne : r.fullRefs ≠ []) :
    r.fullRefs.getLast?=some r.base := by
  cases r with
  | unit =>
    cases h : C.width with
    | zero => simp [Stack.fullRefs,Stack.refs,h,segPrefix] at ne
    | succ n =>
      simp [Stack.fullRefs,Stack.refs,h,segPrefix,Stack.base,Block.floor,Nat.cast_succ,← add_assoc,
        max_eq_left (one_lt_of_eps (upsilon_succ_eps (C.limit+(n:O)))).le]
  | push r a => simp [Stack.fullRefs,Stack.refs,Stack.base,List.getLast?_append]

theorem named_singleton_last {g : Grid} (x : O) {a : Event}
    (Q : query (tEnd x) (historyAt 0 g)=some a) :
    (rs (g++[[x]]) (g.length+1) 0).getLast?=some (unit (g++[[x]]) (g.length+1)).value := by
  let r := g++[[x]]
  have P : picked r g.length=some a := by unfold picked; rwa [head_last,hist_prefix,query_compress]
  obtain ⟨U,V⟩ := picked_named (by simp [r]) P
  have Z : (unit r (g.length+1)).address.2 ≠ 0 := by simp [U]
  have M : a∈historyAt 0 g := by
    obtain ⟨_,p,q,E,_⟩ := List.find?_eq_some_iff_append.1 Q
    exact E ▸ List.mem_append_right _ (by simp)
  obtain ⟨_,w,E,J,T⟩ := historyAt_mem.1 M
  simp only [Nat.sub_zero] at E
  have i : a.1.1 < g.length := (List.getElem?_eq_some_iff.1 E).choose
  have C : rowAt r (a.1.1+1)=w := by simp [r,rowAt,List.getElem?_append_left i,E]
  change (rs r (g.length+1) 0).getLast?=some (unit r (g.length+1)).value
  rw [rs_named r (by omega) 0 Z,U,V]
  change (rs r (a.1.1+1) (a.1.2+1)++rowRefs r (g.length+1) 0).getLast?=_
  simp only [rowRefs,List.take_zero,List.map_nil,List.append_nil]
  rw [rs_append (by omega) (by omega) (by rw [C]; exact J.le),List.getLast?_append]
  have E' : endpoint r (a.1.1+1) (a.1.2+1)=a.2 := by
    unfold endpoint nth entryAt
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel,List.getElem?_append_left i,E]
    simp [T]
  simp [E']

theorem fresh_refs_roots {g : Grid} (x : O)
    (Q : query (tEnd x) (historyAt 0 g)=none) :
    ∀ a∈rs (g++[[x]]) (g.length+1) 0,a∈range upsilon := by
  obtain ⟨_,E⟩ := actual_fresh_unit x Q
  have eq : (g++[[x]]).length=g.length+1 := by simp
  rw [eq] at E
  rw [E,virtualRefs]
  split
  · simp
  · intro a m
    exact (segprefix_root _ _ _ m).1

theorem identify_destination {g : Grid} (G : Good g) (x : O)
    (tail : ∀ u, g.getLast?=some [u] → tEnd x ≤ tEnd u)
    {C : Block} (s : State C) (endX : s.x=tEnd x)
    (base : s.stack.base ≤ s.x) (align : s.stack.fullRefs=rs (g++[[x]]) (g.length+1) 0) :
    nextRows (g++[[x]])=none ∨ (unit (g++[[x]]) (g.length+1)).value=s.stack.base := by
  cases Q : query (tEnd x) (historyAt 0 g) with
  | some a =>
    right
    have S := named_singleton_last x Q
    rw [← align] at S
    have ne : s.stack.fullRefs ≠ [] := by
      intro e; simp [e] at S
    exact Option.some.inj (S.symm.trans (stack_last_full s.stack ne))
  | none =>
    have U := all_roots_unit s.legal (align.symm ▸ fresh_refs_roots x Q)
    have H := fresh_minimum g (tEnd x) G.rows G.links Q tail
    have F := exact_fallback g G.nonempty x H
    have LU := (actual_fresh_unit x Q).1
    have len : (g++[[x]]).length=g.length+1 := by simp
    rw [len] at LU
    have fb : s.stack.base=floorBase (tEnd x) := by
      have B : C.floor ≤ tEnd x := by rw [← endX]; simpa only [U,Stack.base] using base
      have inside : tEnd x < infOp C.floor := endX ▸ (s.inside.trans_eq (s.stack.shared_inf s.legal))
      rw [U,Stack.base,floor_of_interval B inside]
    by_cases low : tEnd x < upsilon ((initialSegment g).1)
    · right
      rw [LU,← len,fb]
      exact (if_pos low ▸ F).1
    · have F' := if_neg low ▸ F
      let l := (initialSegment g).1
      have first : tEnd (firstVal g) ∈ (assoc g).map headVal := by
        obtain ⟨a,h,E⟩ := List.exists_cons_of_ne_nil G.nonempty
        have ne := G.rows a (by simp [E])
        obtain ⟨b,t,W⟩ := List.exists_cons_of_ne_nil ne
        rw [E,W]
        simp [firstVal,firstRow,headVal,assoc]
      have bound : tEnd x ≤ upsilon (l+1) := (H _ first).trans G.firstCap
      rcases bound.lt_or_eq with h | h
      · right
        have S : upsilonSeg (tEnd x)=(l,0) := by
          apply upsilonSeg_unique ((upsilonSeg_spec (firstVal g)).1)
          · change upsilon (l+((0:ℕ):O)) ≤ tEnd x
            simpa using (le_of_not_gt low : upsilon l ≤ tEnd x)
          · change tEnd x < upsilon (l+((0:ℕ):O)+1)
            simpa using h
        rw [LU,←len,fb,F'.1,floorBase,S]
        simp [l]
      · left
        apply singleton_root_stop g x ⟨l+1,h.symm⟩
        rw [LU,←len,F'.1]
        have one : (1:O) ≤ tEnd x := by
          rw [h,upsilon_add_one]
          exact (le_max_right (upsilon l) 1).trans (lt_infOp (isE1_max (upsilon_zero_or_eps l))).le
        exact max_le (le_of_not_gt low) one

theorem destination_unit {g : Grid} (G : Good g) {C : Block} (s : State C) (x : O)
    (tail : ∀ u, g.getLast?=some [u] → tEnd x ≤ tEnd u)
    (H : Destination s g x) :
    nextRows (g++[[x]])=none ∨ ∃ D : Block, ∃ t : State D, t.x=tEnd x ∧
      (unit (g++[[x]]) (g.length+1)).value=t.stack.base ∧ t.stack.base ≤ t.x ∧
      t.stack.fullRefs=rs (g++[[x]]) (g.length+1) 0 ∧ termRank t t.x=termRank s t.x := by
  rcases H with stop | ⟨D,t,X,B,R,S⟩
  · exact .inl stop
  · rw [show (g++[[x]]).length=g.length+1 by simp] at R
    rcases identify_destination G x tail t X B R with stop | U
    · exact .inl stop
    · exact .inr ⟨D,t,X,U,B,R,S⟩
end
end LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
#print axioms named_singleton_last
#print axioms identify_destination
#print axioms destination_unit
