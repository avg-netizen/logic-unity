import LogicUnity.CrossRepo.Wilken2021W121FreshVirtualFloor

namespace LogicUnity.CrossRepo.Wilken2021W122NoNamedDestination
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (floorBase floorBase_cover floorBase_le)
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W121FreshVirtualFloor
noncomputable section

def SingleLinks (g : Grid) : Prop :=
  ∀ p u r q, g=p++[[u],r]++q → tEnd (headVal r) ≤ tEnd u

theorem singleton_links_regular (c : IndexChain) (κ : KappaNuUpsilon c) : SingleLinks c.rows := by
  intro p u r q eq
  have il : 1 ≤ p.length+1 := by omega
  have ig : p.length+1 < c.rows.length := by simp [eq]
  have E : c.rows=p++([[u],r]++q) := eq.trans (List.append_assoc ..)
  have q1 : c.rows[p.length]?=some [u] := by
    rw [E,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have q2 : c.rows[p.length+1]?=some r := by
    rw [E,List.getElem?_append_right (by omega),show p.length+1-p.length=1 by omega]
    rfl
  have row : rowAt c.rows (p.length+1)=[u] := by simp [rowAt,q1]
  have F := singleton_endpoint_nonincrease κ.1 κ.2.2 il ig (by simp [row])
  have A : endpoint c.rows (p.length+1) 1=tEnd u := by
    simp [endpoint,nth,entryAt,q1]
  have B : endpoint c.rows (p.length+1+1) 1=tEnd (headVal r) := by
    simp [endpoint,nth,entryAt,q2,headVal]
    cases r <;> rfl
  rwa [A,B] at F

private theorem head_event (g : Grid) (i : ℕ) {r : List O} (R : r∈g) (W : 1 < r.length) :
    ∃ a∈historyAt i g,a.2=tEnd (headVal r) := by
  induction g generalizing i with
  | nil => simp at R
  | cons row g ih =>
    rcases List.mem_cons.1 R with rfl | h
    · refine ⟨((i,0),tEnd (headVal r)),List.mem_append_right _ ?_,rfl⟩
      exact row_event_mem.2 ⟨rfl,W,by cases r <;> rfl⟩
    · obtain ⟨a,A,B⟩ := ih (i+1) h
      exact ⟨a,List.mem_append_left _ A,B⟩

theorem wide_heads_above (g : Grid) (z : O) (Q : query z (historyAt 0 g)=none)
    {r : List O} (R : r∈g) (W : 1 < r.length) :
    z < tEnd (headVal r) := by
  obtain ⟨a,M,E⟩ := head_event g 0 R W
  have L := List.find?_eq_none.1 Q a M
  exact E ▸ lt_of_not_ge (fun h => L (decide_eq_true h))

theorem all_heads_above (g : Grid) (z : O) (nonempty : ∀ r∈g,r ≠ [])
    (links : SingleLinks g) (wide : ∀ r∈g,1 < r.length → z ≤ tEnd (headVal r))
    (tail : ∀ u, g.getLast?=some [u] → z ≤ tEnd u) :
    ∀ r∈g, z ≤ tEnd (headVal r) := by
  induction g with
  | nil => simp
  | cons r g ih =>
    have E : r ≠ [] := nonempty r (by simp)
    cases g with
    | nil =>
      intro a ha
      have H : a=r := List.mem_singleton.1 ha
      subst a
      cases r with
      | nil => exact (E rfl).elim
      | cons u r =>
        cases r with
        | nil => exact tail u rfl
        | cons v r => exact wide _ (by simp) (by simp)
    | cons b g =>
      have S : SingleLinks (b::g) := by
        intro p u a q h
        exact links (r::p) u a q (by simp [h])
      have B := ih (fun q h => nonempty q (List.mem_cons_of_mem _ h)) S
        (fun q h w => wide q (List.mem_cons_of_mem _ h) w)
        (fun u h => tail u (by simpa using h))
      intro a h
      rcases List.mem_cons.1 h with rfl | h
      · by_cases W : 1 < a.length
        · exact wide a (by simp) W
        · cases a with
          | nil => exact (E rfl).elim
          | cons u t =>
            cases t with
            | cons v t => simp at W
            | nil => exact (B b (by simp)).trans (links [] u b g rfl)
      · exact B a h

theorem fresh_minimum (g : Grid) (z : O) (nonempty : ∀ r∈g,r ≠ [])
    (links : SingleLinks g) (Q : query z (historyAt 0 g)=none)
    (tail : ∀ u, g.getLast?=some [u] → z ≤ tEnd u) :
    ∀ a∈(assoc g).map headVal, z ≤ a := by
  have A := all_heads_above g z nonempty links (fun r R W => (wide_heads_above g z Q R W).le) tail
  intro a ha
  simp only [assoc,List.map_map] at ha
  obtain ⟨r,R,E⟩ := List.mem_map.1 ha
  cases r with
  | nil => exact (nonempty [] R rfl).elim
  | cons u t => exact E ▸ A _ R

theorem actual_fresh_unit {g : Grid} (x : O) (Q : query (tEnd x) (historyAt 0 g)=none) :
    let r := g++[[x]]
    unit r r.length=fallback r r.length ∧
      rs r r.length 0=virtualRefs r (fallback r r.length).address.1 := by
  let r := g++[[x]]
  have m : g.length < r.length := by simp [r]
  have T : picked r g.length=none := by
    unfold picked
    rw [head_last,hist_prefix,query_compress]
    exact Q
  have e := picked_virtual m T
  change (unit r r.length=fallback r r.length) ∧ _
  rw [show r.length=g.length+1 by simp [r]]
  refine ⟨e,?_⟩
  rw [rs_virtual _ (by omega) 0 (e.symm ▸ fallback_zero_column _ _),e]
  simp [rowRefs,r]

theorem fresh_destination {g : Grid} (nonempty : ∀ r∈g,r ≠ []) (ne : g ≠ [])
    (x : O) (nz : x ≠ 0) (links : SingleLinks g)
    (Q : query (tEnd x) (historyAt 0 g)=none)
    (tail : ∀ u, g.getLast?=some [u] → tEnd x ≤ tEnd u)
    (cap : tEnd (firstVal g) ≤ upsilon ((initialSegment g).1+1))
    (ct : tEnd x < ω₁) :
    let r := g++[[x]]
    nextRows r=none ∨
      ∃ C : Block, ∃ s : State C, s.x=tEnd x ∧ s.stack=.unit ∧ s.stack.base ≤ s.x ∧
        s.stack.fullRefs=rs r r.length 0 := by
  let r := g++[[x]]
  let l := (initialSegment g).1
  let z := tEnd x
  have z0 : 0 < z := (tEnd_spec nz).2.bot_lt
  have A := fresh_minimum g z nonempty links Q tail
  obtain ⟨un,rs0⟩ := actual_fresh_unit x Q
  have F := exact_fallback g ne x A
  have zcap : z ≤ upsilon (l+1) := by
    have R : firstRow g∈g := by cases g with
      | nil => exact (ne rfl).elim
      | cons a b => simp [firstRow]
    have S : headVal ((firstRow g).map tEnd)=tEnd (firstVal g) := by
      unfold firstVal
      cases t : firstRow g with
      | nil => exact (nonempty [] (t ▸ R) rfl).elim
      | cons a b => rfl
    have M : tEnd (firstVal g) ∈ (assoc g).map headVal := by
      rw [← S]
      exact List.mem_map_of_mem (List.mem_map_of_mem R)
    exact (A _ M).trans cap
  change unit r r.length=fallback r r.length at un
  change rs r r.length 0=virtualRefs r (fallback r r.length).address.1 at rs0
  change nextRows r=none ∨ _
  by_cases low : z < upsilon l
  · right
    rw [if_pos low] at F
    let C : Block := ⟨(upsilonSeg z).1,(upsilonSeg z).2,(upsilonSeg_spec z).1,(floorBase_le z0).trans_lt ct⟩
    let s : State C := ⟨.unit,z,trivial,(floorBase_cover z).le,floorBase_cover z⟩
    refine ⟨C,s,rfl,rfl,floorBase_le z0,?_⟩
    rw [rs0,F.2]
    simp [s,Stack.fullRefs,Stack.refs,C,z]
  · rw [if_neg low] at F
    rcases zcap.lt_or_eq with I | I
    · right
      have B : max (upsilon l) 1 ≤ z := max_le (le_of_not_gt low) (one_le_iff_pos.2 z0)
      have vl : l=0 ∨ IsSuccLimit l := (upsilonSeg_spec (firstVal g)).1
      let C : Block := ⟨l,0,vl,by simp only [Nat.cast_zero,add_zero]; exact B.trans_lt ct⟩
      have floor : C.floor=max (upsilon l) 1 := by simp [C,Block.floor]
      have U : z < infOp C.floor := by rw [floor,← upsilon_add_one]; exact I
      let s : State C := ⟨.unit,z,trivial,U.le,U⟩
      refine ⟨C,s,rfl,rfl,by change C.floor ≤ z; rw [floor]; exact B,?_⟩
      rw [rs0,F.2]
      simp [s,Stack.fullRefs,Stack.refs,C,segPrefix]
    · left
      rw [choose_singleton]
      have len : r.length=g.length+1 := by simp [r]
      change (choose 1 (unit r (g.length+1)).value z).map (append r)=none
      rw [← len]
      rw [un,F.1]
      have root : z∈range upsilon := ⟨l+1,I.symm⟩
      have U : max (upsilon l) 1 < z := by
        rw [I,upsilon_add_one]
        exact lt_infOp (isE1_max (upsilon_zero_or_eps _))
      rw [(choose_none_iff _ _ _).2 (.inl ⟨U,root⟩)]
      rfl

end
end LogicUnity.CrossRepo.Wilken2021W122NoNamedDestination
open LogicUnity.CrossRepo.Wilken2021W122NoNamedDestination
#print axioms singleton_links_regular
#print axioms fresh_minimum
#print axioms fresh_destination
