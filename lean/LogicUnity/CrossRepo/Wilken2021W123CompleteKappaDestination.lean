import LogicUnity.CrossRepo.Wilken2021W122NoNamedDestination

namespace LogicUnity.CrossRepo.Wilken2021W123CompleteKappaDestination
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W106UnitSelectedHistorySuffix
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W117RetainedVirtualAnchor
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure
open LogicUnity.CrossRepo.Wilken2021W120RealizeFilteredScope
open LogicUnity.CrossRepo.Wilken2021W121FreshVirtualFloor
open LogicUnity.CrossRepo.Wilken2021W122NoNamedDestination
noncomputable section

def Destination {C : Block} (s : State C) (g : Grid) (x : O) : Prop :=
  let r := g++[[x]]
  nextRows r=none ∨ ∃ D : Block, ∃ t : State D,
    t.x=tEnd x ∧ t.stack.base ≤ t.x ∧ t.stack.fullRefs=rs r r.length 0 ∧ termRank t t.x=termRank s t.x

theorem named_unit_le (g : Grid) (x : O) {a : Event}
    (Q : query (tEnd x) (historyAt 0 g)=some a) :
    (unit (g++[[x]]) (g.length+1)).value ≤ tEnd x := by
  have P : picked (g++[[x]]) g.length=some a := by
    unfold picked
    rwa [head_last,hist_prefix,query_compress]
  rw [(picked_named (by simp) P).2]
  exact of_decide_eq_true (List.find?_eq_some_iff_append.1 Q).1

theorem singleton_root_stop (g : Grid) (x : O)
    (root : tEnd x∈range upsilon) (B : (unit (g++[[x]]) (g.length+1)).value ≤ tEnd x) :
    nextRows (g++[[x]])=none := by
  rw [choose_singleton]
  rcases B.eq_or_lt with h | h
  · rw [(choose_none_iff _ _ _).2 (.inr (.inl ⟨rfl,h⟩))]
    rfl
  · rw [(choose_none_iff _ _ _).2 (.inl ⟨h,root⟩)]
    rfl

theorem wide_destination (p : Grid) (r : List O) (j : ℕ)
    (len : r.length=j+1) (pos : 1 ≤ j)
    (nonempty : ∀ w∈p++[r],w ≠ []) (links : SingleLinks (p++[r]))
    (N : NuRegularRows (p++[r]))
    (global : tEnd (firstVal (p++[r])) ≤ upsilon ((initialSegment (p++[r])).1+1))
    {C : Block} (s : State C) (source : s.stack.fullRefs=rs (p++[r]) (p.length+1) j)
    (x : O) (nz : x ≠ 0) (cap : tEnd x ≤ s.stack.cap) (domain : tEnd x ≤ infOp s.stack.base) :
    Destination s (p++[r]) x := by
  let g := p++[r]
  have L : (g++[[x]]).length=p.length+2 := by simp [g]
  have ct : tEnd x < ω₁ := domain.trans_lt (infOp_lt_omega1 (s.stack.baseE s.legal) (s.stack.countable_base s.legal))
  cases Q : query (tEnd x) (historyAt 0 g) with
  | none =>
    have tail : ∀ u, g.getLast?=some [u] → tEnd x ≤ tEnd u := by
      intro u h
      have E : r=[u] := by simpa [g,List.getLast?_append] using h
      rw [E] at len
      simp at len
      omega
    rcases fresh_destination nonempty (by simp) x nz links Q tail global ct with stop | ⟨D,t,X,B,lo,R⟩
    · exact .inl stop
    · rcases domain.lt_or_eq with I | I
      · exact .inr ⟨D,t,X,lo,R,wide_actual_transfer p r x j len pos N s t X (X.symm ▸ I) lo
          source (L ▸ R)⟩
      · left
        have root : tEnd x∈range upsilon := ⟨_,(upsilon_add_one (C.limit+(C.width:O))).trans
          (s.stack.shared_inf s.legal).symm |>.trans I.symm⟩
        have F := exact_fallback g (by simp [g]) x (fresh_minimum g _ nonempty links Q tail)
        have U := (actual_fresh_unit x Q).1
        apply singleton_root_stop g x root
        rw [← show (g++[[x]]).length=g.length+1 by simp, U]
        dsimp only at F
        split at F
        · rw [F.1]; exact Wilken2021W31GreedyResolution.floorBase_le (tEnd_spec nz).2.bot_lt
        · rw [F.1]
          exact max_le (le_of_not_gt ‹¬tEnd x < upsilon (initialSegment g).1›)
            (one_le_iff_pos.2 (tEnd_spec nz).2.bot_lt)
  | some a =>
    rcases domain.lt_or_eq with I | I
    · have P : (prune (tEnd x) (compress (historyAt 0 g))).head?=some a :=
        (query_is_head ..).symm.trans ((query_compress _ _).trans Q)
      have K : prune (tEnd x) (compress (historyAt 0 g)) ≠ [] := by
        intro e; simp [e] at P
      obtain ⟨D,t,X,B,R,T⟩ := wide_surviving_destination p r x j len pos N s source nz cap I
        _ (List.getLast?_eq_some_getLast K)
      exact .inr ⟨D,t,X,B,L.symm ▸ R,T⟩
    · left
      have root : tEnd x∈range upsilon := ⟨_,(upsilon_add_one (C.limit+(C.width:O))).trans
        (s.stack.shared_inf s.legal).symm |>.trans I.symm⟩
      exact singleton_root_stop g x root (named_unit_le g x Q)

theorem singleton_named_destination (p : Grid) (u x : O)
    (N : NuRegularRows (p++[[u]])) (bound : tEnd x ≤ tEnd u)
    {C : Block} (s : State C) (source : s.stack.fullRefs=rs (p++[[u]]) (p.length+1) 0)
    (nz : x ≠ 0) (cap : tEnd x ≤ s.stack.cap) (I : tEnd x < infOp s.stack.base)
    (a : Event) (survive : (prune (tEnd x) (compress (historyAt 0 (p++[[u]])))).getLast?=some a) :
    Destination s (p++[[u]]) x := by
  let g := p++[[u]]
  let E := compress (historyAt 0 p)
  let H := prune (tEnd u) E
  let K := prune (tEnd x) E
  have G : historyAt 0 g=historyAt 0 p := by simp [g,historyAt_append,historyAt,rowEvents]
  have survive' : K.getLast?=some a := by
    change (prune (tEnd x) (compress (historyAt 0 g))).getLast?=some a at survive
    rwa [G] at survive
  have l : H.getLast?=some a := by
    apply prune_retained_last (tEnd x)
    change (prune (tEnd x) (prune (tEnd u) E)).getLast?=some a
    rwa [prunes_compose bound]
  have m : a∈historyAt 0 p := compress_mem ((List.dropWhile_sublist (l := E) (p := fun b : Event => decide (tEnd u < b.2))).subset
    (List.mem_of_getLast? l))
  obtain ⟨_,v,R,_,_⟩ := historyAt_mem.1 m
  have ar : a.1.1 < g.length := (List.getElem?_eq_some_iff.1 R).choose.trans_le (by simp [g])
  have old := (actual_refs_origin g N p.length (by simp [g])).1
  rw [head_last,hist_prefix] at old
  change _=virtualAt g (origin p.length H)++values H at old
  rw [show origin p.length H=a.1.1 by simp [origin,l]] at old
  have S := source.trans old
  have N' : NuRegularRows (g++[[x]]) := by
    intro y hy
    rcases List.mem_append.1 hy with M | M
    · exact N y M
    · rw [List.mem_singleton.1 M]; simp
  have new := (actual_refs_origin (g++[[x]]) N' g.length (by simp)).1
  rw [head_last,hist_prefix,G] at new
  change _=virtualAt (g++[[x]]) (origin g.length K)++values K at new
  rw [show origin g.length K=a.1.1 by simp [origin,survive'],virtualAt_append (by simp [g]) [[x]] ar] at new
  have hf : H.Pairwise (fun a b=>b.2 ≤ a.2) := by
    unfold H
    rw [prune_eq_filter _ (compress_sorted _)]
    exact (compress_sorted _).sublist (List.filter_sublist ..)
  have V : values K=(values H).filter (fun b=>decide (b ≤ tEnd x)) := by
    rw [← filter_values _ hf]
    change _=values (prune (tEnd x) (prune (tEnd u) E))
    rw [prunes_compose bound]
  have mem : a.2∈values K := List.mem_map_of_mem (List.mem_reverse.2 (List.mem_of_getLast? survive'))
  rw [V,List.mem_filter] at mem
  have lo : upsilon C.limit ≤ tEnd x := (refs_ge_limit s.legal
    (S.symm ▸ List.mem_append_right _ mem.1)).trans (of_decide_eq_true mem.2)
  have F : (virtualAt g a.1.1).filter (fun b=>decide (b ≤ tEnd x))=virtualAt g a.1.1 := by
    apply List.filter_eq_self.2
    intro b h
    have order := fullrefs_order s.legal
    rw [S] at order
    exact decide_eq_true (((List.pairwise_append.1 order).2.2 b h a.2 mem.1).le.trans (of_decide_eq_true mem.2))
  obtain ⟨D,t,X,B,A⟩ := filtered_realization s.legal lo (tEnd_spec nz).2.bot_lt cap I
  refine .inr ⟨D,t,X,X.symm ▸ B,?_,filtered_transfer s t (X.symm ▸ I) (X.symm ▸ B) (X.symm ▸ A)⟩
  rw [show (g++[[x]]).length=g.length+1 by simp, new,A,S,List.filter_append,F,V]

theorem singleton_destination (p : Grid) (u x : O)
    (nonempty : ∀ w∈p++[[u]],w ≠ []) (links : SingleLinks (p++[[u]]))
    (N : NuRegularRows (p++[[u]]))
    (global : tEnd (firstVal (p++[[u]])) ≤ upsilon ((initialSegment (p++[[u]])).1+1))
    {C : Block} (s : State C) (source : s.stack.fullRefs=rs (p++[[u]]) (p.length+1) 0)
    (nz : x ≠ 0) (bound : tEnd x ≤ tEnd u)
    (cap : tEnd x ≤ s.stack.cap) (I : tEnd x < infOp s.stack.base) :
    Destination s (p++[[u]]) x := by
  let g := p++[[u]]
  have ct : tEnd x < ω₁ := I.trans (infOp_lt_omega1 (s.stack.baseE s.legal) (s.stack.countable_base s.legal))
  cases Q : query (tEnd x) (historyAt 0 g) with
  | none =>
    have tail : ∀ a, g.getLast?=some [a] → tEnd x ≤ tEnd a := by
      intro a h
      have E : u=a := by simpa [g,List.getLast?_append] using h
      exact E ▸ bound
    rcases fresh_destination nonempty (by simp) x nz links Q tail global ct with stop | ⟨D,t,X,B,lo,R⟩
    · exact .inl stop
    · have L : (g++[[x]]).length=p.length+2 := by simp [g]
      exact .inr ⟨D,t,X,lo,R,singleton_actual_transfer p u x N bound s t X (X.symm ▸ I) lo source (L ▸ R)⟩
  | some a =>
    have P : (prune (tEnd x) (compress (historyAt 0 g))).head?=some a :=
      (query_is_head ..).symm.trans ((query_compress _ _).trans Q)
    have K : prune (tEnd x) (compress (historyAt 0 g)) ≠ [] := by
      intro e; simp [e] at P
    exact singleton_named_destination p u x N bound s source nz cap I _ (List.getLast?_eq_some_getLast K)
end
end LogicUnity.CrossRepo.Wilken2021W123CompleteKappaDestination
open LogicUnity.CrossRepo.Wilken2021W123CompleteKappaDestination
#print axioms wide_destination
#print axioms singleton_named_destination
#print axioms singleton_destination
