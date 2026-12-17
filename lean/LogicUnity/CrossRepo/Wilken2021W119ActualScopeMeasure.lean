import LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength

namespace LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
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
noncomputable section

theorem stack_order {C : Block} {r : Stack C} (L : r.Legal) :
    r.refs.Pairwise (· < ·) ∧ ∀ a∈r.refs,a ≤ r.base := by
  induction r with
  | unit => simp [Stack.refs]
  | push r a ih =>
    obtain ⟨S,B⟩ := ih L.1
    have I : r.base < a := L.2.2.1
    constructor
    · change (r.refs++[a]).Pairwise (· < ·)
      refine List.pairwise_append.2 ⟨S,by simp,?_⟩
      intro x h y e
      rw [List.mem_singleton.1 e]
      exact (B x h).trans_lt I
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact (B x h).trans I.le
      · exact (List.mem_singleton.1 h).le

theorem segprefix_order (l : O) (n : ℕ) : (segPrefix l n).Pairwise (· < ·) := by
  induction n with
  | zero => simp [segPrefix]
  | succ n ih =>
    rw [segPrefix,List.pairwise_append]
    refine ⟨ih,by simp,?_⟩
    intro a A b B
    rw [List.mem_singleton.1 B]
    exact (segprefix_root _ _ _ A).2.trans_lt (upsilon_strictMono (lt_add_one _))

theorem fullrefs_order {C : Block} {r : Stack C} (L : r.Legal) :
    r.fullRefs.Pairwise (· < ·) := by
  unfold Stack.fullRefs
  apply List.pairwise_append.2
  refine ⟨segprefix_order _ _,(stack_order L).1,?_⟩
  intro x hx y hy
  exact ((segprefix_root _ _ _ hx).2.trans (le_max_left _ _)).trans_lt (inner_ref_data L y hy).1

theorem virtual_roots (g : Grid) (i : ℕ) : ∀ a∈virtualAt g i,a ∈ range upsilon := by
  unfold virtualAt virtualRefs
  split
  · simp
  · intro a h
    exact (segprefix_root _ _ _ h).1

theorem from_views {C D : Block} (s : State C) (t : State D)
    (Z : t.x < infOp s.stack.base) (B : t.stack.base ≤ t.x)
    (P Q : List O) (H K : List Event)
    (source : s.stack.fullRefs=P++values H) (target : t.stack.fullRefs=Q++values K)
    (V : values K=(values H).filter (fun a => decide (a ≤ t.x)))
    (roots : ∀ a∈P,a∈range upsilon) (roots' : ∀ a∈Q,a∈range upsilon)
    (same : K≠[] → Q=P) : termRank t t.x=termRank s t.x := by
  cases K with
  | nil =>
    have tu : t.stack=.unit := by
      apply all_roots_unit t.legal
      rw [target]
      simpa [values] using roots'
    apply empty_named_transfer s t Z B tu
    intro a ha
    have M : a∈P++values H := source ▸ (List.mem_append_right _ ha : a∈s.stack.fullRefs)
    rcases List.mem_append.1 M with h | h
    · exact (inner_ref_not_root s.legal ha (roots a h)).elim
    · apply lt_of_not_ge
      intro le
      have L : a∈(values H).filter (fun a => decide (a ≤ t.x)) := List.mem_filter.2 ⟨h,decide_eq_true le⟩
      rw [← V] at L
      simp [values] at L
  | cons e E =>
    have QP := same (by simp)
    have mem : e.2∈values (e::E) := by simp [values,List.reverse_cons]
    rw [V,List.mem_filter] at mem
    have F : P.filter (fun a => decide (a ≤ t.x))=P := by
      apply List.filter_eq_self.2
      intro a ha
      have S := fullrefs_order s.legal
      rw [source] at S
      exact decide_eq_true (((List.pairwise_append.1 S).2.2 a ha e.2 mem.1).le.trans
        (of_decide_eq_true mem.2))
    apply filtered_transfer s t Z B
    rw [source,target,QP,V,List.filter_append,F]

private theorem prune_sub {z : O} {H : List Event} {a : Event} (m : a∈prune z H) :
    a∈H := (List.dropWhile_sublist (l := H) (p := fun c => decide (z < c.2))).subset m

theorem append_views {g : Grid} (ne : g≠[]) (x : O) (i : ℕ) (H : List Event)
    (ancestry : ∀ a∈H,a.1.1 < g.length) {C D : Block} (s : State C) (t : State D)
    (endX : t.x=tEnd x) (Z : t.x < infOp s.stack.base) (B : t.stack.base ≤ t.x)
    (source : s.stack.fullRefs=virtualAt g (origin i H)++values H)
    (target : t.stack.fullRefs=virtualAt (g++[[x]]) (origin g.length (prune (tEnd x) H))++
      values (prune (tEnd x) H))
    (V : values (prune (tEnd x) H)=(values H).filter (fun a => decide (a ≤ tEnd x))) :
    termRank t t.x=termRank s t.x := by
  apply from_views s t Z B _ _ H (prune (tEnd x) H) source target (endX.symm ▸ V) (virtual_roots g _)
    (virtual_roots (g++[[x]]) _)
  intro K
  obtain ⟨a,L⟩ : ∃ a, (prune (tEnd x) H).getLast?=some a := by
    exact ⟨_,List.getLast?_eq_some_getLast K⟩
  have I : a.1.1<g.length := ancestry a (prune_sub (List.mem_of_getLast? L))
  unfold origin
  rw [L,prune_retained_last _ _ L]
  exact virtualAt_append ne [[x]] I

theorem wide_actual_transfer (p : Grid) (r : List O) (x : O) (j : ℕ)
    (len : r.length=j+1) (pos : 1 ≤ j) (N : NuRegularRows (p++[r]))
    {C D : Block} (s : State C) (t : State D)
    (endX : t.x=tEnd x) (Z : t.x < infOp s.stack.base) (B : t.stack.base ≤ t.x)
    (source : s.stack.fullRefs=rs (p++[r]) (p.length+1) j)
    (target : t.stack.fullRefs=rs ((p++[r])++[[x]]) (p.length+2) 0) :
    termRank t t.x=termRank s t.x := by
  let g := p++[r]
  let H := compress (historyAt 0 g)
  have R : rowAt g (p.length+1)=r := by simp [g,rowAt]
  have S := (actual_refs_origin g N p.length (by simp [g])).2 j pos (by rw [R,len]; omega)
  dsimp only at S
  rw [full_old_history p r j len] at S
  have N' : NuRegularRows (g++[[x]]) := by
    intro y hy
    rcases List.mem_append.1 hy with m | m
    · exact N y m
    · rw [List.mem_singleton.1 m]; simp
  have T := (actual_refs_origin (g++[[x]]) N' g.length (by simp)).1
  rw [head_last,hist_prefix] at T
  change t.stack.fullRefs=rs (g++[[x]]) (p.length+2) 0 at target
  rw [show p.length+2=g.length+1 by simp [g,Nat.add_assoc]] at target
  apply append_views (by simp [g]) x p.length H (fun a h => ?_) s t endX Z B
    (source.trans S) (target.trans T) (values_prune ..)
  obtain ⟨_,r,h,_,_⟩ := historyAt_mem.1 (compress_mem h)
  exact (List.getElem?_eq_some_iff.1 h).choose

theorem filter_values (z : O) {H : List Event} (S : H.Pairwise (fun a b => b.2 ≤ a.2)) :
    values (prune z H)=(values H).filter (fun a => decide (a ≤ z)) := by
  rw [prune_eq_filter z S]
  unfold values
  induction H with
  | nil => rfl
  | cons a t ih =>
    have I := ih (List.pairwise_cons.1 S).2
    by_cases h : a.2 ≤ z <;> simp [h,List.reverse_cons,List.map_append,List.filter_append,I]

theorem singleton_actual_transfer (p : Grid) (u x : O)
    (N : NuRegularRows (p++[[u]])) (bound : tEnd x ≤ tEnd u)
    {C D : Block} (s : State C) (t : State D)
    (endX : t.x=tEnd x) (Z : t.x < infOp s.stack.base) (B : t.stack.base ≤ t.x)
    (source : s.stack.fullRefs=rs (p++[[u]]) (p.length+1) 0)
    (target : t.stack.fullRefs=rs ((p++[[u]])++[[x]]) (p.length+2) 0) :
    termRank t t.x=termRank s t.x := by
  let g := p++[[u]]
  let H := prune (tEnd u) (compress (historyAt 0 p))
  have G : historyAt 0 g=historyAt 0 p := by simp [g,historyAt_append,historyAt,rowEvents]
  have S := (actual_refs_origin g N p.length (by simp [g])).1
  rw [head_last,hist_prefix] at S
  have N' : NuRegularRows (g++[[x]]) := by
    intro y hy
    rcases List.mem_append.1 hy with m | m
    · exact N y m
    · rw [List.mem_singleton.1 m]; simp
  have T := (actual_refs_origin (g++[[x]]) N' g.length (by simp)).1
  rw [head_last,hist_prefix,G] at T
  change _ = virtualAt (g++[[x]]) (origin g.length (prune (tEnd x) (compress (historyAt 0 p))))++_ at T
  simp only [headVal,List.headD_cons] at T
  rw [← prunes_compose bound] at T
  change t.stack.fullRefs=rs (g++[[x]]) (p.length+2) 0 at target
  rw [show p.length+2=g.length+1 by simp [g,Nat.add_assoc]] at target
  have A : ∀ a∈H,a.1.1 < g.length := by
    intro a ha
    have M : a ∈ historyAt 0 p := compress_mem (prune_sub ha)
    obtain ⟨_,r,hh,_,_⟩ := historyAt_mem.1 M
    exact (List.getElem?_eq_some_iff.1 hh).choose.trans_le (by simp [g])
  apply append_views (by simp [g]) x p.length H A s t endX Z B (source.trans S) (target.trans T)
  apply filter_values
  unfold H
  rw [prune_eq_filter _ (compress_sorted _)]
  exact (compress_sorted _).sublist (List.filter_sublist ..)

end
end LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure
#print axioms fullrefs_order
#print axioms wide_actual_transfer
#print axioms singleton_actual_transfer
