import LogicUnity.CrossRepo.Wilken2021W152ExactCriticalUnit
namespace LogicUnity.CrossRepo.Wilken2021W153CriticalAncestryTransfer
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
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (floorBase)
open LogicUnity.CrossRepo.Wilken2021W151StackCriticalWindows
open LogicUnity.CrossRepo.Wilken2021W152ExactCriticalUnit
noncomputable section

theorem singleton_exact_filter (p : Grid) (u x : O)
    (N : NuRegularRows (p++[[u]])) (bound : tEnd x ≤ tEnd u)
    {C : Block} (s : State C) (source : s.stack.fullRefs=rs (p++[[u]]) (p.length+1) 0)
    (nz : x ≠ 0) (cap : tEnd x ≤ s.stack.cap) (I : tEnd x < infOp s.stack.base)
    (a : Event) (survive : (prune (tEnd x) (compress (historyAt 0 (p++[[u]])))).getLast?=some a) :
    ∃ D : Block, ∃ t : State D, t.x=tEnd x ∧ t.stack.base ≤ t.x ∧
      t.stack.fullRefs=rs ((p++[[u]])++[[x]]) ((p++[[u]]).length+1) 0 ∧
      t.stack.fullRefs=s.stack.fullRefs.filter (fun v => decide (v ≤ tEnd x)) := by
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
  refine ⟨D,t,X,X.symm ▸ B,?_,A⟩
  rw [new,A,S,List.filter_append,F,V]

theorem wide_exact_filter (p : Grid) (r : List O) (x : O) (j : ℕ)
    (len : r.length=j+1) (pos : 1 ≤ j) (N : NuRegularRows (p++[r]))
    {C : Block} (s : State C)
    (source : s.stack.fullRefs=rs (p++[r]) (p.length+1) j)
    (nz : x≠0) (cap : tEnd x ≤ s.stack.cap) (inside : tEnd x < infOp s.stack.base)
    (a : Event) (survives : (prune (tEnd x) (compress (historyAt 0 (p++[r])))).getLast?=some a) :
    ∃ D : Block, ∃ t : State D, t.x=tEnd x ∧ t.stack.base ≤ t.x ∧
      t.stack.fullRefs=rs ((p++[r])++[[x]]) (p.length+2) 0 ∧ t.stack.fullRefs=s.stack.fullRefs.filter (fun v => decide (v ≤ tEnd x)) := by
  let g := p++[r]
  let H := compress (historyAt 0 g)
  let K := prune (tEnd x) H
  let P := virtualAt g a.1.1
  obtain ⟨S,T⟩ := surviving_append p r x j len pos N a survives
  change rs g (p.length+1) j=P++values H at S
  change rs (g++[[x]]) (p.length+2) 0=P++(values H).filter (fun b=>decide (b ≤ tEnd x)) at T
  have S' := source.trans S
  have l : a.2 ∈ values K := by
    unfold values
    exact List.mem_map_of_mem (List.mem_reverse.2 (List.mem_of_getLast? survives))
  rw [show values K=(values H).filter (fun b=>decide (b ≤ tEnd x)) from values_prune ..,List.mem_filter] at l
  have lo : upsilon C.limit ≤ tEnd x := (refs_ge_limit s.legal
    (S'.symm ▸ List.mem_append_right _ l.1)).trans (of_decide_eq_true l.2)
  have n0 := (tEnd_spec nz).2.bot_lt
  obtain ⟨D,t,X,B,E⟩ := filtered_realization s.legal lo n0 cap inside
  have P' : P.filter (fun b=>decide (b ≤ tEnd x))=P := by
    have pq := fullrefs_order s.legal
    rw [S'] at pq
    apply List.filter_eq_self.2
    intro b h
    exact decide_eq_true (((List.pairwise_append.1 pq).2.2 b h a.2 l.1).le.trans (of_decide_eq_true l.2))
  refine ⟨D,t,X,X.symm ▸ B,?_,?_⟩
  · rw [E,S',List.filter_append,P',T]
  · exact X ▸ E

theorem mem_bases_iff {C : Block} {r : Stack C} {b : O} :
    b∈r.bases ↔ b=C.floor ∨ b∈r.refs := by
  induction r with
  | unit => simp [Stack.bases,Stack.refs]
  | push p a ih => simp only [Stack.bases,Stack.refs,List.mem_cons,List.mem_append,ih]; tauto

theorem bases_filter {C D : Block} (s : State C) (t : State D)
    (above : C.floor ≤ t.x) (below : t.x < infOp s.stack.base) (bt : t.stack.base ≤ t.x)
    (exactFilter : t.stack.fullRefs=s.stack.fullRefs.filter (fun a => decide (a ≤ t.x))) :
    ∀ b, b∈t.stack.bases ↔ b∈s.stack.bases ∧ b≤t.x := by
  have eq : D.floor=C.floor :=
    (floor_of_interval ((t.stack.floor_le t.legal).trans bt) (t.inside.trans_eq (t.stack.shared_inf t.legal))).symm.trans
      (floor_of_interval above (below.trans_eq (s.stack.shared_inf s.legal)))
  intro b
  simp only [mem_bases_iff,eq]
  by_cases e : b=C.floor
  · simp [e,above]
  simp only [e,false_or]
  have ref_iff {B : Block} {r : Stack B} (h : B.floor < b) :
      b∈r.fullRefs ↔ b∈r.refs := by
    unfold Stack.fullRefs
    simp only [List.mem_append]
    exact or_iff_right (fun m => h.not_ge ((segprefix_root _ _ _ m).2.trans (le_max_left _ _)))
  constructor
  · intro bm
    have h : C.floor < b := eq.symm ▸ (inner_ref_data t.legal b bm).1
    have m : b∈t.stack.fullRefs := List.mem_append_right _ bm
    rw [exactFilter,List.mem_filter,ref_iff h] at m
    exact ⟨m.1,of_decide_eq_true m.2⟩
  · rintro ⟨bm,bx⟩
    have h : D.floor < b := eq.symm ▸ (inner_ref_data s.legal b bm).1
    rw [← ref_iff (r := t.stack) h,exactFilter,List.mem_filter]
    exact ⟨List.mem_append_right _ bm,decide_eq_true bx⟩

theorem clean_retained {g : Grid} {a : Event} (H : CleanAfter g a) {z : O} (az : a.2 ≤ z) :
    a∈prune z (compress (historyAt 0 g)) := by
  obtain ⟨newer,older,E,_⟩ := history_partial_split H.1
  have P := history_descending g 0
  rw [E] at P
  have big : ∀ b∈newer,a.2 < b.2 := fun b bm =>
    H.2 b (E ▸ List.mem_append_left _ bm) ((List.pairwise_append.1 P).2.2 b bm a (by simp))
  have aux (n : List Event) (A : ∀ b∈n,a.2 < b.2) : a∈compress (n++a::older) := by
    induction n with
    | nil => simp [compress]
    | cons b n ih =>
      rw [List.cons_append,compress]
      apply List.mem_cons_of_mem
      rw [prune_eq_filter _ (compress_sorted _),List.mem_filter]
      exact ⟨ih (fun v m => A v (List.mem_cons_of_mem _ m)),decide_eq_true (A b (by simp)).le⟩
  rw [prune_eq_filter _ (compress_sorted _),List.mem_filter,E]
  exact ⟨aux newer big,decide_eq_true az⟩

theorem clean_last_survives {g : Grid} {a : Event} (H : CleanAfter g a) {z : O} (az : a.2 ≤ z) :
    ∃ b, (prune z (compress (historyAt 0 g))).getLast? = some b := by
  have m := clean_retained H az
  let l := prune z (compress (historyAt 0 g))
  have n : l ≠ [] := List.ne_nil_of_mem m
  exact ⟨l.getLast n,List.getLast?_eq_some_getLast n⟩

#print axioms singleton_exact_filter
#print axioms wide_exact_filter
#print axioms bases_filter
#print axioms clean_retained
#print axioms clean_last_survives
end
end LogicUnity.CrossRepo.Wilken2021W153CriticalAncestryTransfer
