import LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure

namespace LogicUnity.CrossRepo.Wilken2021W120RealizeFilteredScope
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W117RetainedVirtualAnchor
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure
noncomputable section

theorem segprefix_ge (l : O) (n : ℕ) : ∀ a∈segPrefix l n,upsilon l ≤ a := by
  induction n with
  | zero => simp [segPrefix]
  | succ n ih =>
    intro a M
    rcases List.mem_append.1 M with h | h
    · exact ih a h
    · rw [List.mem_singleton.1 h]
      exact upsilon_strictMono.monotone (le_self_add.trans le_self_add)

theorem refs_ge_limit {C : Block} {r : Stack C} (L : r.Legal) {a : O} (M : a∈r.fullRefs) :
    upsilon C.limit ≤ a := by
  rcases List.mem_append.1 M with h | h
  · exact segprefix_ge _ _ _ h
  · exact ((upsilon_strictMono.monotone le_self_add).trans (le_max_left _ 1)).trans
      (inner_ref_data L a h).1.le

theorem filter_segprefix (l z : O) (n m : ℕ) (M : m ≤ n)
    (L : upsilon (l+(m:O)) ≤ z) (U : z < upsilon (l+(m:O)+1)) :
    (segPrefix l n).filter (fun a => decide (a ≤ z))=segPrefix l m := by
  induction n with
  | zero => have e : m=0 := by omega
            simp [e,segPrefix]
  | succ n ih =>
    by_cases h : m=n+1
    · rw [← h]
      exact List.filter_eq_self.2 (fun a ha => decide_eq_true ((segprefix_root _ _ _ ha).2.trans L))
    · have H : m ≤ n := by omega
      have K : z < upsilon (l+(n:O)+1) :=
        U.trans_le (upsilon_strictMono.monotone (add_le_add_left (add_le_add_right (Nat.cast_le.2 H) l) 1))
      rw [segPrefix,List.filter_append,ih H]
      simp [K.not_ge]

theorem filtered_realization {C : Block} {s : Stack C} (L : s.Legal) {z : O}
    (lo : upsilon C.limit ≤ z) (pos : 0 < z) (cap : z ≤ s.cap) (inside : z < infOp s.base) :
    ∃ D : Block, ∃ t : State D, t.x=z ∧ t.stack.base ≤ z ∧
      t.stack.fullRefs=s.fullRefs.filter (fun a => decide (a ≤ z)) := by
  by_cases low : z < C.floor
  · have zl : z < upsilon (C.limit+(C.width:O)) := by
      change z < max (upsilon _) 1 at low
      exact (lt_max_iff.1 low).resolve_right (one_le_iff_pos.2 pos).not_gt
    have has : ∃ m : ℕ, z < upsilon (C.limit+(m:O)+1) := ⟨C.width,zl.trans (upsilon_strictMono (lt_add_one _))⟩
    let m := Nat.find has
    have top : z < upsilon (C.limit+(m:O)+1) := Nat.find_spec has
    have bot : upsilon (C.limit+(m:O)) ≤ z := by
      cases X : m with
      | zero => simpa using lo
      | succ n =>
        rw [Nat.cast_succ,← add_assoc]
        exact le_of_not_gt (fun bad => (show ¬ m ≤ n by omega) (Nat.find_min' has bad))
    have md : m ≤ C.width := Nat.find_min' has (zl.trans (upsilon_strictMono (lt_add_one _)))
    -- Use the exact smaller interval as the destination.
    let D : Block := ⟨C.limit,m,C.valid,(max_le bot (one_le_iff_pos.2 pos)).trans_lt (low.trans C.small)⟩
    let t : State D := ⟨.unit,z,trivial,(top.trans_eq (upsilon_add_one _)).le,
      top.trans_eq (upsilon_add_one _)⟩
    refine ⟨D,t,rfl,max_le bot (one_le_iff_pos.2 pos),?_⟩
    have E : s.refs.filter (fun a => decide (a ≤ z))=[] := by
      apply List.filter_eq_nil_iff.2
      intro a h
      simp [(low.trans (inner_ref_data L a h).1).not_ge]
    simp only [t,Stack.fullRefs,Stack.refs,D,List.append_nil]
    rw [List.filter_append,filter_segprefix _ _ _ _ md bot top,E,List.append_nil]
  · obtain ⟨t,T,P,R⟩ := filter_stack L z
    have all : ∀ a∈t.refs,a ≤ z := by
      intro a h
      rw [R,List.mem_filter] at h
      exact of_decide_eq_true h.2
    obtain ⟨cp,base⟩ := prune_state P L cap (le_of_not_gt low) all
    have q : z < infOp t.base := by rw [t.shared_inf T,← s.shared_inf L]; exact inside
    refine ⟨C,⟨t,z,T,cp,q⟩,rfl,base,?_⟩
    have F : (segPrefix C.limit C.width).filter (fun a => decide (a ≤ z))=
      segPrefix C.limit C.width := by
      apply List.filter_eq_self.2
      intro a am
      exact decide_eq_true (((segprefix_root _ _ _ am).2.trans (le_max_left _ _)).trans (le_of_not_gt low))
    change t.fullRefs=_
    simp only [Stack.fullRefs,List.filter_append,F,R]

theorem wide_surviving_destination (p : Grid) (r : List O) (x : O) (j : ℕ)
    (len : r.length=j+1) (pos : 1 ≤ j) (N : NuRegularRows (p++[r]))
    {C : Block} (s : State C)
    (source : s.stack.fullRefs=rs (p++[r]) (p.length+1) j)
    (nz : x≠0) (cap : tEnd x ≤ s.stack.cap) (inside : tEnd x < infOp s.stack.base)
    (a : Event) (survives : (prune (tEnd x) (compress (historyAt 0 (p++[r])))).getLast?=some a) :
    ∃ D : Block, ∃ t : State D, t.x=tEnd x ∧ t.stack.base ≤ t.x ∧
      t.stack.fullRefs=rs ((p++[r])++[[x]]) (p.length+2) 0 ∧ termRank t t.x=termRank s t.x := by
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
  · exact filtered_transfer s t (X.symm ▸ inside) (X.symm ▸ B) (X.symm ▸ E)
end
end LogicUnity.CrossRepo.Wilken2021W120RealizeFilteredScope
open LogicUnity.CrossRepo.Wilken2021W120RealizeFilteredScope
#print axioms filter_segprefix
#print axioms filtered_realization
#print axioms wide_surviving_destination
