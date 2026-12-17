import LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro

namespace LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W106UnitSelectedHistorySuffix
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
noncomputable section

theorem hist_prefix (p : Grid) (r : List O) :
    beforeHistory (p++[r]) p.length=historyAt 0 p := by simp [beforeHistory]

theorem head_last (p : Grid) (r : List O) :
    headArg (p++[r]) p.length=tEnd (headVal r) := by simp [headArg,rowAt]

theorem actual_init (p : Grid) (r : List O) (N : NuRegularRows (p++[r]))
    (core : (initialSegment (p++[r])).1=0) :
    rs (p++[r]) (p.length+1) 0=
      values (prune (tEnd (headVal r)) (compress (historyAt 0 p))) := by
  obtain ⟨P,E,H,_⟩ := actual_refs_pruned (p++[r]) N p.length (by simp)
  simpa only [E core,List.nil_append,hist_prefix,head_last] using H

theorem stack_base_last {C : Block} (s : Stack C) :
    s.base=s.refs.getLastD C.floor := by
  cases s with
  | unit => rfl
  | push r a =>
    change a = (r.refs++[a]).getLastD _
    rw [List.getLastD_eq_getLast?,List.getLast?_append]
    rfl

private theorem event_base (R : List Event) :
    (values R).getLastD 1=(R.head?.map Prod.snd).getD 1 := by
  cases R with
  | nil => rfl
  | cons a R =>
    rw [values,List.reverse_cons,List.map_append,List.getLastD_eq_getLast?,
      List.getLast?_append]
    rfl

theorem actual_unit (p : Grid) (r : List O) (N : NuRegularRows (p++[r]))
    (core : (initialSegment (p++[r])).1=0) :
    (unit (p++[r]) (p.length+1)).value=(rs (p++[r]) (p.length+1) 0).getLastD 1 := by
  let g := p++[r]
  have P := query_is_head (headArg g p.length) (compress (beforeHistory g p.length))
  change picked g p.length=_ at P
  rw [actual_init p r N core,event_base,← hist_prefix,← head_last,← P]
  cases h : picked g p.length with
  | none =>
    rw [picked_virtual (by simp [g]) h,core_fallback_unit core]
    rfl
  | some a =>
    exact (picked_named (by simp [g]) h).2

theorem choose_singleton (p : Grid) (u : O) :
    nextRows (p++[[u]]) =
      (choose 1 (unit (p++[[u]]) (p.length+1)).value (tEnd u)).map (append (p++[[u]])) := by
  let g := p++[[u]]
  have R : rowAt g (p.length+1)=[u] := by simp [g,rowAt]
  have M : maxBase g (p.length+1)=unit g (p.length+1) := by
    change baseAt g (p.length+1) (rowAt g (p.length+1)).length=_
    rw [R]
    rfl
  unfold nextRows
  dsimp only
  change (choose (rowAt g g.length).length (maxBase g g.length).value
    (lastEnd g g.length)).map _ = _
  rw [show g.length=p.length+1 by simp [g],M,lastEnd,R]
  rfl

theorem prune_state {C : Block} {s t : Stack C} {z : O} (P : Prunes z s t) (L : s.Legal)
    (cap : z ≤ s.cap) (lo : C.floor ≤ z) (all : ∀ a ∈ t.refs,a ≤ z) :
    z ≤ t.cap ∧ t.base ≤ z := by
  induction P with
  | keep r =>
    refine ⟨cap,?_⟩
    cases r with
    | unit => exact lo
    | push r a => exact all a (by simp [Stack.refs])
  | @drop a r t small P ih =>
    exact ih L.1 (small.le.trans L.2.2.2.2.2) all

private theorem log_pos {a x : O} (p : IsAddPrincipal a) (q : IsAddPrincipal x) (lt : a < x) :
    0 < log ω (x/a) := by
  obtain ⟨_,qp,h,_⟩ := principal_quotient p q lt
  obtain ⟨j,J⟩ := principal_eq_opow qp.1 qp.2
  have jp : 0 < j := by
    by_contra! n
    rw [le_antisymm n zero_le,opow_zero] at J
    exact h.ne J
  simpa [← J,log_opow one_lt_omega0] using jp

theorem singleton_log_macro (p : Grid) (u : O) {C : Block} (s : State C)
    (floor : C.floor=1) (endU : tEnd u=s.x) (P : IsAddPrincipal s.x)
    (up : s.stack.base < s.x) (ne : ¬ IsEps s.x)
    (N : NuRegularRows (p++[[u]])) (core : (initialSegment (p++[[u]])).1=0)
    (align : s.stack.refs=rs (p++[[u]]) (p.length+1) 0) :
    let a := log ω (s.x/s.stack.base)
    let g := (p++[[u]])++[[a]]
    nextRows (p++[[u]])=some g ∧ NuRegularRows g ∧
    (initialSegment g).1=0 ∧
    ∃ t : State C, t.x=tEnd a ∧ t.stack.refs=rs g (p.length+2) 0 ∧
      termRank t t.x < termRank s s.x := by
  let a := log ω (s.x/s.stack.base)
  let g := (p++[[u]])++[[a]]
  change nextRows (p++[[u]])=some g ∧ NuRegularRows g ∧ _ ∧ _
  have bp : IsAddPrincipal s.stack.base := by
    rcases s.stack.baseE s.legal with h | h
    · rw [h]; exact ⟨isPrincipal_add_one,one_ne_zero⟩
    · exact epsP₁₉ h
  have ap : 0 < a := log_pos bp P up
  have tp := (tEnd_spec ap.ne').2
  have on : C.floor ≤ tEnd a := by rw [floor]; exact one_le_iff_pos.2 tp.bot_lt
  have nr : s.x∉range upsilon := by
    rintro ⟨i,h⟩
    have i0 : i≠0 := fun q => P.2 (by simpa [q,upsilon_zero] using h.symm)
    exact ne (h ▸ upsilon_eps i i0)
  have base : (unit (p++[[u]]) (p.length+1)).value=s.stack.base := by
    rw [actual_unit p [u] N core,← align,stack_base_last,floor]
  have step : nextRows (p++[[u]])=some g := by
    rw [choose_singleton p u,base,endU]
    simp [choose,nr,up,up.ne,ne,append,a,g]
  have ng : NuRegularRows g := by
    intro r hr
    rcases List.mem_append.1 hr with h | h
    · exact N r h
    · rw [List.mem_singleton.1 h]; simp
  have cg : (initialSegment g).1=0 := by cases p <;> exact core
  refine ⟨step,ng,cg,?_⟩
  have D := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
    (s.stack.baseE s.legal) (s.stack.countable_base s.legal) up s.inside P ne
  have zle : tEnd a ≤ s.x := (tEnd_le ap.ne').trans D.1
  have zi : tEnd a < infOp s.stack.base := zle.trans_lt s.inside
  obtain ⟨b,B,Q,E⟩ := filter_stack s.legal (tEnd a)
  have R : b.refs=rs g (p.length+2) 0 := by
    rw [E,align,actual_init p [u] N core]
    change ((values (prune (tEnd u) (compress (historyAt 0 p)))).filter _) = _
    rw [endU,values_prune,List.filter_filter]
    change _ = rs ((p++[[u]])++[[a]]) _ _
    rw [show p.length+2=(p++[[u]] : Grid).length+1 by simp [Nat.add_assoc]]
    rw [actual_init (p++[[u]]) [a] ng cg,historyAt_append]
    simp only [historyAt,rowEvents,List.length_singleton,Nat.sub_self,List.range_zero,
      List.map_nil,List.reverse_nil,List.nil_append,headVal,List.headD_cons]
    rw [values_prune]
    congr 1
    funext x
    by_cases h : x ≤ tEnd a
    · simp [h,h.trans zle]
    · simp [h]
  have all : ∀ y∈b.refs,y ≤ tEnd a := by
    intro y hy
    rw [E,List.mem_filter] at hy
    exact of_decide_eq_true hy.2
  have caps := prune_state Q s.legal (zle.trans s.cap) on all
  let t : State C := ⟨b,tEnd a,B,caps.1,by rw [b.shared_inf B,← s.stack.shared_inf s.legal]; exact zi⟩
  refine ⟨t,rfl,R,?_⟩
  change scopedLength (refScope b.bases) b.base (tEnd a) < termRank s s.x
  rw [← prune_length s.legal zi Q]
  exact ((endpoint_length_le s D.1 ap.ne').1).trans_lt D.2
end
end LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
#print axioms actual_init
#print axioms actual_unit
#print axioms prune_state
#print axioms singleton_log_macro
