import LogicUnity.CrossRepo.Wilken2021W123CompleteKappaDestination

namespace LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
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
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure
noncomputable section

theorem same_head_first (p : Grid) {r w : List O} (E : headVal r=headVal w) :
    firstVal (p++[r])=firstVal (p++[w]) := by
  cases p with
  | nil => exact E
  | cons => rfl

theorem same_head_signature (p : Grid) {r w : List O} (R : r ≠ []) (W : w ≠ [])
    (E : headVal r=headVal w) :
    signature (p++[r])=signature (p++[w]) := by
  have I : (initialSegment (p++[r])).1=(initialSegment (p++[w])).1 := by
    simp only [initialSegment,same_head_first p E]
  have a : headVal (r.map tEnd)=headVal (w.map tEnd) := by
    cases r <;> cases w <;> simp_all [headVal]
  unfold signature
  rw [I]
  simp [assoc,a]

theorem same_head_unit (p : Grid) {r w : List O} (R : r ≠ []) (W : w ≠ [])
    (E : headVal r=headVal w) :
    unit (p++[r]) (p.length+1)=unit (p++[w]) (p.length+1) := by
  have H : picked (p++[r]) p.length=picked (p++[w]) p.length := by
    unfold picked
    rw [head_last,head_last,hist_prefix,hist_prefix,E]
  cases Q : picked (p++[r]) p.length with
  | none =>
    rw [picked_virtual (by simp) Q,picked_virtual (by simp) (H.symm.trans Q)]
    unfold fallback
    rw [same_head_signature p R W E]
    have I : (initialSegment (p++[r])).1=(initialSegment (p++[w])).1 := by
      simp only [initialSegment,same_head_first p E]
    rw [I]
  | some a =>
    obtain ⟨ar,vr⟩ := picked_named (by simp) Q
    obtain ⟨aw,vw⟩ := picked_named (by simp) (H.symm.trans Q)
    cases U : unit (p++[r]) (p.length+1)
    cases V : unit (p++[w]) (p.length+1)
    simp only [U,V] at ar vr aw vw
    simp [ar,aw,vr,vw]

theorem same_head_refs (p : Grid) {r w : List O} (R : r ≠ []) (W : w ≠ [])
    (E : headVal r=headVal w) :
    rs (p++[r]) (p.length+1) 0=rs (p++[w]) (p.length+1) 0 := by
  have P : 1 ≤ p.length+1 := by omega
  have U := same_head_unit p R W E
  by_cases Z : (unit (p++[r]) (p.length+1)).address.2=0
  · rw [rs_virtual _ P 0 Z,rs_virtual _ P 0 (U ▸ Z),← U]
    simp [rowRefs,virtualRefs,same_head_signature p R W E]
  · rw [rs_named _ P 0 Z,rs_named _ P 0 (U ▸ Z),← U]
    simp only [rowRefs,List.take_zero,List.map_nil,List.append_nil]
    have L := unit_column_pos_row_lt (p++[r]) P Z
    by_cases G : p=[]
    · have J : (unit (p++[r]) (p.length+1)).address.1=0 := by
        have plen : p.length=0 := by simp [G]
        omega
      rw [J,rs,rs]
    · have B : (unit (p++[r]) (p.length+1)).address.1 ≤ p.length := by omega
      rw [rs_append_rows G [r] B,rs_append_rows G [w] B]

theorem fullrefs_le_base {C : Block} {s : Stack C} (L : s.Legal) {x : O} (M : x∈s.fullRefs) :
    x ≤ s.base := by
  rcases List.mem_append.1 M with h | h
  · exact ((segprefix_root _ _ _ h).2.trans (le_max_left _ _)).trans (s.floor_le L)
  · exact (stack_order L).2 x h

private theorem keep_prefix (pre : List O) (u v : O) :
    (pre++[u,v]).take (pre.length+1)=pre++[u] := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    change (a::(pre++[u,v])).take (pre.length+1+1)=a::(pre++[u])
    simpa only [List.take_succ_cons] using congrArg (List.cons a) ih

theorem nu_entry_general (p : Grid) (pre : List O) (u : O) {C : Block} (s : State C)
    (endU : tEnd u=s.x) (e : IsEps s.x) (up : s.stack.base < s.x)
    (N : NuRegularRows (p++[pre++[u]]))
    (align : s.stack.fullRefs=rs (p++[pre++[u]]) (p.length+1) pre.length) :
    let g := p++[pre++[u,s.enter.μ]]
    NuRegularRows g ∧ s.enter.fullRefs=rs g (p.length+1) (pre.length+1) := by
  let g := p++[pre++[u,s.enter.μ]]
  have T : (pre++[u]).take pre.length=pre := by simp
  rw [last_refs,T] at align
  have rN := N (pre++[u]) (by simp)
  have bounds : ∀ x∈pre,tEnd x < s.x := by
    intro x hx
    have mem : tEnd x ∈ s.stack.fullRefs := by rw [align]; exact List.mem_append_right _ (List.mem_map_of_mem hx)
    exact (fullrefs_le_base s.legal mem).trans_lt up
  have ng : NuRegularRows g := by
    intro row m
    rcases List.mem_append.1 m with m | m
    · exact N row (List.mem_append_left _ m)
    · rw [List.mem_singleton.1 m]
      constructor
      · rw [show (pre++[u,s.enter.μ]).dropLast=pre++[u] by simp]
        have P : pre.Pairwise (fun x y => tEnd x < tEnd y) := by
          simpa [List.dropLast_append_cons] using rN.1
        refine List.pairwise_append.2 ⟨P,by simp,?_⟩
        intro a ha b hb
        simpa [List.mem_singleton.1 hb,endU] using bounds a ha
      · rw [show pre++[u,s.enter.μ]=(pre++[u])++[s.enter.μ] by simp]
        refine List.isChain_append.2 ⟨rN.2,by simp,?_⟩
        intro a ha b hb
        have A : u=a := by simpa [List.getLast?_append] using ha
        have B : s.enter.μ=b := by simpa using hb
        simp [← A,← B,NuEdge,endU,e,(mu_data s e up).1]
  refine ⟨ng,?_⟩
  have push : s.enter.fullRefs=s.stack.fullRefs++[s.x] := by simp [State.enter,Stack.fullRefs,Stack.refs,List.append_assoc]
  have h : headVal (pre++[u])=headVal (pre++[u,s.enter.μ]) := by cases pre <;> rfl
  have J := same_head_refs p (r := pre++[u]) (w := pre++[u,s.enter.μ]) (by simp) (by simp) h
  rw [push,last_refs,align,keep_prefix,← J]
  simp [endU,List.append_assoc]

theorem interior_not_root {C : Block} (s : State C) (up : s.stack.base < s.x) :
    s.x ∉ range upsilon := by
  have L : C.floor < s.x := (s.stack.floor_le s.legal).trans_lt up
  have U := s.inside.trans_eq (s.stack.shared_inf s.legal)
  rintro ⟨i,e⟩
  rw [← e] at L U
  have H := upsilon_strictMono.lt_iff_lt.1 ((le_max_left _ _).trans_lt L)
  have I := upsilon_strictMono.lt_iff_lt.1 (U.trans_eq (upsilon_add_one _).symm)
  exact H.not_ge (Order.lt_add_one_iff.1 I)

theorem singleton_nu_general (p : Grid) (u : O) {C : Block} (s : State C)
    (base : (unit (p++[[u]]) (p.length+1)).value=s.stack.base)
    (endU : tEnd u=s.x) (e : IsEps s.x) (up : s.stack.base < s.x) :
    nextRows (p++[[u]])=some (p++[[u,s.enter.μ]]) := by
  have nr := interior_not_root s up
  rw [choose_singleton p u,base,endU]
  simp [choose,nr,up,up.ne,e,(mu_data s e up).1,append_nu_form]

end
end LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
#print axioms same_head_refs
#print axioms nu_entry_general
#print axioms singleton_nu_general
