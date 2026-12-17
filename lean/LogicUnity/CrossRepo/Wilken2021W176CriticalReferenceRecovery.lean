import LogicUnity.CrossRepo.Wilken2021W175RetainedCriticalDepth

namespace LogicUnity.CrossRepo.Wilken2021W176CriticalReferenceRecovery
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W106UnitSelectedHistorySuffix
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W117RetainedVirtualAnchor
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W127AllSegmentCompressedTermination
open LogicUnity.CrossRepo.Wilken2021W152ExactCriticalUnit
open LogicUnity.CrossRepo.Wilken2021W153CriticalAncestryTransfer
open LogicUnity.CrossRepo.Wilken2021W154DominantCriticalFlag
open LogicUnity.CrossRepo.Wilken2021W155CriticalFrameRun
open LogicUnity.CrossRepo.Wilken2021W164HeadHistoryProjection
noncomputable section

def markRefs (g : Grid) (a : Event) : List O := rs g (a.1.1+1) (a.1.2+1)

theorem mark_ref_view {g : Grid} (N : NuRegularRows g) {a : Event} (H : CleanAfter g a) :
    let K := prune a.2 (compress (historyAt 0 g))
    markRefs g a=virtualAt g (origin a.1.1 K)++values K := by
  obtain ⟨_,r,R,J,_⟩ := historyAt_mem.1 H.1
  simp only [Nat.sub_zero] at R
  have I := (List.getElem?_eq_some_iff.1 R).choose
  have E : rowAt g (a.1.1+1)=r := by simp [rowAt,R]
  have C := (actual_refs_origin g N a.1.1 I).2 (a.1.2+1) (by omega) (E.symm ▸ J)
  dsimp only at C
  rw [Nat.add_sub_cancel,← selected_suffix (exact_query H)] at C
  exact C

theorem exact_mark_filter {g : Grid} (N : NuRegularRows g) {a : Event} (H : CleanAfter g a)
    {r : List O} (ordered : r.Pairwise (· < ·)) (j : ℕ) (B : List Event) (sorted : B.Pairwise (fun a b => b.2 ≤ a.2))
    (src : r=virtualAt g (origin j B)++values B)
    (K : prune a.2 B=prune a.2 (compress (historyAt 0 g))) :
    markRefs g a=r.filter (fun b => decide (b≤a.2)) := by
  let X := prune a.2 B
  have M : a∈X := by change a∈prune a.2 B; rw [K]; exact clean_retained H le_rfl
  have valueM : a.2∈values X := List.mem_map_of_mem (List.mem_reverse.2 M)
  have F : values X=(values B).filter (fun b => decide (b≤a.2)) := filter_values _ sorted
  rw [F,List.mem_filter] at valueM
  have keep : (virtualAt g (origin j B)).filter (fun b => decide (b≤a.2))=virtualAt g (origin j B) := by
    apply List.filter_eq_self.2
    intro x hx
    rw [src] at ordered
    exact decide_eq_true ((List.pairwise_append.1 ordered).2.2 _ hx _ valueM.1).le
  have nn := List.ne_nil_of_mem M
  obtain ⟨z,E⟩ : ∃ z, X.getLast?=some z := ⟨_,List.getLast?_eq_some_getLast nn⟩
  have O : origin a.1.1 X=origin j B := by simp [origin,E,prune_retained_last a.2 B E]
  rw [src,List.filter_append,keep,← F,mark_ref_view N H,K.symm,O]

theorem singleton_frame_mark_refs {a : Event} {C : Block} (p : Grid) (u : O) (s : State C)
    (endU : tEnd u=s.x) (nz : u ≠ 0) (G : Good (p++[[u]]))
    (base : (unit (p++[[u]]) (p.length+1)).value=s.stack.base)
    (below : s.stack.base ≤ s.x) (align : s.stack.fullRefs=rs (p++[[u]]) (p.length+1) 0)
    (H : CriticalFrame a (.singleton C p u s endU nz G base below align)) :
    markRefs (p++[[u]]) a=s.stack.fullRefs.filter (fun b => decide (b≤a.2)) := by
  let g := p++[[u]]
  let B := prune (tEnd u) (compress (historyAt 0 g))
  have E : historyAt 0 g=historyAt 0 p := by simp [g,historyAt_append,historyAt,rowEvents]
  have H' : Dominant a.2 s.stack s.x := H.2
  have raw := (actual_refs_origin g G.nu p.length (by simp [g])).1
  have eq : prune (headArg g p.length) (compress (beforeHistory g p.length))=B := by
    rw [head_last,hist_prefix]
    unfold B
    rw [E]
    rfl
  rw [eq] at raw
  refine exact_mark_filter G.nu H.1 (fullrefs_order s.legal) p.length B ?_ (align.trans raw) ?_
  · unfold B
    rw [prune_eq_filter _ (compress_sorted _)]
    exact (compress_sorted _).sublist (List.filter_sublist ..)
  · change prune a.2 (prune (tEnd u) (compress (historyAt 0 g)))=_
    exact prunes_compose (H'.2.2.1.trans_eq endU.symm) _

theorem wide_frame_mark_refs {a : Event} {C : Block} (p : Grid) (pre : List O) (u : O) (s : State C)
    (endU : tEnd u=s.x) (e : IsEps s.x) (up : s.stack.base < s.x)
    (G : Good (p++[pre++[u,s.enter.μ]]))
    (align : s.enter.fullRefs=rs (p++[pre++[u,s.enter.μ]]) (p.length+1) (pre.length+1))
    (H : CriticalFrame a (.maximalMu C p pre u s endU e up G align)) :
    markRefs (p++[pre++[u,s.enter.μ]]) a=s.enter.fullRefs.filter (fun b => decide (b≤a.2)) := by
  let g := p++[pre++[u,s.enter.μ]]
  let j := pre.length+1
  let B := compress (historyAt 0 g)
  have raw := (actual_refs_origin g G.nu p.length (by simp [g])).2 j (by simp [j])
    (by simp [g,j,rowAt])
  dsimp only at raw
  have rr : partialHistory g p.length (j-1)=historyAt 0 g :=
    full_old_history p (pre++[u,s.enter.μ]) j (by simp [j,Nat.add_assoc])
  rw [rr] at raw
  exact exact_mark_filter G.nu H.1 (fullrefs_order (s.enter_legal e up)) p.length B (compress_sorted _) (align.trans raw) rfl

#print axioms singleton_frame_mark_refs
#print axioms wide_frame_mark_refs
end
end LogicUnity.CrossRepo.Wilken2021W176CriticalReferenceRecovery
