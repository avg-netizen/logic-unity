import LogicUnity.CrossRepo.DotRankMovingHeaderNativePairTable
import LogicUnity.CrossRepo.DotRankMovingHeaderRoute

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawCompletionPrefix
open LogicUnity.Lanes.AstraA

variable {l:Site} {L:List ℕ} {V S Z:Pat}

/-- The omitted suffix of a native name list is not guessed: the
actual rooted predecessor edges give its entire reversed route.
This handles every number of extra receiver marks simultaneously. -/
theorem dot_rooted_route (w:rooted L.length l L S) (pin:V.length+1=l.c)
    (pr:V++S<+:Z) (k:ℕ) (hk:k≤L.length) :
    PredRoute Z (L.headD l.c) ((stageNames l L).drop (k+2)).reverse
      ((stageNames l L).getD (k+1) 0) := by
  induction L generalizing S k with
  | nil =>
    have kk:k=0:=by simp at hk;exact hk
    subst k
    change PredRoute Z l.c [] l.b
    exact dot_rooted_base_pred w pin pr
  | cons a L ih =>
    by_cases full:k=(a::L).length
    · subst k
      rw [List.drop_of_length_le (by rw [stageNames_len]),List.reverse_nil]
      exact dot_rooted_base_pred w pin pr
    · have h:k≤L.length:=by simp at hk full;omega
      obtain ⟨P,pre,root⟩:=rooted_drop_newer [a] w
      have route:=ih root ((List.prefix_append_right_inj V).mpr pre |>.trans pr) k h
      have edge:predecessor Z a=L.headD l.c:=(rooted_edges w pin pr).1
      rw [stageNames_push,List.drop_append_of_le_length (by rw [stageNames_len];omega),
        List.reverse_append,List.reverse_singleton,List.singleton_append,
        List.getD_append _ _ _ _ (by rw [stageNames_len];omega)]
      exact ⟨edge,route⟩

/-- Split the rooted name list at the old donor arity. The route is
the whole omitted suffix, and the first part always contains the
actual mapped lower cut. -/
theorem dot_rooted_route_split (w:rooted L.length l L S) (pin:V.length+1=l.c)
    (pr:V++S<+:Z) (k:ℕ) (hk:k≤L.length) :
    let A:=(stageNames l L).take (k+2)
    let T:=(stageNames l L).drop (k+2)
    A.length=k+2 ∧ A++T=stageNames l L ∧
      PredRoute Z (L.headD l.c) T.reverse (A.getD (k+1) 0) ∧
      (∀ u∈T,A.getD (k+1) 0<u) := by
  intro A T
  have len:(stageNames l L).length=L.length+2:=stageNames_len _ _
  have al:A.length=k+2:=by simp [A,List.length_take,Nat.min_eq_left (by omega:k+2≤(stageNames l L).length)]
  have eq:A++T=stageNames l L:=List.take_append_drop ..
  have last:A.getD (k+1) 0=(stageNames l L).getD (k+1) 0:=by
    rw [←eq,List.getD_append _ _ _ _ (by omega)]
  refine ⟨al,eq,by rw [last];exact dot_rooted_route w pin pr k hk,?_⟩
  intro a ma
  have strict:(stageNames l L).Pairwise (·<·):=by
    -- The named stack is strictly decreasing; reverse the chain.
    have oo:=l.ord
    have ord: L.reverse.Pairwise (·<·):=by
      apply List.pairwise_reverse.mpr
      exact (rooted_order w).2.1
    have whole:(columnNames l L).Pairwise (·<·):=by
      unfold columnNames
      apply List.pairwise_append.mpr
      refine ⟨by simp;omega,ord,?_⟩
      intro x mx y my
      have yy:= (rooted_order w).2.2 y (List.mem_reverse.mp my)
      simp at mx
      rcases mx with rfl|rfl|rfl <;> omega
    rw [dot_column_split] at whole
    exact (List.pairwise_append.mp whole).1
  rw [←eq] at strict
  have member:A.getD (k+1) 0∈A:=by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem ..
  exact (List.pairwise_append.mp strict).2.2 _ member _ ma

#print axioms dot_rooted_route
#print axioms dot_rooted_route_split
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
