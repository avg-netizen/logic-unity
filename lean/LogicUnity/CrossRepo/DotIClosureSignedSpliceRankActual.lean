
import LogicUnity.CrossRepo.DotIClosureSignedSpliceRankCount
import LogicUnity.CrossRepo.DotIClosureSignedSpliceCountSource

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open Filter Ordinal
open scoped Ordinal
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {a b c q : Ω} {F : Finset Ω} {U : Ultrafilter (Ω→Ω)}
variable {K : Ordinal.{u}}

/-- The actual splice image of every fixed source row is within the
signed stage eventually. A single countable bound therefore
bounds ALL its eventual negative ranks, independent of the source
roof or arity. -/
theorem imageCost_stage_bound (v : SignedLimit b S U) (cs : c<S)
    (Kbound : ∀ q<S,∀ W : List Ω,(∀ z∈W,z<S)→∀ l,badCost q W l<K)
    (P : RowState Ω) :
    ∀ᶠ f in U.toFilter,imageCost c q P f<K := by
  classical
  refine (v (insert q P.1.toFinset)).mono ?_
  intro f J
  have hi (z) (hz : z∈insert q P.1.toFinset) : spliceAt c id f z<S := by
    unfold spliceAt
    split
    next h=>exact h.trans cs
    next _=>exact J.2 _ hz
  exact Kbound _ (hi _ (Finset.mem_insert_self _ _)) _
    (by intro z hz;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
        exact hi _ (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx))) _

def CountableRankResidual (reg : Reg Ω) (c q : Ω) (U : Ultrafilter (Ω→Ω)) (W : List Ω) (l : ℕ) : Prop :=
  ∃ P : ℕ→RowState Ω,P 0=(W,l) ∧
    (∀ i,RankAdvance c q U (P i) (P (i+1))) ∧
    ∃ N r,r<(ω₁ : Ordinal.{u}) ∧ 0<r ∧ (∀ p,¬p⋖r) ∧
      ∀ n,N≤n→evBound U (imageCost c q (P n))=r ∧
        (∀ᶠ f in U.toFilter,imageCost c q (P n) f<r) ∧
        ∀ p<r,∀ᶠ f in U.toFilter,p < imageCost c q (P n) f

/-- Complete present structural residual for an actual failed
signed splice. It has a COUNTABLE least source roof and exact
eventual lower signed supports. The gain is a finite native cut
trace. The loss has either a finite native input/request cut
trace, or an infinite stable source trace with descent in actual
image negative ORDINAL ranks and one common countable limit rank.
No asserted contradiction at that limit. -/
theorem actual_countable_ranked_alternative (u : BlockSplit reg b c U)
    (v : SignedLimit b S U) (ab : a≤b) (N : DeniedStep reg a b F) :
    ∃ q,c≤q ∧ (Set.Iio q).Countable ∧ EvExact c q U ∧
      ((∃ W l,¬Fact (W++[q]) l ∧ EvCutPath c q U W l) ∨
       ∃ W l,EvLoss c q U W l ∧
        ((∃ P,LossReach c q U (W,l) P ∧ LossStop c q U P.1 P.2) ∨
         CountableRankResidual reg c q U W l)) := by
  classical
  obtain ⟨q,cq,small,Q,E⟩:=actual_countable_least_defect reg u v ab N
  obtain ⟨W,l,J⟩:=Q
  refine ⟨q,cq,small,E,?_⟩
  by_cases T : Fact (W++[q]) l
  · right
    have L : EvLoss c q U W l :=
      ⟨T,J.mono (fun f N V=>N ⟨fun _=>by simpa using V,fun _=>T⟩)⟩
    refine ⟨W,l,L,?_⟩
    have aq := ab.trans_lt (u.lt.trans_le cq)
    rcases ranked_loss_alternative reg u v E aq small L with P|⟨P,st,step,n,r,pos,lim,K⟩
    · exact .inl P
    right
    obtain ⟨B,Bsmall,Bbound⟩:=stage_rank_bound reg
    have rB := (K n le_rfl).1.symm.trans_le (evBound_le
      ((imageCost_stage_bound reg v u.internal Bbound (P n)).mono fun _ j=>j.le))
    exact ⟨P,st,step,n,r,rB.trans_lt Bsmall,pos,lim,K⟩
  left
  have V : ∀ᶠ f in U.toFilter,Fact (W.map (spliceAt c id f)++[spliceAt c id f q]) l :=
    J.mono fun f C=>Classical.byContradiction (fun N=>C
      ⟨fun T'=>(T T').elim,fun Q=>(N (by simpa using Q)).elim⟩)
  exact ⟨W,l,T,eventual_gain_cut_path reg u v E T V⟩

#print axioms imageCost_stage_bound
#print axioms actual_countable_ranked_alternative
end LogicUnity.CrossRepo.DotIClosureSignedSplice
