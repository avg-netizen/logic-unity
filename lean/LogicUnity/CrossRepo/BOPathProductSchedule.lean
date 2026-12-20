import LogicUnity.CrossRepo.BOPathProductCompletion

/-!
# The entire descending completion schedule

The preservation proof follows the descending schedule in
RawFrozenSuffixMoves. The protected leaf has its own schedule.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {pivot : ℕ}
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


theorem schedule_lift (U D : Pat) (d : ℕ) :
    schedule (U++relabel pivot d D)=(schedule D).map (U.length+·)++schedule U := by
  unfold schedule
  have sz : (U++relabel pivot d D).length=U.length+D.length := by simp [relabel]
  rw [sz,List.range_add,List.reverse_append,←List.map_reverse,List.filter_append,List.filter_map]
  congr 1
  · congr 1
    apply List.filter_congr
    intro k mem
    have hk := List.mem_range.mp (List.mem_reverse.mp mem)
    have hf : k<(relabel pivot d D).length := by simpa only [relabel,List.length_map] using hk
    simp only [Function.comp_apply,List.getD_append_right _ _ _ _ (Nat.le_add_right ..),
      Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem _ _ hf,List.getD_eq_getElem _ _ hk]
    simp only [relabel,List.getElem_map,suitable,mapRow,List.length_map]
  · apply List.filter_congr
    intro k mem
    exact congrArg (fun t : Row×ℕ=>suitable t.1)
      (List.getD_append _ _ _ _ (List.mem_range.mp (List.mem_reverse.mp mem)))

theorem finish_at_cut {U D : Pat} (v : Valid (stem++D)) (iso : Linked D)
    {is : List ℕ} (desc : List.Pairwise (·>·) is)
    (ready : ∀ k∈is,∃ hk : k<D.length,suitable D[k].1=true) :
    ∃ Y, finish (stem++D) (is.map (3+·))=stem++Y ∧
      finish (lay pivot U D) (is.map ((stem++U).length+·))=lay pivot U Y ∧ Linked Y := by
  induction is generalizing D with
  | nil => exact ⟨D,rfl,rfl,iso⟩
  | cons k rest ih =>
    obtain ⟨hk,h⟩ := ready k (List.mem_cons_self ..)
    obtain ⟨Y,first,second,ii⟩ := completion_at_cut (pivot:=pivot) (U:=U) v iso hk h
    have pos : k+3<(stem++D).length := by simp;omega
    have su : suitable (stem++D)[k+3].1=true := by
      rw [List.getElem_append_right (by change 3 ≤ k+3;omega)]
      simpa only [show k+3-stem.length=k by simp] using h
    have o := fullcomp_post v pos su
    rw [show k+3+1=k+4 by omega,first] at o
    have tail : ∀ j∈rest,∃ hj : j<Y.length,suitable Y[j].1=true := by
      intro j mj
      have before := (List.pairwise_cons.mp desc).1 j mj
      obtain ⟨jD,q⟩ := ready j (List.mem_cons_of_mem _ mj)
      have jY : j<Y.length := by simp only [List.length_append] at o;omega
      have jp : j+3<((stem++D).take (k+3)).length := by
        simp only [List.length_take];omega
      have same := o.2.1.getElem jp
      rw [List.getElem_take,List.getElem_append_right (by change 3 ≤ j+3;omega),
        List.getElem_append_right (by change 3 ≤ j+3;omega)] at same
      refine ⟨jY,?_⟩
      have e : D[j]=Y[j] := by simpa only [show j+3-stem.length=j by simp] using same
      exact e ▸ q
    obtain ⟨Q,ra,rb,out⟩ := ih o.1 ii (List.pairwise_cons.mp desc).2 tail
    refine ⟨Q,?_,?_,out⟩
    · unfold finish at ra ⊢
      simpa only [List.map_cons,List.foldl_cons,show 3+k+1=k+4 by omega,first] using ra
    · unfold finish at rb ⊢
      simpa only [List.map_cons,List.foldl_cons,second] using rb

theorem finish_whole (s : Stable (stem++U)) (v : Valid (stem++D)) (iso : Linked D) :
    ∃ Y,finish (stem++D) (schedule (stem++D))=stem++Y ∧
      finish (lay pivot U D) (schedule (lay pivot U D))=lay pivot U Y ∧ Linked Y := by
  obtain ⟨Y,a,b,out⟩ := finish_at_cut (pivot:=pivot) (U:=U) v iso (schedule_desc D) (fun _=>schedule_hit)
  refine ⟨Y,?_,?_,out⟩
  · have zero : jump pivot 0=id := by funext x; by_cases e : x=3 <;> simp [jump,e,sh]
    have idRow : mapRow id=id := by funext x;cases x;simp [mapRow]
    have eq : schedule (stem++D)=(schedule D).map (3+·)++schedule stem := by
      simpa [relabel,zero,idRow] using schedule_lift (pivot:=pivot) stem D 0
    rw [eq]
    unfold finish
    rw [List.foldl_append]
    change finish (finish (stem++D) ((schedule D).map (3+·))) (schedule stem)=_
    rw [a]
    exact finish_before_cut leaf_solid.st (fun _=>schedule_hit)
  · have eq : schedule (lay pivot U D)=(schedule D).map ((stem++U).length+·)++schedule (stem++U) :=
      schedule_lift (pivot:=pivot) (stem++U) D _
    rw [eq]
    unfold finish
    rw [List.foldl_append]
    change finish (finish (lay pivot U D) ((schedule D).map ((stem++U).length+·))) (schedule (stem++U))=_
    rw [b]
    exact finish_before_cut s (fun _=>schedule_hit)


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.schedule_lift
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.finish_at_cut
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.finish_whole


