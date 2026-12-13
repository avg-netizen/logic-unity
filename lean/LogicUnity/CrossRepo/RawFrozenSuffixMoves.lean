import LogicUnity.CrossRepo.RawFrozenSuffixCompletion

/-! The descending completion schedule over an active suffix
is translated as a whole. Its stable prefix passes are inert
even after every insertion in the suffix. -/
namespace LogicUnity.CrossRepo.RawFrozenSuffixCopy
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableFrontier
open RawCallOrder RawLiteralReach RawAffineTransient

def schedule (P : Pat) : List ℕ :=
  (List.range P.length).reverse.filter (fun k=>suitable (P.getD k ([],0)).1)

def finish (P : Pat) (is : List ℕ) : Pat :=
  is.foldl (fun X k=>fullcomp X (k+1)) P

theorem schedule_inflated (U D : Pat) (d : ℕ) :
    schedule (U++Lift d D)=(schedule D).map (U.length+·)++schedule U := by
  unfold schedule
  have sz : (U++Lift d D).length=U.length+D.length := by simp [Lift]
  rw [sz,List.range_add,List.reverse_append,←List.map_reverse,List.filter_append,List.filter_map]
  congr 1
  · congr 1
    apply List.filter_congr
    intro k mem
    have hk := List.mem_range.mp (List.mem_reverse.mp mem)
    have hf : k<(Lift d D).length := by simpa only [Lift,List.length_map] using hk
    simp only [Function.comp_apply,List.getD_append_right _ _ _ _ (Nat.le_add_right ..),
      Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem _ _ hf,List.getD_eq_getElem _ _ hk]
    simp only [Lift,List.getElem_map,suitable,mapRow,List.length_map]
  · apply List.filter_congr
    intro k mem
    exact congrArg (fun t : Row×ℕ=>suitable t.1)
      (List.getD_append _ _ _ _ (List.mem_range.mp (List.mem_reverse.mp mem)))

private theorem schedule_at_base (D : Pat) :
    schedule (base++D)=(schedule D).map (2+·) := by
  have e := schedule_inflated base D 0
  have a : base++Lift 0 D=base++D := by simpa [inflate,show base.length=2 from rfl] using inflate_base D
  simpa only [a,show schedule base=[] by decide,List.append_nil,show base.length=2 from rfl] using e

theorem schedule_desc (D : Pat) : List.Pairwise (·>·) (schedule D) :=
  List.Pairwise.sublist (List.filter_sublist ..) List.pairwise_lt_range.reverse

theorem schedule_hit {D : Pat} {k : ℕ} (m : k∈schedule D) :
    ∃ hk : k<D.length,suitable D[k].1=true := by
  have mem := List.mem_filter.mp m
  have hk := List.mem_range.mp (List.mem_reverse.mp mem.1)
  exact ⟨hk,by simpa only [List.getD_eq_getElem _ _ hk] using mem.2⟩

theorem finish_before_cut {U D : Pat} (s : Stable U) {is : List ℕ}
    (ready : ∀ k∈is,∃ hk : k<U.length,suitable U[k].1=true) :
    finish (U++D) is=U++D := by
  induction is with
  | nil => rfl
  | cons k is ih =>
    obtain ⟨hk,h⟩ := ready k (List.mem_cons_self ..)
    have here : (U++D)[k]?=some U[k] := by
      rw [List.getElem?_append_left hk,List.getElem?_eq_getElem hk]
    have no : inserted (U++D) (gapLo U[k]) (gapHi U[k])=[] :=
      s D U[k] (List.getElem_mem _) h
    unfold finish
    rw [List.foldl_cons,insertion_empty here no]
    exact ih fun k m=>ready k (List.mem_cons_of_mem _ m)

theorem finish_at_cut {U D : Pat} (u : Valid U) (v : Valid (base++D)) (iso : Isolated D)
    {is : List ℕ} (desc : List.Pairwise (·>·) is)
    (ready : ∀ k∈is,∃ hk : k<D.length,suitable D[k].1=true) :
    ∃ Y, finish (base++D) (is.map (2+·))=base++Y ∧
      finish (inflate U D) (is.map (U.length+·))=inflate U Y ∧ Isolated Y := by
  induction is generalizing D with
  | nil => exact ⟨D,rfl,rfl,iso⟩
  | cons k rest ih =>
    obtain ⟨hk,h⟩ := ready k (List.mem_cons_self ..)
    obtain ⟨Y,first,second,ii⟩ := completion_at_cut u v iso hk h
    have pos : k+2<(base++D).length := by simp [base];omega
    have su : suitable (base++D)[k+2].1=true := by
      rw [List.getElem_append_right (by change 2 ≤ k+2;omega)]
      simpa only [show k+2-base.length=k by simp [base]] using h
    have o := fullcomp_post v pos su
    rw [show k+2+1=k+3 by omega,first] at o
    have tail : ∀ j∈rest,∃ hj : j<Y.length,suitable Y[j].1=true := by
      intro j mj
      have before := (List.pairwise_cons.mp desc).1 j mj
      obtain ⟨jD,q⟩ := ready j (List.mem_cons_of_mem _ mj)
      have jY : j<Y.length := by simp only [List.length_append] at o;omega
      have jp : j+2<((base++D).take (k+2)).length := by
        simp only [List.length_take];omega
      have same := o.2.1.getElem jp
      rw [List.getElem_take,List.getElem_append_right (by change 2 ≤ j+2;omega),
        List.getElem_append_right (by change 2 ≤ j+2;omega)] at same
      refine ⟨jY,?_⟩
      have e : D[j]=Y[j] := by simpa only [show j+2-base.length=j by simp [base]] using same
      exact e ▸ q
    obtain ⟨Q,ra,rb,out⟩ := ih o.1 ii (List.pairwise_cons.mp desc).2 tail
    refine ⟨Q,?_,?_,out⟩
    · unfold finish at ra ⊢
      simpa only [List.map_cons,List.foldl_cons,show 2+k+1=k+3 by omega,first] using ra
    · unfold finish at rb ⊢
      simpa only [List.map_cons,List.foldl_cons,second] using rb

theorem finish_whole {U D : Pat} (u : Valid U) (s : Stable U)
    (v : Valid (base++D)) (iso : Isolated D) :
    ∃ Y,finish (base++D) (schedule (base++D))=base++Y ∧
      finish (inflate U D) (schedule (inflate U D))=inflate U Y ∧ Isolated Y := by
  obtain ⟨Y,a,b,out⟩ := finish_at_cut u v iso (schedule_desc D) (fun _=>schedule_hit)
  refine ⟨Y,by rwa [schedule_at_base],?_,out⟩
  have eq : schedule (inflate U D)=(schedule D).map (U.length+·)++schedule U :=
    schedule_inflated U D _
  rw [eq]
  unfold finish
  rw [List.foldl_append]
  change finish (finish (inflate U D) ((schedule D).map (U.length+·))) (schedule U)=_
  rw [b]
  exact finish_before_cut s (fun _=>schedule_hit)

theorem active_moves_at_cut {U D : Pat} {t : Row×ℕ} (u : Valid U) (s : Stable U)
    (v : Valid (base++D++[t])) (iso : Isolated D) (ht : Active t) :
    ∃ out : Option Pat, M (base++D++[t])=out.map (base++·) ∧
      M (inflate U (D++[t]))=out.map (inflate U) ∧ ∀ Y,out=some Y→Isolated Y := by
  have lo := active_cut (rowAt_last v) ht
  have c1 := copy_at_base v lo
  have c2 := (inflate_snoc U D t) ▸ copy_at_inflation u v lo
  cases e : copiedBody D t with
  | none =>
    rw [e] at c1 c2
    exact ⟨none,by simp only [M,c1,Option.map_none],by simp only [M,c2,Option.map_none],by simp⟩
  | some W =>
    rw [e] at c1 c2
    have vv : Valid (base++(D++W)) := by
      simpa only [List.append_assoc] using copied_valid v c1
    have ww := isolated_append iso (copiedBody_isolated v ht iso e)
    obtain ⟨Y,p,q,done⟩ := finish_whole u s vv ww
    refine ⟨some Y,?_,?_,fun Z eq=>Option.some.inj eq ▸ done⟩
    · unfold M
      rw [c1]
      simp only [Option.map_some]
      change some (finish (base++D++W) (schedule (base++D++W)))=some (base++Y)
      rw [List.append_assoc,p]
    · unfold M
      rw [c2]
      simp only [Option.map_some]
      change some (finish (inflate U (D++W)) (schedule (inflate U (D++W))))=some (inflate U Y)
      rw [q]

#print axioms active_moves_at_cut
end LogicUnity.CrossRepo.RawFrozenSuffixCopy
