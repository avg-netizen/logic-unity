import LogicUnity.CrossRepo.DotIClosureCorePredecessorImmediateRoof
import LogicUnity.CrossRepo.DotIClosurePositiveRepairProjection

/-! Finite entire-gap fan. The entire finite request supplies a
dictionary; all smaller request orders use its appropriate matched
subrows. Lower the fully completed row to the successor of its last
reply, then reconstruct the original suitable row by coinduction. -/
namespace LogicUnity.CrossRepo.DotIClosureCorePredecessor
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosurePositiveRepair DotIClosureTerminalGame
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {P D J:List (Ω×Ω)} {x y q r:Ω}

theorem paired_fst_pw (h:(pairedProper P []).Pairwise (· < ·)) :
    P.Pairwise (fun a b => a.1 < b.1) := by
  have k:(P.map Prod.fst).Pairwise (· < ·):=(List.pairwise_append.mp
    (show (P.map Prod.fst++P.map Prod.snd).Pairwise (· < ·) by simpa [pairedProper] using h)).1
  exact List.pairwise_map.mp k

theorem sublist_before_fst {j:ℕ} (h:D.Pairwise (fun a b => a.1 < b.1))
    (sub:J.Sublist D) (hj:j < D.length) (before:∀ t∈J,t.1 < D[j].1) :
    J.Sublist (D.take j) := by
  classical
  let pred (t:Ω×Ω):Bool:=decide (t.1 < D[j].1)
  have Jf:J.filter pred=J:=List.filter_eq_self.mpr fun t ht => (by simp [pred,before _ ht])
  have pre:(D.take j).filter pred=D.take j:=by
    apply List.filter_eq_self.mpr
    intro t ht
    obtain ⟨i,hi,E⟩:=List.mem_iff_getElem.mp ht
    have ij:i < j:=by simp at hi;omega
    have id:i < D.length:=by omega
    have et:(D.take j)[i]'hi=D[i]'id:=List.getElem_take
    have tt:D[i].1 < D[j].1:=(List.pairwise_iff_getElem.mp h) i j id hj ij
    rw [←E,et];simp [pred,tt]
  have post:(D.drop j).filter pred=[]:=by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    obtain ⟨mem,pr⟩:=List.mem_filter.mp ht
    obtain ⟨i,hi,E⟩:=List.mem_iff_getElem.mp mem
    have id:j+i < D.length:=by simp at hi;omega
    have et:(D.drop j)[i]'hi=D[j+i]'id:=List.getElem_drop
    have tt:D[j].1≤D[j+i].1:=by
      by_cases e:i=0
      · subst i;simp
      · exact ((List.pairwise_iff_getElem.mp h) j (j+i) hj id (by omega)).le
    rw [←E,et] at pr
    simpa [pred,not_lt.mpr tt] using pr
  have Df:D.filter pred=D.take j:=by
    conv_lhs  =>  rw [←List.take_append_drop j D,List.filter_append,pre,post,List.append_nil]
  have s:=sub.filter pred
  rwa [Jf,Df] at s

theorem pairedProper_last (pn:P≠[]) :
    (pairedProper P []).getLast?=some (P.getLast pn).2 := by
  rw [pairedProper,List.append_nil,List.getLast?_append]
  have ne:(P.map Prod.snd)≠[]:=by simpa using pn
  have e:(P.map Prod.snd).getLast?=some (P.getLast pn).2:=by
    rw [List.getLast?_eq_some_getLast ne,List.getLast_map]
  rw [e];rfl

theorem gap_subset_base (h:PairGap (P++J) x r) (rq:r≤q) : PairGap P x q :=
  ⟨fun v hv => h.1 _ (List.mem_append_left _ hv),
    fun v hv => h.2.1 _ (List.mem_append_left _ hv),h.2.2.trans_le rq⟩

/-- A single exhaustive finite fan, with the actual intermediate
facts for every prefix of its replies. This is stronger than a
pointwise set of independent answers. -/
structure ExhaustiveFan (P D:List (Ω×Ω)) (q:Ω) : Prop where
  nonempty : D≠[]
  full : Fact (pairedProper (P++D) []++[q]) (P++D).length
  covers : ∀ x,PairGap P x q → ∃ v∈D,v.1=x
  prefixes : ∀ j (hj:j < D.length),
    Fact (pairedProper (P++D.take j) [D[j].1]++[D[j].2]) ((P++D.take j).length+1)

include reg in
theorem exhaustive_fan_minimum (L:3≤P.length) (fan:ExhaustiveFan P D q) :
    let r:=stepUp reg (D.getLast fan.nonempty).2
    Fact (pairedProper P []++[r]) P.length := by
  classical
  intro r
  have pn:P≠[]:=by intro E;simp [E] at L
  have pdn:P++D≠[]:=by simp [pn]
  let v:=D.getLast fan.nonempty
  have eqV:(P++D).getLast pdn=v:=by simp [v,fan.nonempty,List.getLast_append]
  have lastFull:(pairedProper (P++D) []).getLast?=some v.2:=by rw [pairedProper_last pdn,eqV]
  have vq:v.2 < q:=before_last fan.full _ (List.mem_of_getLast? lastFull)
  have rq:r≤q:=le_of_not_gt (fun H => (cov_step reg _).2 vq H)
  have lenFull:(P++D).length+1≤(pairedProper (P++D) []).length:=by rw [paired_empty_length];simp;omega
  have noReq:∀ us,¬ReqAt (pairedProper (P++D) []++[r]) (P++D).length us:=by
    intro us req
    obtain ⟨x,hx⟩:=List.exists_mem_of_ne_nil us req.1
    have single:ReqAt (pairedProper (P++D) []++[r]) (P++D).length [x]:=
      ⟨by simp,by simp,fun u h => by rw [List.mem_singleton.mp h];exact req.2.2 x hx⟩
    have g:=paired_req_iff.mp single
    obtain ⟨t,ht,eq⟩:=fan.covers x (gap_subset_base g rq)
    exact (g.1 t (List.mem_append_right _ ht)).ne eq
  have full:Fact (pairedProper (P++D) []++[r]) (P++D).length:=
    (immediate_roof_iff reg fan.full lenFull lastFull).mpr (.inr noReq)
  have pwFull:(pairedProper (P++D) []).Pairwise (· < ·):=(List.pairwise_append.mp (fact_shape full).1).1
  have pwD:D.Pairwise (fun a b => a.1 < b.1):=(List.pairwise_append.mp (paired_fst_pw pwFull)).2.1
  let Family : List Ω → ℕ → Prop:=fun V m => ∃ J:List (Ω×Ω),J.Sublist D∧V=pairedProper (P++J) []∧m=(P++J).length
  apply single_coinduct (P:=Family) ?_ ?_ ⟨[],List.nil_sublist _,by simp,by simp⟩
  · intro V m H suit x req
    obtain ⟨J,sub,rfl,rfl⟩:=H
    have gap:=paired_req_iff.mp req
    obtain ⟨t,ht,eq⟩:=fan.covers x (gap_subset_base gap rq)
    obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp ht
    have before:∀ w∈J,w.1<D[j].1:=fun w hw => eq.symm ▸ gap.1 _ (List.mem_append_right _ hw)
    have short:=sublist_before_fst pwD sub hj before
    have rowSub:(P++J).Sublist (P++D.take j):=(List.Sublist.refl P).append short
    have Lj:3≤(P++J).length:=by simp;omega
    have head:(P++J).head?=(P++D.take j).head?:=by
      obtain ⟨w,R,rfl⟩:=List.exists_cons_of_ne_nil pn
      rfl
    let y:=D[j].2
    have ev:=even_matched_projection rowSub Lj head (fan.prefixes j hj)
    rw [eq] at ev
    have low:∀ z∈pairedProper (P++J) [],z < y:=by
      intro z hz
      have mem:z∈pairedProper (P++J) [x]:=by
        simp only [pairedProper,List.append_nil,List.mem_append] at hz ⊢
        tauto
      exact before_last ev _ mem
    have yr:y < r:=by
      have mem:y∈pairedProper (P++D) []:=by
        apply List.mem_append_right
        exact List.mem_map_of_mem (List.mem_append_right _ (List.getElem_mem hj))
      exact before_last full _ mem
    have A:Answer (BelowR Fact r) (pairedProper (P++J) []++[r]) (P++J).length [x] [y]:=
      (answer_one_iff (paired_empty_length (P:=P++J))).mpr
        ⟨low,yr,by rw [paired_intermediate];exact ev⟩
    refine ⟨y,A,J++[D[j]],?_ ,?_,?_⟩
    · -- The selected replies are an initial-order sublist of the full dictionary.
      have e:D.take (j+1)=D.take j++[D[j]]:=List.take_succ_eq_append_getElem hj
      exact (short.append (List.Sublist.refl _)).trans (by rw [←e];exact List.take_sublist _ _)
    · rw [←List.append_assoc,←paired_extend]
      simp [eq,y]
    · simp;omega
  · intro V m H
    obtain ⟨J,sub,rfl,rfl⟩:=H
    have rowSub:(P++J).Sublist (P++D):=(List.Sublist.refl P).append sub
    have head:(P++J).head?=(P++D).head?:=by
      obtain ⟨w,R,rfl⟩:=List.exists_cons_of_ne_nil pn
      rfl
    have hQn:P++J≠[]:=by simp [pn]
    let w:Ω×Ω:=(P++J).head hQn
    have hQ:(P++J).head?=some w:=List.head?_eq_some_head hQn
    have hP:(P++D).head?=some w:=head.symm.trans hQ
    have pwQ:(pairedProper (P++J) []).Pairwise (· < ·):=pwFull.sublist (paired_sublist (M:=[]) rowSub)
    have B:=(fact_unfold (c:=r) (by simp) full).1
    have reflP:Refl (BelowR Fact r) (pairedProper (P++D) []) r ((P++D).length+([ ]:List Ω).length):=by simpa using B.2.1
    have R: PRefl w.1 r (P++D):=(prefl_iff (paired_head (M:=[]) hP) pwFull).mpr reflP
    have rr:=(prefl_iff (paired_head (M:=[]) hQ) pwQ).mp (R.sublist rowSub)
    refine ⟨⟨B.1.1.sublist ((paired_sublist (M:=[]) rowSub).append (List.Sublist.refl [r])),
      by simp;omega,by simp [paired_empty_length];omega⟩,by simpa using rr,?_⟩
    intro e ln
    simp [paired_empty_length] at ln
    omega

#print axioms exhaustive_fan_minimum
end LogicUnity.CrossRepo.DotIClosureCorePredecessor
