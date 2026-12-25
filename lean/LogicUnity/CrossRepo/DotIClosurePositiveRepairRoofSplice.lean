import LogicUnity.CrossRepo.DotIClosurePositiveRepairMarkerRigid

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
local notation "S" => stageOneI reg
variable {p q r a b x y z d c:Ω}
variable {l n k:ℕ} {W V:List Ω} {F G:Finset Ω} {f g:Ω→Ω}


/-- A guard for an ACTUAL finite roof, independent of whether
its head has finite or unbounded global width. -/
def RoofSpliceGuard (reg:Reg Ω) (b p y q:Ω) (G:Finset Ω):Prop :=
  ∃ k,q=run reg y (k+1)∧(∀ j≤k+1,run reg y j∈G)∧
    ∀ f,PosCopy b G f→∀ j≤k,LeftOffset reg p j→f (run reg p j)=run reg p j

theorem RoofSpliceGuard.mono (K:RoofSpliceGuard reg b p y q F) (sub:F⊆G):
    RoofSpliceGuard reg b p y q G:=by
  obtain ⟨k,E,H,L⟩:=K
  exact ⟨k,E,fun j hj=>sub (H _ hj),fun f Q=>L f (posCopy_mono_subset Q sub)⟩

theorem roof_splice_guard (pb:p<b) (eq:q=run reg y (k+1)):
    ∃ G:Finset Ω,RoofSpliceGuard reg b p y q G := by
  classical
  obtain ⟨H,L⟩:=finite_roof_left_rigid reg (k:=k) pb
  let G:=H∪(Finset.range (k+2)).image (run reg y)
  refine ⟨G,k,eq,fun j jk=>Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))),?_⟩
  intro f Q
  exact L f (posCopy_mono_subset Q Finset.subset_union_left)

def RoofSpliceHull (reg:Reg Ω) (b:Ω) (F G:Finset Ω):Prop :=
  ∀ p y q, p∈F→y∈F→q∈F→p<b→(∃ k,q=run reg y (k+1))→RoofSpliceGuard reg b p y q G

/-- Enumerate only triples of original support points, not
the much larger collection of actual rows. -/
theorem roof_splice_hull : ∃ G:Finset Ω,F⊆G∧RoofSpliceHull reg b F G := by
  classical
  let A:=F ×ˢ F ×ˢ F
  have one (i:A):∃ G:Finset Ω, i.val.1<b→
      (∃ k,i.val.2.2=run reg i.val.2.1 (k+1))→
        RoofSpliceGuard reg b i.val.1 i.val.2.1 i.val.2.2 G := by
    by_cases E:i.val.1<b∧∃ k,i.val.2.2=run reg i.val.2.1 (k+1)
    · obtain ⟨pb,k,K⟩:=E
      obtain ⟨G,H⟩:=roof_splice_guard reg pb K
      exact ⟨G,fun _ _=>H⟩
    exact ⟨∅,fun P J=>(E ⟨P,J⟩).elim⟩
  choose H spec using one
  let G:=F∪A.attach.biUnion H
  refine ⟨G,Finset.subset_union_left,?_⟩
  intro p y q hp hy hq pb E
  let i:A:=⟨(p,y,q),by simp [A,hp,hy,hq]⟩
  exact (spec i pb E).mono reg
    (fun t ht=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_attach _ _,ht⟩))

/-- An old-core loss cannot have a finite roof over its own
pivot, even when that core has unbounded global width.
Hence the actual offending pivot is Wide, not just a
sequence of different finite-width pivots. -/
theorem finite_roof_loss_impossible (Q:PosCopy b G f)
    (subFG:F⊆G) (H:∀ t∈F,c≤t→c≤f t)
    (guard:RoofSpliceHull reg b F G)
    (split:SplitRow F b c (W++[q]) l)
    (head:W.head?=some p) (pb:p<b)
    (cq:c≤q) (notG:c∉G)
    (L:PositiveLoss c (W++[q]) l f)
    (finite:∃ k,q=run reg (W[l]'(by have :=split.len;simp at this;omega)) (k+1)) : False := by
  classical
  have T:=L.1
  have len:l+1≤W.length:=by have :=split.len;simp at this;omega
  let y:=W[l]'(by omega)
  have pF:p∈F:=split.mem _ (List.mem_append_left _ (List.mem_of_head? head))
  have yF:y∈F:=split.mem _ (List.mem_append_left _ (List.getElem_mem _))
  have qF:q∈F:=split.mem _ (by simp)
  obtain ⟨k,eq,block,fix⟩:=guard _ _ _ pF yF qF pb finite
  have yc:c≤y:=le_of_not_gt fun Y=>by
    obtain ⟨i,il,E⟩:=run_index Y (cq.trans_eq eq)
    exact notG (E ▸ block _ (by omega))
  let h:=spliceAt c id f
  have Q':PosCopy b F f:=posCopy_mono_subset Q subFG
  have fT:Fact (W.map f++[f q]) l:=by simpa using Q'.2.2 _ _ split.mem T
  have shape:ShapedFacts.Shape ((W.map h)++[h q]) l:=by
    rw [←List.map_singleton,←List.map_append]
    exact (shape_map_iff_of_strictMonoOn (positive_splice_mono Q' H) split.mem).mp (fact_shape T)
  have roof:f q=h q:=(if_neg cq.not_gt).symm
  have hf:(W++[q]).head?=some p:=by
    obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp head
    rw [e];simp
  have hp:(W++[q])[0]'(by simp <;> omega)=p:=by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp <;> omega),Option.some.injEq] at hf
    exact hf
  have hy:(W++[q])[l]'(by simp <;> omega)=y:=by apply List.getElem_append_left
  have A:=aligned (reg:=reg) T (show (W++[q]).getLast?=some q by simp)
    (by simp <;> omega) (by rw [hy,eq])
  rw [hp,hy] at A
  have LL (i:ℕ) (hi:i+l<W.length):f W[i]=h W[i]:=by
    have X:(W++[q]).dropLast[i]?=some W[i]:=by
      rw [List.dropLast_concat,List.getElem?_eq_getElem (by omega)]
    have Y:(W++[q]).dropLast[i+l]?=some W[i+l]:=by
      rw [List.dropLast_concat,List.getElem?_eq_getElem hi]
    obtain ⟨j,jk,E,_⟩:=A _ _ _ X Y
    have J:LeftOffset reg p j:=
      ⟨W++[q],l,i,by simp;omega,T,hf,by rw [List.getElem_append_left (by omega:i<W.length),E]⟩
    have K:f W[i]=W[i]:=by rw [E];exact fix f Q _ jk J
    by_cases h':W[i]<c
    · exact K.trans (if_pos h').symm
    exact (if_neg h').symm
  have RR (i:ℕ) (hi:i+l<W.length):f W[i+l]=h W[i+l]:=by
    have le:y≤W[i+l]:=low_of_at (List.pairwise_append.mp (fact_shape T).1).1 hi (by omega) le_rfl
    exact (if_neg (yc.trans le).not_gt).symm
  exact L.2 (by simpa using fact_same_paired_coordinates fT shape len roof LL RR)

#print axioms roof_splice_guard
#print axioms roof_splice_hull
#print axioms finite_roof_loss_impossible
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
