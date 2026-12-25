import LogicUnity.CrossRepo.DotIClosurePositiveRepairFiniteLeftRigid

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

/-- Splice support only needs a guard for LEFT partners and
the original finite right block, not any preservation of
the images of its right offsets. It is unbounded in the
original source, as required for a genuine positive failure. -/
def SpliceBandGuard (reg:Reg Ω) (b p y q:Ω) (G:Finset Ω):Prop :=
  (∃ k,q=run reg y (k+1)∧∀ j≤k+1,run reg y j∈G)∧
  ∀ f,PosCopy b G f→∀ j,LeftOffset reg p j→f (run reg p j)=run reg p j

theorem SpliceBandGuard.mono (K:SpliceBandGuard reg b p y q F) (sub:F⊆G):
    SpliceBandGuard reg b p y q G:=by
  obtain ⟨⟨k,E,H⟩,L⟩:=K
  exact ⟨⟨k,E,fun j hj=>sub (H _ hj)⟩,fun f Q=>L f (posCopy_mono_subset Q sub)⟩

theorem splice_band_guard (cap:Cap reg n p) (pb:p<b) (T:Fact [p,y,q] 1):
    ∃ G:Finset Ω,SpliceBandGuard reg b p y q G := by
  classical
  obtain ⟨H,L⟩:=finite_cap_left_rigid reg cap pb
  obtain ⟨k,_,eq⟩:=run_index (triple_shape T).2 (cap.bound T)
  let G:=H∪(Finset.range (k+2)).image (run reg y)
  refine ⟨G,⟨k,eq.symm,fun j jk=>Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))⟩,?_⟩
  intro f Q
  exact L f (posCopy_mono_subset Q Finset.subset_union_left)

def FiniteSpliceHull (reg:Reg Ω) (b:Ω) (F G:Finset Ω):Prop :=
  ∀ (W:List Ω) (q p y:Ω) (l n:ℕ), (∀ t∈W++[q],t∈F)→
    Fact (W++[q]) l→l+1≤W.length→W.head?=some p→W[l]?=some y→
    p<b→Cap reg n p→SpliceBandGuard reg b p y q G

theorem finite_splice_hull : ∃ G:Finset Ω,F⊆G∧FiniteSpliceHull reg b F G := by
  classical
  let A:=((F.sort (·≤·)).sublists.toFinset ×ˢ F) ×ˢ Finset.range (F.card+1)
  have one (i:A):∃ G:Finset Ω,
      ∀ (p y:Ω) (n:ℕ),Fact (i.val.1.1++[i.val.1.2]) i.val.2 →
        i.val.2 + 1 ≤ (i.val.1.1).length → (i.val.1.1).head?=some p →
        (i.val.1.1)[i.val.2]?=some y → p<b → Cap reg n p →
        SpliceBandGuard reg b p y i.val.1.2 G := by
    let W:=i.val.1.1
    let q:=i.val.1.2
    let l:=i.val.2
    by_cases E:∃ p y n,Fact (W++[q]) l∧l+1≤W.length∧W.head?=some p∧W[l]?=some y∧
      p<b∧Cap reg n p
    · obtain ⟨p,y,n,T,L,hd,pin,pb,cap⟩:=E
      have yy:y=W[l]'(by omega):=Option.some.inj (pin.symm.trans (List.getElem?_eq_getElem (by omega)))
      have head':(W++[q])[0]'(by simp <;> omega)=p:=by
        have h:(W++[q]).head?=some p:=by
          obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
          rw [e];simp
        rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp <;> omega),Option.some.injEq] at h
        exact h
      have hy:(W++[q])[l]'(by simp <;> omega)=y:=by rw [yy];apply List.getElem_append_left
      have tr:Fact [p,y,q] 1:=by
        have K:=pivot_triple (c:=q) T (by simp <;> omega) (by simp)
        rwa [head',hy] at K
      obtain ⟨G,K⟩:=splice_band_guard reg cap pb tr
      refine ⟨G,?_⟩
      intro p' y' n' T' len' hd' pin' pb' cap'
      have P:p'=p:=Option.some.inj (hd'.symm.trans hd)
      have Y:y'=y:=Option.some.inj (pin'.symm.trans pin)
      exact P.symm ▸ Y.symm ▸ K
    · exact ⟨∅,fun p y n T L hd pin pb cap=>(E ⟨p,y,n,T,L,hd,pin,pb,cap⟩).elim⟩
  choose H spec using one
  let G:=F∪A.attach.biUnion H
  refine ⟨G,Finset.subset_union_left,?_⟩
  intro W q p y l n sub T len hd pin pb cap
  have Wsub:∀ t∈W,t∈F:=fun t ht=>sub _ (List.mem_append_left _ ht)
  have qF:q∈F:=sub _ (by simp)
  have pw:(W).Pairwise (·<·):=(List.pairwise_append.mp (fact_shape T).1).1
  have row:=sorted_test pw Wsub
  have sz:W.length≤F.card:=by
    have L:=(List.mem_sublists.mp (List.mem_toFinset.mp row)).length_le
    rwa [Finset.length_sort] at L
  have iA:((W,q),l)∈A:=Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨row,qF⟩,Finset.mem_range.mpr (by omega)⟩
  let i:A:=⟨((W,q),l),iA⟩
  exact (spec i p y n T len hd pin pb cap).mono reg
    (fun t ht=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_attach _ _,ht⟩))

/-- Finite-core loss impossible WITHOUT any crest bound on
the parameter: maximal actual left offsets force all
paired targets fixed. Avoid the augmented right block when
choosing the split. Works for a successor failed predecessor. -/
theorem finite_core_loss_rigid_impossible (Q:PosCopy b G f)
    (subFG:F⊆G) (H:∀ t∈F,c≤t→c≤f t)
    (guard:FiniteSpliceHull reg b F G)
    (split:SplitRow F b c (W++[q]) l)
    (head:W.head?=some p) (pb:p<b) (cap:Cap reg n p)
    (cq:c≤q) (notG:c∉G)
    (L:PositiveLoss c (W++[q]) l f) : False := by
  classical
  have T:=L.1
  have len:l+1≤W.length:=by have :=split.len;simp at this;omega
  let y:=W[l]'(by omega)
  obtain ⟨⟨k,eq,block⟩,fix⟩:=guard W q p y l n split.mem T len head
    (List.getElem?_eq_getElem (by omega)) pb cap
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
  have LL (i:ℕ) (hi:i+l<W.length):f W[i]=h W[i]:=by
    obtain ⟨j,_,E⟩:=finite_cap_left_offset reg cap T hf (i:=i) (by simp;omega)
    have J:LeftOffset reg p j:=⟨W++[q],l,i,by simp;omega,T,hf,E⟩
    have K:f W[i]=W[i]:=by
      have E':W[i]=run reg p j:=by simpa only [List.getElem_append_left (by omega:i<W.length)] using E
      rw [E'];exact fix f Q _ J
    by_cases h':W[i]<c
    · exact K.trans (if_pos h').symm
    exact (if_neg h').symm
  have RR (i:ℕ) (hi:i+l<W.length):f W[i+l]=h W[i+l]:=by
    have le:y≤W[i+l]:=low_of_at (List.pairwise_append.mp (fact_shape T).1).1 hi (by omega) le_rfl
    exact (if_neg (yc.trans le).not_gt).symm
  have K:=fact_same_paired_coordinates fT shape len roof LL RR
  exact L.2 (by simpa using K)

#print axioms splice_band_guard
#print axioms finite_splice_hull
#print axioms finite_core_loss_rigid_impossible
end LogicUnity.CrossRepo.DotIClosurePositiveRepair