import LogicUnity.CrossRepo.DotIClosurePositiveRepairThickCore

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
variable {p q r a b x y z d c:Ω}
variable {l n:ℕ} {W V:List Ω} {F:Finset Ω} {f g:Ω→Ω}

/-- In a non-suitable row unpaired middle positions only
contribute to shape, never to the actual reflection pins.
The pointer clause has the same right half. When suitable
there are no unpaired positions at all. Thus two shaped
maps agreeing on EVERY paired coordinate and the roof
have the same native Fact in the forward direction. -/
theorem fact_same_paired_coordinates (T:Fact (W.map f++[f q]) l)
    (shape:ShapedFacts.Shape (W.map g++[g q]) l)
    (len:l+1≤W.length) (roof:f q=g q)
    (left:∀ i (hi:i+l<W.length),f W[i]=g W[i])
    (right:∀ i (hi:i+l<W.length),f W[i+l]=g W[i+l]) :
    Fact (W.map g++[g q]) l := by
  have p0:0<l:=(fact_shape T).2.1
  have head:(W.map f).head?=(W.map g).head?:=by
    rw [List.head?_map,List.head?_map,List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega:0<W.length)]
    simp only [Option.map_some]
    exact congrArg some (left 0 (by omega))
  by_cases suit:Suitable (W.map g++[g q]) l
  · have size:W.length=2*l:=by simpa using suit.1
    have E:W.map f=W.map g:=by
      apply List.ext_getElem
      · simp
      intro i hi hj
      rw [List.getElem_map,List.getElem_map]
      have h:i<W.length:=by simpa using hi
      by_cases il:i<l
      · exact left i (by omega)
      have h':i-l+l=i:=Nat.sub_add_cancel (le_of_not_gt il)
      have Q:=right (i-l) (by omega)
      simpa only [h'] using Q
    simpa only [E,roof] using T
  have B:=(fact_unfold (c:=f q) (by simp) T).1
  apply fact_of_basic (c:=g q) (by simp) _ suit
  refine ⟨shape,?_,?_⟩
  · rw [List.dropLast_concat]
    intro F low
    rw [←roof] at low
    have R:Refl (BelowR Fact (f q)) (W.map f) (f q) l:=by simpa using B.2.1
    obtain ⟨h,M,fix,pin,keep⟩:=R F low
    refine ⟨h,M,?_,?_,?_⟩
    · intro t ht H
      apply fix _ ht
      intro u hu
      have hf:(W.map f).Pairwise (·<·):=(List.pairwise_append.mp (fact_shape T).1).1
      have hg:(W.map g).Pairwise (·<·):=(List.pairwise_append.mp shape.1).1
      have ne:W≠[]:=by intro E;simp [E] at len
      let v:=(W.map f).head (by simpa using ne)
      have eh:(W.map f).head?=some v:=List.head?_eq_some_head _
      have eh':(W.map g).head?=some v:=head ▸ eh
      have tv:t<v:=H _ (List.mem_of_head? eh')
      obtain ⟨tl,E⟩:=List.head?_eq_some_iff.mp eh
      rw [E] at hf hu
      rcases List.mem_cons.mp hu with e|e
      · exact e ▸ tv
      exact tv.trans ((List.pairwise_cons.mp hf).1 _ e)
    · intro i u v U V hv
      obtain ⟨hi,e⟩:=List.getElem?_eq_some_iff.mp U
      obtain ⟨hj,j⟩:=List.getElem?_eq_some_iff.mp V
      have hj':i+l<W.length:=by simpa using hj
      have X:(W.map f)[i]?=some u:=by
        rw [List.getElem?_eq_getElem (by simp;omega),List.getElem_map,left i hj']
        simpa only [List.getElem_map] using congrArg some e
      have Y:(W.map f)[i+l]?=some v:=by
        rw [List.getElem?_eq_getElem (by simp;omega),List.getElem_map,right i hj']
        simpa only [List.getElem_map] using congrArg some j
      exact pin _ _ _ X Y hv
    · simpa only [roof] using keep
  · intro e L
    have size:W.length=5:=by simp at L;omega
    have K:=B.2.2 e (by simp [size])
    have E:(W.map f).drop 3=(W.map g).drop 3:=by
      apply List.ext_getElem
      · simp
      intro i hi hj
      have il:i+3<W.length:=by simp [size] at hi;omega
      rw [List.getElem_drop,List.getElem_drop,List.getElem_map,List.getElem_map]
      have eq:i+l=3+i:=by omega
      simpa only [eq] using right i (by omega)
    rw [List.drop_append_of_le_length (by simp [size]),E,roof] at K
    rwa [List.drop_append_of_le_length (by simp [size])]

#print axioms fact_same_paired_coordinates
end LogicUnity.CrossRepo.DotIClosurePositiveRepair