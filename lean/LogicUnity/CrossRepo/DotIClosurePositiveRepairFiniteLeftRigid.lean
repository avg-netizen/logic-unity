import LogicUnity.CrossRepo.DotIClosurePositiveRepairUnboundedCoreFailure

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
variable {l n k:ℕ} {W V:List Ω} {F:Finset Ω} {f g:Ω→Ω}

/-- Actual finite offset that occurs as a LEFT PAIRED
coordinate in some native row headed p. -/
def LeftOffset (reg:Reg Ω) (p:Ω) (j:ℕ):Prop :=
  ∃ (W:List Ω) (l i:ℕ),∃ hi:i+l+1<W.length,
    Fact W l∧W.head?=some p∧W[i]'(by omega)=run reg p j

/-- Every actual paired left point of a finite-cap head
belongs to its finite offset band. -/
theorem finite_cap_left_offset (cap:Cap reg n p)
    (T:Fact W l) (hd:W.head?=some p) (hi:i+l+1<W.length) :
    ∃ j≤n,W[i]'(by omega)=run reg p j := by
  have len:l+2≤W.length:=by omega
  have ne:W≠[]:=by intro e;simp [e] at len
  let q:=W.getLast ne
  let y:=W[l]'(by omega)
  have last:W.getLast?=some q:=List.getLast?_eq_some_getLast ne
  have head:W[0]'(by omega)=p:=by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
    exact hd
  have Tr:Fact [p,y,q] 1:=by
    have K:=pivot_triple T len last
    rwa [head] at K
  obtain ⟨k,kn,eq⟩:=run_index (triple_shape Tr).2 (cap.bound Tr)
  have A:=aligned (reg:=reg) T last len eq.symm
  rw [head] at A
  have X:W.dropLast[i]?=some (W[i]'(by omega)):=by
    rw [List.getElem?_dropLast,if_pos (by omega),List.getElem?_eq_getElem (by omega)]
  have Y:W.dropLast[i+l]?=some (W[i+l]'(by omega)):=by
    rw [List.getElem?_dropLast,if_pos (by omega),List.getElem?_eq_getElem (by omega)]
  obtain ⟨j,jk,E,_⟩:=A _ _ _ X Y
  exact ⟨j,by omega,E⟩

/-- The globally maximal actual paired LEFT offset of a finite-cap
head pins its entire finite initial block under any positive
copy fixing the head. This removes the old requirement that
the full first crest of that head be below the parameter. -/
theorem finite_cap_left_rigid (cap:Cap reg n p) (pb:p<b) :
    ∃ G:Finset Ω,∀ f,PosCopy b G f→∀ j,LeftOffset reg p j→
      f (run reg p j)=run reg p j := by
  classical
  let A:Finset ℕ:=(Finset.range (n+1)).filter (LeftOffset reg p)
  have bound (j:ℕ) (H:LeftOffset reg p j):j≤n:=by
    obtain ⟨W,l,i,hi,T,hd,E⟩:=H
    obtain ⟨k,kn,K⟩:=finite_cap_left_offset reg cap T hd hi
    exact ((run_strict reg p).injective (E.symm.trans K)) ▸ kn
  have mem (j:ℕ) (H:LeftOffset reg p j):j∈A:=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have :=bound _ H;omega),H⟩
  by_cases ne:A.Nonempty
  · let M:=A.max' ne
    have MM:M∈A:=A.max'_mem ne
    obtain ⟨W,l,i,hi,T,hd,E⟩:=(Finset.mem_filter.mp MM).2
    let B:Finset Ω:=(Finset.range (M+1)).image (run reg p)
    let G:=W.toFinset∪B
    have Bsub:B⊆G:=Finset.subset_union_right
    have sub:∀ x∈W,x∈G:=fun _ h=>Finset.mem_union_left _ (List.mem_toFinset.mpr h)
    have inc (j:ℕ) (jM:j≤M):run reg p j∈B:=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    refine ⟨G,?_⟩
    intro f Q
    have fp:f p=p:=by
      have M0:=Bsub (inc 0 (by omega))
      exact Q.2.1 _ (by simpa [run] using M0) pb
    have T':Fact (W.map f) l:=Q.2.2 _ _ sub T
    have hd':(W.map f).head?=some p:=by simp [List.head?_map,hd,fp]
    have hi':i+l+1<(W.map f).length:=by simpa using hi
    obtain ⟨j,jn,J⟩:=finite_cap_left_offset reg cap T' hd' hi'
    have J':f (run reg p M)=run reg p j:=by simpa [E] using J
    have jA:LeftOffset reg p j:=⟨W.map f,l,i,hi',T',hd',J⟩
    have jM:j≤M:=A.le_max' _ (mem _ jA)
    have lower:∀ k≤M,run reg p k≤f (run reg p k):=by
      intro k
      induction k with
      | zero=>intro _;simpa [run] using fp.ge
      | succ k ih=>
        intro kM
        have K:k≤M:=by omega
        have L:=Q.1 _ (Bsub (inc _ K)) _ (Bsub (inc _ kM)) (run_cov reg p k).1
        exact le_of_not_gt ((run_cov reg p k).2 ((ih K).trans_lt L))
    have eqM:f (run reg p M)=run reg p M:=
      (J'.trans_le ((run_strict reg p).monotone jM)).antisymm (lower _ le_rfl)
    have into:∀ t∈B,f t∈B:=by
      intro t ht
      obtain ⟨k,kM,rfl⟩:=Finset.mem_image.mp ht
      have kM':k≤M:=by have :=Finset.mem_range.mp kM;omega
      have le:f (run reg p k)≤run reg p M:=by
        rcases kM'.eq_or_lt with e|e
        · exact (congrArg (fun k=>f (run reg p k)) e).le.trans eqM.le
        exact (Q.1 _ (Bsub (inc _ kM')) _ (Bsub (inc _ le_rfl)) (run_strict reg p e)).le.trans eqM.le
      have ge:p≤f (run reg p k):=(run_ge reg _ _).trans (lower _ kM')
      rcases ge.eq_or_lt with e|e
      · rw [←e]
        simpa [run] using inc 0 (by omega)
      obtain ⟨i,iM,E⟩:=run_index e le
      rw [←E]
      exact inc _ (by omega)
    have fixed:=ImageCoreAllStrideCovBlockAndSpectrumPinning.strictMono_eq_id_of_finset_mapsTo
      (fun _ j _ k h=>Q.1 _ (Bsub j) _ (Bsub k) h) into
    intro j H
    exact fixed _ (inc _ (A.le_max' _ (mem _ H)))
  · exact ⟨∅,fun _ _ j H=>(ne ⟨j,mem _ H⟩).elim⟩

#print axioms finite_cap_left_offset
#print axioms finite_cap_left_rigid
end LogicUnity.CrossRepo.DotIClosurePositiveRepair