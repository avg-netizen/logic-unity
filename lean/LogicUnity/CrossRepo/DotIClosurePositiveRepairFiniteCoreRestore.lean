import LogicUnity.CrossRepo.DotIClosurePositiveRepairFiniteCore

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

/-- A finite-cap NONSUITABLE row is downward closed in its
finite roof band once all its proper labels fit below the
new roof. This follows from the exact native alignment
description, not from a presumed roof monotonicity. -/
theorem finite_roof_lower (T:Fact (W++[q]) l)
    (len:l+1≤W.length) (hd:W.head?=some p) (cap:Cap reg n p)
    (ns:¬Suitable (W++[q]) l) (rq:r≤q) (low:∀ t∈W,t<r) :
    Fact (W++[r]) l := by
  let y:=W[l]'(by omega)
  have hp:(W++[q])[0]'(by simp <;> omega)=p:=by
    have h:(W++[q]).head?=some p:=by
      obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
      rw [e];simp
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp <;> omega),Option.some.injEq] at h
    exact h
  have hy:(W++[q])[l]'(by simp <;> omega)=y:=by apply List.getElem_append_left
  have Tr:Fact [p,y,q] 1:=by
    have K:=pivot_triple (c:=q) T (by simp <;> omega) (by simp)
    rwa [hp,hy] at K
  have Y:=triple_shape Tr
  obtain ⟨k,kn,eq⟩:=run_index Y.2 (cap.bound Tr)
  have yr:y<r:=low _ (List.getElem_mem _)
  obtain ⟨m,mn,er⟩:=run_index yr (rq.trans_eq eq.symm)
  have hmk:m≤k:=by omega
  have oldlast:(W++[q]).getLast?=some (run reg ((W++[q])[l]'(by simp <;> omega)) (k+1)):=by
    rw [hy,eq];simp
  have old:=(finite_row_iff (reg:=reg) (fact_shape T) (by simp <;> omega) oldlast ns).mp T
  rw [hp,hy] at old
  have hp':(W++[r])[0]'(by simp <;> omega)=p:=by simpa only [List.getElem_append_left (by omega : 0<W.length)] using hp
  have hy':(W++[r])[l]'(by simp <;> omega)=y:=by apply List.getElem_append_left
  have last:(W++[r]).getLast?=some (run reg ((W++[r])[l]'(by simp <;> omega)) (m+1)):=by rw [hy',er];simp
  have ns':¬Suitable (W++[r]) l:=by intro H;exact ns (by simpa [Suitable] using H)
  apply (finite_row_iff (reg:=reg) (shape_smaller (fact_shape T) low) (by simp <;> omega) last ns').mpr
  rw [hp',hy']
  refine ⟨old.1.mono hmk,?_,by simpa using old.2.2⟩
  intro i u v U V
  rw [List.dropLast_concat] at U V
  obtain ⟨j,jk,E,J⟩:=old.2.1 i u v (by rwa [List.dropLast_concat]) (by rwa [List.dropLast_concat])
  have vr:v<r:=low _ (List.mem_of_getElem? V)
  have jm:j≤m:=by
    have L:run reg y j<run reg y (m+1):=J.symm ▸ (vr.trans_eq er.symm)
    exact Nat.le_of_lt_succ ((run_strict reg y).lt_iff_lt.mp L)
  exact ⟨j,jm,E,J⟩

/-- Fix the common roof explicitly; the special pointer and
every actual paired coordinate are the only additional
requirements beyond shape. -/
theorem fact_same_pins_fixed_roof (T:Fact (W.map f++[r]) l)
    (shape:ShapedFacts.Shape (W.map g++[r]) l) (len:l+1≤W.length)
    (outside:q∉W)
    (left:∀ i (hi:i+l<W.length),f W[i]=g W[i])
    (right:∀ i (hi:i+l<W.length),f W[i+l]=g W[i+l]) :
    Fact (W.map g++[r]) l := by
  classical
  let f':Ω→Ω:=fun t=>if t=q then r else f t
  let g':Ω→Ω:=fun t=>if t=q then r else g t
  have F:W.map f'=W.map f:=List.map_congr_left fun t ht=>if_neg (fun E:t=q=>outside (E ▸ ht))
  have G:W.map g'=W.map g:=List.map_congr_left fun t ht=>if_neg (fun E:t=q=>outside (E ▸ ht))
  have fq:f' q=r:=if_pos rfl
  have gq:g' q=r:=if_pos rfl
  have T':Fact (W.map f'++[f' q]) l:=by rwa [F,fq]
  have S':ShapedFacts.Shape (W.map g'++[g' q]) l:=by rwa [G,gq]
  have left':∀ i (hi:i+l<W.length),f' W[i]=g' W[i]:=by
    intro i hi
    simp [f',g',show W[i]'(by omega)≠q from fun E=>outside (E ▸ List.getElem_mem _),left _ hi]
  have right':∀ i (hi:i+l<W.length),f' W[i+l]=g' W[i+l]:=by
    intro i hi
    simp [f',g',show W[i+l]≠q from fun E=>outside (E ▸ List.getElem_mem hi),right _ hi]
  have K:=fact_same_paired_coordinates T' S' len (fq.trans gq.symm) left' right'
  rwa [G,gq] at K

include reg in
/-- Finite-cap old head with its first crest fixed below
the prefix. Full offset guards give a true splice even if
the split goes THROUGH the finite successor interval:
adjacency across the split pins its common translated
base. If only the roof is restored, finite-roof lowering
preserves the actual nonsuitable row. -/
theorem finite_core_restore_high (cap:Cap reg n p) (cb:crest reg p≤b)
    (pb:p<b) (bc:b≤c)
    (T:Fact (W++[q]) l) (len:l+1≤W.length) (hd:W.head?=some p)
    (Z:z∈W) (bz:b≤z)
    (Q:PosCopy b F f) (sub:∀ t∈W++[q],t∈F)
    (shape:ShapedFacts.Shape ((W.map (fun t=>if t<c then f t else t))++[if q<c then f q else q]) l)
    (small:∀ t∈F,t<c→f t<c) (high:∀ t∈F,c≤t→t≤f t)
    (guard:∀ j,(run reg (W[l]'(by omega)) (j+1)) < q→
      f (run reg (W[l]'(by omega)) (j+1))=run reg (f (W[l]'(by omega))) (j+1))
    (block:∀ j,run reg (W[l]'(by omega)) j < q → run reg (W[l]'(by omega)) j∈F) :
    Fact ((W.map (fun t=>if t<c then f t else t))++[if q<c then f q else q]) l := by
  classical
  obtain ⟨k,kn,eq,cy,ns,left,right⟩:=finite_core_crossing_data reg T len hd cap cb Z bz
  let y:=W[l]'(by omega)
  let h:Ω→Ω:=fun t=>if t<c then f t else t
  change Fact (W.map h++[h q]) l
  have fp:f p=p:=Q.2.1 _ (sub _ (List.mem_append_left _ (List.mem_of_head? hd))) pb
  have fT:Fact (W.map f++[f q]) l:=by
    simpa using Q.2.2 _ _ sub T
  have lagree (i:ℕ) (hi:i+l<W.length):h W[i]=W[i] := by
    have ib:=left _ hi
    exact (if_pos (ib.trans_le bc)).trans (Q.2.1 _ (sub _ (List.mem_append_left _ (List.getElem_mem _))) ib)
  have Lf (i:ℕ) (hi:i+l<W.length):f W[i]=h W[i]:=by
    rw [lagree i hi]
    exact Q.2.1 _ (sub _ (List.mem_append_left _ (List.getElem_mem _))) (left _ hi)
  have srcRoof:∀ t∈W,t<q:=before_last T
  have allRight (j:ℕ) (jk:j≤k):run reg y j<q:=
    ((run_strict reg y).lt_iff_lt.mpr (by omega)).trans_eq eq.symm
  have shift (j:ℕ) (jk:j≤k):f (run reg y j)=run reg (f y) j:=by
    cases j with
    | zero=>simp [run]
    | succ j=>exact guard j (allRight _ jk)
  have HQ:q∉W:=fun J=>(srcRoof _ J).false
  by_cases yc:c≤y
  · have hq:h q=q:=if_neg (yc.trans (before_last T _ (List.getElem_mem _)).le).not_gt
    have R (i:ℕ) (hi:i+l<W.length):id W[i+l]=h W[i+l]:=by
      obtain ⟨j,jk,E⟩:=right i hi
      exact (if_neg (yc.trans ((run_ge reg y j).trans_eq E.symm)).not_gt).symm
    have L (i:ℕ) (hi:i+l<W.length):id W[i]=h W[i]:=(lagree i hi).symm
    have K:Fact (W.map id++[id q]) l:=by simpa using T
    exact fact_same_paired_coordinates K shape len hq.symm L R
  have yc':y<c:=lt_of_not_ge yc
  by_cases all:run reg y k<c
  · have proper:∀ t∈W,t<c:=by
      intro t ht
      have tq:=srcRoof _ ht
      have E:t≤run reg y k:=le_of_not_gt (fun H=>(run_cov reg y k).2 H (tq.trans_eq eq))
      exact E.trans_lt all
    have hW:W.map h=W.map f:=List.map_congr_left fun t ht=>if_pos (proper _ ht)
    by_cases qc:q<c
    · simpa only [hW,show h q=f q from if_pos qc] using fT
    have fq:q≤f q:=high _ (sub _ (by simp)) (le_of_not_gt qc)
    have fl:∀ t∈W.map f,t<q:=by
      intro t ht
      obtain ⟨u,um,rfl⟩:=List.mem_map.mp ht
      exact (small _ (sub _ (List.mem_append_left _ um)) (proper _ um)).trans_le (le_of_not_gt qc)
    have hf:(W.map f).head?=some p:=by simp [List.head?_map,hd,fp]
    have ns':¬Suitable (W.map f++[f q]) l:=by simpa [Suitable] using ns
    have K:=finite_roof_lower reg fT (by simpa using len) hf cap ns' fq fl
    simpa only [hW,show h q=q from if_neg qc] using K
  · have ck:c≤run reg y k:=le_of_not_gt all
    obtain ⟨i,ik,E⟩:=run_index yc' ck
    have i1:i+1≤k:=by omega
    have ic:run reg y i<c:=(run_cov reg y i).1.trans_eq E
    have C':run reg (f y) i< c:=by
      rw [←shift i ik.le]
      exact small _ (block _ (allRight _ ik.le)) ic
    have D':c≤run reg (f y) (i+1):=by
      rw [←shift (i+1) i1]
      have H:=high _ (block _ (allRight _ i1)) E.ge
      exact E ▸ H
    have eq':run reg (f y) (i+1)=c:=D'.antisymm' (le_of_not_gt fun H=>(run_cov reg (f y) i).2 C' H)
    have fy:f y=y:=le_antisymm
      (le_of_not_gt fun L=>((run_lt reg L (i+1)).trans_eq eq').not_ge E.ge)
      (le_of_not_gt fun L=>((run_lt reg L (i+1)).trans_eq E).not_ge eq'.ge)
    have hq:h q=q:=if_neg (ck.trans (allRight _ le_rfl).le).not_gt
    have R (i:ℕ) (hi:i+l<W.length):id W[i+l]=h W[i+l]:=by
      obtain ⟨j,jk,E⟩:=right i hi
      have J:f W[i+l]=W[i+l]:=by rw [E,shift _ jk,fy]
      by_cases C:W[i+l]<c
      · exact ((if_pos C).trans J).symm
      exact (if_neg C).symm
    have K:Fact (W.map id++[id q]) l:=by simpa using T
    exact fact_same_paired_coordinates K shape len hq.symm (fun i hi=>(lagree i hi).symm) R

#print axioms finite_roof_lower
#print axioms fact_same_pins_fixed_roof
#print axioms finite_core_restore_high
end LogicUnity.CrossRepo.DotIClosurePositiveRepair