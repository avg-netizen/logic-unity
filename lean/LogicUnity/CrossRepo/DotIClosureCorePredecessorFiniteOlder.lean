import LogicUnity.CrossRepo.DotIClosureCorePredecessorBandRestore
import LogicUnity.CrossRepo.DotIClosurePositiveRepairUnpaired
import LogicUnity.CrossRepo.ImageCoreCofinalLiftOffsets

/-! All finite roofs over an older head survive restoring the entire
successor band of a positive core. This needs neither a width cap nor
finite tests of individual rows. Paired coordinates alone determine
the original Fact after the splice. -/
namespace LogicUnity.CrossRepo.DotIClosureCorePredecessor
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreLiftAndInvariance ImageCoreSignedRestart
open DotIClosurePositiveRepair
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {b p q y:Ω} {W:List Ω} {l k:ℕ} {F:Finset Ω} {f:Ω → Ω}

theorem band_run (H:FiniteBand reg b y) (j:ℕ) : FiniteBand reg b (run reg y j) := by
  obtain ⟨k,rfl⟩:=H
  exact ⟨j+k,ImageCoreCrestBlockExact.run_add reg b k j⟩

theorem band_run_back (H:FiniteBand reg b (run reg y j)) (by':b≤y) :
    FiniteBand reg b y := finiteBand_interval reg H by' (run_ge reg y j)

theorem older_finite_roof_restore (core:PosCoreI b) (pb:p < b)
    (cl:BandClosed reg b F) (copy:PosCopy b F f) (high:b≤f b)
    (T:Fact (W++[q]) l) (len:l+1≤W.length) (head:W.head?=some p)
    (onF:∀ x∈W++[q],x∈F) (eq:q=run reg (W[l]'(by omega)) (k+1)) :
    Fact ((W++[q]).map (restoreBand reg b f)) l := by
  classical
  let g:=restoreBand reg b f
  let y:=W[l]'(by omega)
  have yw:y∈W:=List.getElem_mem _
  have eq':q=run reg y (k+1):=eq
  have mono:=restoreBand_mono reg cl copy high
  have shape:ShapedFacts.Shape ((W.map g)++[g q]) l:=by
    rw [←List.map_singleton,←List.map_append]
    exact (shape_map_iff_of_strictMonoOn mono onF).mp (fact_shape T)
  have below:∀ x∈F,x < b  →  g x=x:=by
    intro x hx xb
    unfold g restoreBand
    rw [if_neg (fun H => xb.not_ge (finiteBand_ge reg H)),copy.2.1 _ hx xb]
  have lowRun (x:Ω) (xb:x < b) (j:ℕ):run reg x j < b:=
    run_below reg xb (fun z H => posCoreI_not_covBy reg core H) j
  have hp:(W++[q])[0]'(by simp <;> omega)=p:=by
    have hd:(W++[q]).head?=some p:=by obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp head;rw [e];simp
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp <;> omega),Option.some.injEq] at hd
    exact hd
  have hy:(W++[q])[l]'(by simp <;> omega)=y:=by apply List.getElem_append_left
  have A:=aligned (reg:=reg) T (show (W++[q]).getLast?=some q by simp) (by simp <;> omega)
    (by rw [hy,eq'])
  rw [hp,hy] at A
  have align (i:ℕ) (hi:i+l < W.length):∃ j≤k,
      W[i]'(by omega)=run reg p j ∧ W[i+l]'hi=run reg y j:=by
    have X:(W++[q]).dropLast[i]?=some W[i]:=by rw [List.dropLast_concat,List.getElem?_eq_getElem (by omega)]
    have Y:(W++[q]).dropLast[i+l]?=some W[i+l]:=by rw [List.dropLast_concat,List.getElem?_eq_getElem hi]
    exact A _ _ _ X Y
  have lp (i:ℕ) (hi:i+l < W.length):W[i]'(by omega) < b:=by
    obtain ⟨j,_,J,_⟩:=align i hi
    rw [J];exact lowRun p pb j
  by_cases Y:y < b
  · have qb:q < b:=eq'.trans_lt (lowRun y Y _)
    have same:∀ x∈W++[q],g x=x:=by
      intro x hx
      rcases List.mem_append.mp hx with H|H
      · exact below _ (onF _ hx) ((before_last T _ H).trans qb)
      obtain rfl:=List.mem_singleton.mp H
      exact below _ (onF _ hx) qb
    change Fact ((W++[q]).map g) l
    rw [show (W++[q]).map g=W++[q] from (List.map_congr_left (g:=id) same).trans (List.map_id _)]
    exact T
  have by':b≤y:=le_of_not_gt Y
  rw [List.map_append,List.map_singleton]
  change Fact (W.map g++[g q]) l
  by_cases B:FiniteBand reg b y
  · have roof:g q=q:=if_pos (eq'.symm ▸ band_run reg B (k+1))
    have pairR (i:ℕ) (hi:i+l < W.length):g W[i+l]=W[i+l]:=by
      obtain ⟨j,_,_,E⟩:=align i hi
      exact if_pos (E.symm ▸ band_run reg B j)
    exact fact_same_paired_coordinates (f:=id) (g:=g)
      (by simpa : Fact (W.map id++[id q]) l) shape len roof.symm
      (fun i hi => (below _ (onF _ (List.mem_append_left _ (List.getElem_mem (by omega)))) (lp i hi)).symm)
      (fun i hi => (pairR i hi).symm)
  have qb:¬FiniteBand reg b q:=fun H => B (band_run_back reg (eq' ▸ H) by')
  have roof:g q=f q:=if_neg qb
  have M:Fact (W.map f++[f q]) l:=by simpa using copy.2.2 _ _ onF T
  refine fact_same_paired_coordinates M shape len roof.symm ?_ ?_
  · intro i hi
    have mem:W[i]∈F:=onF _ (List.mem_append_left _ (List.getElem_mem (by omega)))
    exact (copy.2.1 _ mem (lp i hi)).trans (below _ mem (lp i hi)).symm
  · intro i hi
    obtain ⟨j,_,_,E⟩:=align i hi
    have N:¬FiniteBand reg b W[i+l]:=fun H => B (band_run_back reg (E ▸ H) by')
    exact (show g W[i+l]=f W[i+l] from if_neg N).symm

#print axioms older_finite_roof_restore
end LogicUnity.CrossRepo.DotIClosureCorePredecessor
