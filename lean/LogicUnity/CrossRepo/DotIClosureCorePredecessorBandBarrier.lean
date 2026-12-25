import LogicUnity.CrossRepo.DotIClosureCorePredecessorBandRestore

namespace LogicUnity.CrossRepo.DotIClosureCorePredecessor
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreLiftAndInvariance ImageCoreSignedRestart
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
local notation "S" => stageOneI reg
variable {a b:Ω} {F:Finset Ω}

include reg in
theorem band_hull (ab:a < b) (F:Finset Ω) :
    ∃ H, F⊆H∧a∈H∧b∈H∧BandClosed reg b H := by
  classical
  let idx (x:Ω):ℕ:=if h:FiniteBand reg b x then Classical.choose h else 0
  let G:=insert b F
  let M:=G.image idx
  have ne:M.Nonempty:=⟨idx b,Finset.mem_image_of_mem _ (Finset.mem_insert_self ..)⟩
  let N:=M.max' ne
  let H:=insert a (G ∪ (Finset.range (N+1)).image (run reg b))
  have all:∀ x∈G,FiniteBand reg b x→∃ n≤N,x=run reg b n:=by
    intro x hx h
    exact ⟨idx x,Finset.le_max' M _ (Finset.mem_image_of_mem _ hx),by
      unfold idx;rw [dif_pos h];exact Classical.choose_spec h⟩
  refine ⟨H, Finset.subset_insert _ _ |>.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _)),
    Finset.mem_insert_self ..,Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self ..)),?_⟩
  intro n hn m mn
  have nN:n≤N:=by
    rcases Finset.mem_insert.mp hn with E|hm
    · exact False.elim (ab.not_ge ((run_ge reg b n).trans_eq E))
    rcases Finset.mem_union.mp hm with hg|hm
    · obtain ⟨i,iN,E⟩:=all _ hg ⟨n,rfl⟩
      exact ((run_strict reg b).injective E).trans_le iN
    obtain ⟨i,hi,E⟩:=Finset.mem_image.mp hm
    exact ((run_strict reg b).injective E).symm.trans_le (by simpa using hi)
  exact Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))

include reg in
theorem restoreBand_below_stage (bs:b < S) (bound:∀ z∈F,f z < S) :
    ∀ z∈F,restoreBand reg b f z < S := by
  classical
  intro z hz
  unfold restoreBand
  split
  · next h =>
    obtain ⟨n,rfl⟩:=h
    exact run_below reg bs (fun _ h=>stageOneI_not_covBy reg h) n
  · exact bound _ hz

include reg in
/-- At a positive-core predecessor pinned by the last cut, a genuine
failure either has a nonsparse core in the actual intervening interval,
or a fixed finite support rejects EVERY bounded positive placement that
keeps its root in its own upward pin tree. This is a global statement
about the actual predecessor, not a width-bounded row test. -/
theorem core_predecessor_band_barrier (last:LastCut a S) (ab:a < b) (bs:b < S)
    (core:PosCoreI b) (pin:Pin a b) (bad:¬PosCovers (stepUp reg b) S) :
    (∃ p,a < p∧p≤b∧PosCoreI p∧¬Sparse p) ∨
    ∃ H,a∈H∧b∈H∧BandClosed reg b H∧
      ∀ f,PosCopy b H f→(∀ z∈H,f z < S)→
        (f b < b∨(b < f b∧¬Pin b (f b))) := by
  classical
  by_cases rare:∃ p,a < p∧p≤b∧PosCoreI p∧¬Sparse p
  · exact .inl rare
  right
  push Not at rare
  unfold PosCovers at bad
  push Not at bad
  obtain ⟨F,bad⟩:=bad
  obtain ⟨H,sub,ia,ib,cl⟩:=band_hull reg ab F
  refine ⟨H,ia,ib,cl,fun f K B=>?_⟩
  rcases lt_trichotomy (f b) b with low|eq|hi
  · exact .inl low
  · have choice:RootChoice b (f b):=.inl eq.symm
    have g:=restoreBand_positive reg last.cut core pin cl ia ib K eq.ge choice rare
    obtain ⟨x,hx,no⟩:=bad _ (posCopy_mono_subset g sub)
    exact False.elim ((restoreBand_below_stage reg bs B _ (sub hx)).not_ge no)
  refine .inr ⟨hi,fun P=>?_⟩
  have g:=restoreBand_positive reg last.cut core pin cl ia ib K hi.le (.inr P) rare
  obtain ⟨x,hx,no⟩:=bad _ (posCopy_mono_subset g sub)
  exact (restoreBand_below_stage reg bs B _ (sub hx)).not_ge no

#print axioms band_hull
#print axioms core_predecessor_band_barrier
end LogicUnity.CrossRepo.DotIClosureCorePredecessor
