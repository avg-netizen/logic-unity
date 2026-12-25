import LogicUnity.CrossRepo.DotIClosureCorePredecessorWideRestore

namespace LogicUnity.CrossRepo.DotIClosureCorePredecessor
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreLiftAndInvariance ImageCoreSignedRestart
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
local notation "S"  =>  stageOneI reg
variable {a b:Ω} {F:Finset Ω}

include reg in
theorem core_predecessor_wide_barrier (last:LastCut a S) (ab:a < b) (bs:b < S)
    (core:PosCoreI b) (pin:Pin a b) (bad:¬PosCovers (stepUp reg b) S) :
    ¬Sparse b ∨ (∃ p y,a < p∧p < b∧PosCoreI p∧Wide reg p y) ∨
    ∃ H,a∈H∧b∈H∧BandClosed reg b H∧
      ∀ f,PosCopy b H f → (∀ z∈H,f z < S) → 
        (f b < b∨(b < f b∧¬Pin b (f b))) := by
  classical
  by_cases ns:¬Sparse b
  · exact .inl ns
  have sb:Sparse b:=of_not_not ns
  right
  by_cases rare:∃ p y,a < p∧p < b∧PosCoreI p∧Wide reg p y
  · exact .inl rare
  right
  push Not at rare
  have noWide:∀ p,a < p  →  p < b  →  PosCoreI p  →  ∀ y,¬Wide reg p y :=
    fun p ap pb pc y  =>  rare p y ap pb pc
  unfold PosCovers at bad
  push Not at bad
  obtain ⟨F,bad⟩:=bad
  obtain ⟨H,sub,ia,ib,cl⟩:=band_hull reg ab F
  refine ⟨H,ia,ib,cl,fun f K B => ?_⟩
  rcases lt_trichotomy (f b) b with low|eq|hi
  · exact .inl low
  · have choice:RootChoice b (f b):=.inl eq.symm
    have g:=restoreBand_wide reg last.cut core pin cl ia ib K eq.ge choice sb noWide
    obtain ⟨x,hx,no⟩:=bad _ (posCopy_mono_subset g sub)
    exact False.elim ((restoreBand_below_stage reg bs B _ (sub hx)).not_ge no)
  refine .inr ⟨hi,fun P => ?_⟩
  have g:=restoreBand_wide reg last.cut core pin cl ia ib K hi.le (.inr P) sb noWide
  obtain ⟨x,hx,no⟩:=bad _ (posCopy_mono_subset g sub)
  exact (restoreBand_below_stage reg bs B _ (sub hx)).not_ge no


#print axioms core_predecessor_wide_barrier
end LogicUnity.CrossRepo.DotIClosureCorePredecessor
