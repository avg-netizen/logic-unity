import LogicUnity.CrossRepo.Wilken2021W183UnitSingletonNoExtension
namespace LogicUnity.CrossRepo.Wilken2021W184NamedRootRoof
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination (Terminates terminates_of_step log_notzero)
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W123CompleteKappaDestination
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
open LogicUnity.CrossRepo.Wilken2021W127AllSegmentCompressedTermination
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W145CriticalAddressPersistence
open LogicUnity.CrossRepo.Wilken2021W146CriticalStartTracking
open LogicUnity.CrossRepo.Wilken2021W152ExactCriticalUnit
open LogicUnity.CrossRepo.Wilken2021W153CriticalAncestryTransfer
open LogicUnity.CrossRepo.Wilken2021W154DominantCriticalFlag
open LogicUnity.CrossRepo.Wilken2021W155CriticalFrameRun
open LogicUnity.CrossRepo.Wilken2021W156InitializeCriticalFrame
open LogicUnity.CrossRepo.Wilken2021W157CriticalPrefixReach
open LogicUnity.CrossRepo.Wilken2021W158LastTrackingCritical
open LogicUnity.CrossRepo.Wilken2021W159CriticalMainLine
open LogicUnity.CrossRepo.Wilken2021W160MaximalExtensionDifference
open LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval)
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W63TrackingDepth
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021W132KappaRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W135WideTailHeadNonroot
open LogicUnity.CrossRepo.Wilken2021W136KappaTailSegment
open LogicUnity.CrossRepo.Wilken2021W137FirstRowKappaSegment
open LogicUnity.CrossRepo.Wilken2021W138KappaFullRegularity
open LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W171TerminalWideDepthAudit
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (queried)
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa
open LogicUnity.CrossRepo.Wilken2021W179WideProperExtension
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open LogicUnity.CrossRepo.Wilken2021W181WideDepthPositive
open LogicUnity.CrossRepo.Wilken2021W173TerminalSingletonDepth
noncomputable section
/-- A later row has no nonfinal υ-root: the head is strictly inside its
segment and every nonfinal endpoint stays below that segment's roof. -/
theorem nonfinal_root_in_first_row (c : IndexChain) (G : GuardedRegular c) (nz : c.rows≠[[0]])
    {i j : ℕ} (il : 1 ≤ i) (ih : i ≤ c.rows.length) (jl : 1 ≤ j) (jh : j < (rowAt c.rows i).length)
    (root : endpoint c.rows i j ∈ range upsilon) :
    i=1 := by
  by_contra n
  have i2 : 1 < i := by omega
  have W : 1 < (rowAt c.rows i).length := jl.trans_lt jh
  have H := later_wide_head_nonroot c G.1 G.2.1 nz i2 ih W
  have L := nonfinal_mono G.1 il ih (j:=1) le_rfl jl jh
  have U := later_nonfinal_below_roof c G.1 G.2.1 nz i2 ih W j jl jh
  exact (no_root_interior H L U) root

theorem no_larger_root_over_named_root (c : IndexChain) (G : GuardedRegular c)
    (nz : c.rows≠[[0]]) {i : ℕ} (I : i ≤ c.rows.length)
    (N : (candidates c.rows i).Nonempty)
    (A : (unit c.rows i).value ∈ range upsilon)
    (L : (unit c.rows i).value < endpoint c.rows i 1) :
    endpoint c.rows i 1 ∉ range upsilon := by
  rintro ⟨root,E⟩
  obtain ⟨b,⟨r,R,Bi,Bj,_⟩,MX,_,B⟩ := unit_max N
  have rb : rowAt c.rows (b.1+1)=r := by simp [rowAt,R]
  have jh : b.2+1 < (rowAt c.rows (b.1+1)).length := rb.symm ▸ Bj
  have i1 := nonfinal_root_in_first_row c G nz (by omega) (by omega : b.1+1 ≤ c.rows.length)
    (by omega) jh (B ▸ A)
  have bx : endpoint c.rows 1 1 ≤ (unit c.rows i).value := by
    rw [B]
    have H := nonfinal_mono G.1 (i:=b.1+1) (j:=1) (t:=b.2+1)
      (by omega) (by omega) le_rfl (by omega) jh
    simpa [i1] using H
  have xlt : endpoint c.rows 1 1 < upsilon root := bx.trans_lt (L.trans_eq E.symm)
  have arrive : upsilon root ≤ nth c.rows i 1 := by
    have M := row_lookup (g:=c.rows) (by omega : 1 ≤ i) I
    have Rn := c.nonemptyRow _ (List.mem_of_getElem? M)
    have U : nth c.rows i 1≠0 := by
      rw [nth_current (by omega) I le_rfl (List.length_pos_iff.2 Rn)]
      exact (good_regular c G.1 nz).pos _ (List.mem_of_getElem? M) _ (List.getElem_mem _)
    exact E.le.trans (tEnd_le U)
  obtain ⟨k,j,kl,ki,jl,J,x⟩ := root_arrival_trace c G.1 G.2.1 nz
    (by omega : 1 < i) I root xlt arrive
  have K1 := nonfinal_root_in_first_row c G nz kl (ki.le.trans I) jl J ⟨root,x.symm⟩
  have Z : Eligible c.rows i (k-1,j-1) := by
    refine ⟨rowAt c.rows k,row_lookup kl (ki.le.trans I),?_,?_,?_⟩
    · change k-1+1 < i
      omega
    · change j-1+1 < _
      omega
    · change endpoint c.rows (k-1+1) (j-1+1) ≤ _
      rw [show k-1+1=k by omega,show j-1+1=j by omega,x,E]
  have M := Prod.Lex.toLex_le_toLex.1 (MX _ Z)
  have JC : j ≤ b.2+1 := by
    rcases M with l|⟨_,l⟩
    · change k-1 < b.1 at l
      omega
    · change j-1 ≤ b.2 at l
      omega
  have LE : upsilon root ≤ (unit c.rows i).value := by
    rw [B,i1]
    have HH := nonfinal_mono G.1 (i:=b.1+1) (j:=j) (t:=b.2+1) (by omega) (by omega) jl JC jh
    rw [i1] at HH
    have X : endpoint c.rows 1 j=upsilon root := K1 ▸ x
    exact X.symm.trans_le HH
  exact L.not_ge (E.symm.le.trans LE)

theorem named_unit_no_strict_closed_roof (c : IndexChain) (G : GuardedRegular c)
    (nz : c.rows≠[[0]]) {i : ℕ} (il : 1 ≤ i) (I : i ≤ c.rows.length)
    (N : (candidates c.rows i).Nonempty) :
    ¬ ((unit c.rows i).value < endpoint c.rows i 1 ∧
      endpoint c.rows i 1 = infOp (unit c.rows i).value) := by
  rintro ⟨L,H⟩
  obtain ⟨b,⟨r,R,Bi,Bj,_⟩,_,_,B⟩ := unit_max N
  have rb : rowAt c.rows (b.1+1)=r := by simp [rowAt,R]
  have eps : IsEps (unit c.rows i).value := B.symm ▸ (edge_current G.1.1 (by omega)
    (by omega : b.1+1 ≤ c.rows.length) (by omega : 1 ≤ b.2+1) (rb.symm ▸ Bj)).1
  have ct : (unit c.rows i).value<ω₁ := by
    have M := row_lookup (g:=c.rows) il I
    have ne := c.nonemptyRow _ (List.mem_of_getElem? M)
    have Z : nth c.rows i 1∈rowAt c.rows i := by
      rw [nth_current il I le_rfl (List.length_pos_iff.2 ne)]
      exact List.getElem_mem _
    have P := (good_regular c G.1 nz).pos _ (List.mem_of_getElem? M) _ Z
    exact L.trans ((tEnd_le P).trans_lt (G.2.2 _ (List.mem_of_getElem? M) _ Z))
  obtain ⟨⟨l,lv,anc⟩,cap⟩ := (refs_admissibility c G.1 G.2.1 i il I).1
  obtain ⟨S,U,C⟩ := Scope.ofAnchor lv anc ct
  have upper : infOp S.stack.base ≤ S.stack.cap := by rw [U,← H,C]; exact cap
  have un : S.stack=.unit := by
    by_contra n
    exact (S.stack.cap_lt S.legal n).not_ge upper
  have base : (unit c.rows i).value=S.block.floor := by rw [← U,un]; rfl
  have a1 := one_lt_of_eps eps
  have aR : (unit c.rows i).value ∈ range upsilon := by
    rw [base,Block.floor] at a1 ⊢
    have h : 1 < upsilon (S.block.limit+(S.block.width:O)) := lt_of_not_ge (fun le => by
      rw [max_eq_right le] at a1; exact (lt_irrefl _) a1)
    rw [max_eq_left h.le]
    exact ⟨_,rfl⟩
  have xR : endpoint c.rows i 1 ∈ range upsilon := by
    rw [H,← U,S.stack.shared_inf S.legal,Block.floor,← upsilon_add_one]
    exact ⟨_,rfl⟩
  exact (no_larger_root_over_named_root c G nz I N aR L) xR

#print axioms nonfinal_root_in_first_row
#print axioms no_larger_root_over_named_root
#print axioms named_unit_no_strict_closed_roof
end
end LogicUnity.CrossRepo.Wilken2021W184NamedRootRoof
