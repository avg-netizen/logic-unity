import LogicUnity.CrossRepo.DotIClosureRelativeReachForest
import LogicUnity.CrossRepo.DotIClosureSignedSpliceDownCores

namespace LogicUnity.CrossRepo.DotIClosureRelativeReach
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut
open DotIClosureSignedSplice Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {p q r d z b c a : Ω} {xs : List Ω} {l : ℕ}
variable {F : Finset Ω} {U : Ultrafilter (Ω→Ω)}

/-- The entire moving-down block is locally positively reachable
from b; upward blocks have only b in their moving portion. -/
theorem block_reach (u:BlockSplit reg b c U) (v:SignedLimit b S U)
    (bp:b≤p) (pc:p<c) : Reach b p := by
  rcases u.moves with ⟨eq,_⟩|D
  · have eq':p=b := bp.antisymm' (le_of_not_gt fun t=>(cov_step reg b).2 t (pc.trans_eq eq))
    subst p
    exact ⟨le_rfl,Local.of_le le_rfl⟩
  · refine ⟨bp,fun G small=>?_⟩
    have L:∀ᶠ f in U.toFilter,∀ z∈G,f z<b :=
      (eventually_all_finset G).mpr (fun z hz=>D z ((small z hz).trans pc))
    obtain ⟨f,J,B⟩:=((v G).and L).exists
    exact ⟨f,posCopy_of_copy J.1,B⟩

/-- Any actual changed row with an external proper coordinate
forces its fixed *source head* to reach S, for either sign and
either block direction. No pivot condition or stride bound. -/
theorem changed_external_reach (v:SignedLimit b S U) (pc:p<c) (cs:c<S)
    (head:xs.head?=some p) (len:l+2≤xs.length)
    (proper:q∈xs.dropLast) (external:S≤q)
    (chg:∀ᶠ f in U.toFilter,Changed c xs l id f) : Reach p S := by
  by_cases T:Fact xs l
  · exact (fact_head_reach T len head proper).trim (pc.le.trans cs.le) external
  · refine ⟨pc.le.trans cs.le,?_⟩
    intro G Gsmall
    let H:=G ∪ {p}
    have ne:H.Nonempty:=⟨p,by simp [H]⟩
    have hs:H.max' ne<S:=by
      have m:=H.max'_mem ne
      rcases Finset.mem_union.mp m with k|k
      · exact Gsmall _ k
      · exact (Finset.mem_singleton.mp k) ▸ pc.trans cs
    obtain ⟨f,J,high⟩:=(chg.and (v.external reg hs external)).exists
    have V:Fact (xs.map (spliceAt c id f)) l:=Classical.byContradiction
      (fun N=>J ⟨fun Z=>(T Z).elim,fun Z=>(N Z).elim⟩)
    have hd:(xs.map (spliceAt c id f)).head?=some p:=by
      simp [List.head?_map,head,spliceAt,pc]
    have R:=fact_head_reach V (by simpa) hd
      (z:=spliceAt c id f q) (by rw [←List.map_dropLast];exact List.mem_map_of_mem proper)
    rw [spliceAt,if_neg (not_lt.mpr (cs.le.trans external))] at R
    exact R.2 G (fun z hz=>(Finset.le_max' H z (Finset.mem_union_left _ hz)).trans_lt high)

/-- At every first failing NONCORE parameter, a sign-changing
row with external proper point must have an earlier positive-core
head. Thus arbitrary later noncore heads are ruled out, not just
the threshold b in a prescribed moving direction. -/
theorem noncore_external_head (u:BlockSplit reg b c U) (v:SignedLimit b S U)
    (N:¬PosCoreI b) (head:xs.head?=some p) (pc:p<c)
    (len:l+2≤xs.length) (proper:q∈xs.dropLast) (external:S≤q)
    (chg:∀ᶠ f in U.toFilter,Changed c xs l id f) :
    p<b ∧ PosCoreI p := by
  have R:=changed_external_reach reg v pc u.internal head len proper external chg
  have C:Covers b S:=signedLimit_iff.mpr ⟨U,v⟩
  have pb:p<b:=lt_of_not_ge fun bp=>N
    (posCore_of_reach_cover reg ((block_reach reg u v bp pc).trans R) C)
  exact ⟨pb,posCore_of_reach_cover reg R (fun F=>by
    obtain ⟨f,J,B⟩:=C F
    exact ⟨f,copy_param J pb.le,B⟩)⟩

/-- All proper points of either true side of a changed row at
a noncore source head are strictly below its exact global reach
boundary. This is a single uniform bound for all signed maps and
arbitrary arities, including full completion. -/
theorem true_spliced_proper_bound (N:¬PosCoreI p) (pc:p<c)
    (hd:xs.head?=some p) (len:l+2≤xs.length)
    (f:Ω→Ω) (J:Fact (xs.map (spliceAt c id f)) l) (qmem:q∈xs.dropLast) :
    spliceAt c id f q<reachBound reg p := by
  have h:(xs.map (spliceAt c id f)).head?=some p:=by
    simp [List.head?_map,hd,spliceAt,pc]
  exact ((global_reach_iff reg N).mp
    (fact_head_reach J (by simpa) h (by
      rw [←List.map_dropLast];exact List.mem_map_of_mem qmem))).2

#print axioms block_reach
#print axioms changed_external_reach
#print axioms noncore_external_head
#print axioms true_spliced_proper_bound
end LogicUnity.CrossRepo.DotIClosureRelativeReach
