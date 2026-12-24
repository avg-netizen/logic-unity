import LogicUnity.CrossRepo.DotIClosureRelativeReachCut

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
variable {p q r d z b c a t : Ω} {xs zs : List Ω} {l k : ℕ}
variable {F : Finset Ω} {U : Ultrafilter (Ω→Ω)}

/-- New one-sided rigidity: the exact reach boundary of any noncore
p≤b must stay on its own high side under EVERY signed b-limit.
A finite positive obstruction at the boundary suffices. No map
needs to preserve semantic Reach forward. -/
theorem boundary_event_high (v:SignedLimit b S U) (N:¬PosCoreI p) (pb:p≤b) :
    ∀ᶠ f in U.toFilter,reachBound reg p≤f (reachBound reg p) := by
  classical
  let B:=reachBound reg p
  have ⟨pB,stop⟩:=reachBound_global_mem reg N
  have Nlocal:¬Local p p B:=fun K=>stop ⟨pB.le,K⟩
  unfold Local at Nlocal
  push Not at Nlocal
  obtain ⟨G,small,W⟩:=Nlocal
  refine (v (insert B G)).mono ?_
  intro f H
  by_contra! short
  have cp:PosCopy p G f:=posCopy_of_copy (copy_param
    (copy_mono_subset H.1 (Finset.subset_insert _ _)) pb)
  have high (x) (hx:x∈G): f x<f B :=
    H.1.1 _ (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_self _ _) (small _ hx)
  by_cases fp:f B≤p
  · obtain ⟨x,hx,L⟩:=W f cp
    exact (high x hx).trans_le fp |>.not_ge L
  have R:Reach p (f B):=(global_reach_iff reg N).mpr ⟨(not_le.mp fp).le,short⟩
  obtain ⟨g,K,L⟩:=R.2 (G.image f) (by
    intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact high x hx)
  have sub (x) (hx:x∈G):f x∈G.image f:=Finset.mem_image_of_mem _ hx
  obtain ⟨x,hx,Q⟩:= W (g∘f) (posCopy_comp le_rfl cp sub K)
  exact (L _ (sub _ hx)).not_ge Q

theorem boundary_all_high (v:SignedLimit b S U) (N:¬PosCoreI p) (pb:p≤b)
    (Bq:reachBound reg p≤q) :
    ∀ᶠ f in U.toFilter,reachBound reg p≤f q := by
  rcases Bq.eq_or_lt with e|e
  · exact e ▸ boundary_event_high reg v N pb
  exact ((boundary_event_high reg v N pb).and (v.preserve_lt reg e)).mono
    fun _ J=>J.1.trans J.2.le

/-- The whole bounded component containing a noncore eligible
parameter finishes strictly inside S. -/
theorem component_internal (v:SignedLimit b S U) (N:¬PosCoreI b) (bs:b<S) :
    ∃ r,RelativeRoot r ∧ Reach r b ∧ b<reachBound reg r ∧ reachBound reg r<S := by
  obtain ⟨R,H⟩:=relativeRoot_spec N
  let r:=relativeRoot b N
  have C:Covers r S:=fun F=>by
    obtain ⟨f,J,B⟩:= (v F).exists
    exact ⟨f,copy_param J H.1,B⟩
  have no:¬Reach r S:=fun P=>R.1 (posCore_of_reach_cover reg P C)
  have le:=reachBound_global_le reg R.1 (H.1.trans bs.le) no
  have lt:reachBound reg r<S:=le.lt_of_ne (fun e=>by
    obtain ⟨m,_,Q⟩:=exists_global_reachMax reg R.1
    exact stageOneI_not_covBy reg (e ▸ Q))
  exact ⟨r,R,H,((global_reach_iff reg R.1).mp H).2,lt⟩

/-- Every noncore head strictly before the end of a maximal
bounded component has a reach boundary no later than that end;
heads before the root stop already at the root. -/
theorem component_bounds (R:RelativeRoot r) (N:¬PosCoreI p)
    (pc:p<reachBound reg r) :
    reachBound reg p≤reachBound reg r ∧ (p<r → reachBound reg p≤r) := by
  have prior (pr:p<r):reachBound reg p≤r:=reachBound_global_le reg N pr.le (R.2 p pr N)
  exact ⟨(lt_or_ge p r).elim (fun pr=>(prior pr).trans (reachBound_global_mem reg R.1).1.le)
    (fun rp=>global_laminar reg R.1 rp pc),prior⟩

#print axioms boundary_event_high
#print axioms boundary_all_high
#print axioms component_internal
#print axioms component_bounds
end LogicUnity.CrossRepo.DotIClosureRelativeReach
