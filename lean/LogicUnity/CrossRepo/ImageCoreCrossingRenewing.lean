import LogicUnity.CrossRepo.ImageCoreCrossingZetaStep
import LogicUnity.CrossRepo.ImageCoreCrossingGreatestCut

/-!
# Increasing active witnesses force all finite iterations of the zeta step
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
open ImageCoreOrdinal
open Ordinal
open scoped Ordinal
variable {α β γ : Ordinal.{u}}

/-- Linked triples with a fixed first point and disjoint successive
tails can be found up to b. -/
def Renewing (a b : Ω) :=
  a < b ∧ ∀ t < b, ∃ c x y z, t < c ∧ z < b ∧ Fact [a,c,x] 1 ∧ Fact [x,y,z] 1

noncomputable def zetaOmega : Ordinal.{u} := ⨆ j : ℕ, nextZeta^[j] 0

theorem zetaZero_lt_zetaOmega : zetaZero.{u} < zetaOmega := by
  have j := Ordinal.le_iSup (fun k : ℕ => nextZeta^[k] (0 : Ordinal.{u})) 2
  simpa only [zetaOmega,Function.iterate_succ_apply',Function.iterate_zero_apply,nextZeta_zero] using
    (lt_nextZeta _).trans_le j

theorem FullForces.adjoin (v : FullForces reg α a F) (lo : ∀ t ∈ F, t < b)
    (h : Fact [a,b,x] 1) (w : Fact [x,y,z] 1) :
    FullForces reg (nextZeta α) a (F ∪ {b,x,y,z}) := by
  let G := F ∪ {b,x,y,z}
  have m : F ⊆ G := Finset.subset_union_left
  have i : a ∈ G := m v.1
  have j : b ∈ G := by simp [G]
  refine ⟨i,fun f k => ?_⟩
  have u : FullForces reg α (f a) (F.image f) := by
    refine ⟨Finset.mem_image_of_mem f v.1,fun g e => ?_⟩
    exact v.2 (g ∘ f) (posCopy_comp le_rfl (posCopy_mono_subset k m)
      (fun _ q => Finset.mem_image_of_mem f q) e)
  have r : Wide reg (f a) (f b) := wide_of_active_roof reg
    (c:=f x) (d:=f y) (k.2.2 [a,b,x] 1 (by simp [v.1]) h)
      ⟨f z,k.2.2 [x,y,z] 1 (by simp) w⟩
  apply u.step reg r
  intro t ht
  obtain ⟨t,l,rfl⟩ := Finset.mem_image.mp ht
  exact k.1 _ (m l) _ j (lo _ l)

include reg in
theorem Renewing.witness (v : Renewing a b) (j : ℕ) :
    ∃ H, (∀ x ∈ H, a ≤ x ∧ x < b) ∧ FullForces reg (nextZeta^[j] 0) a H := by
  induction j with
  | zero => exact ⟨{a},by simp [v.1],FullForces.zero reg a⟩
  | succ j ih =>
    obtain ⟨F,k,w⟩ := ih
    have n : F.Nonempty := ⟨a,w.1⟩
    obtain ⟨c,x,y,z,t,l,h,u⟩ := v.2 _ (k _ (F.max'_mem n)).2
    rw [Function.iterate_succ_apply']
    refine ⟨_,?_,w.adjoin reg (fun _ i => (F.le_max' _ i).trans_lt t) h u⟩
    obtain ⟨ac,cx⟩ := triple_shape h
    obtain ⟨xy,yz⟩ := triple_shape u
    intro r i
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with i|rfl|rfl|rfl|rfl
    exacts [k _ i,⟨ac.le,cx.trans (xy.trans (yz.trans l))⟩,⟨(ac.trans cx).le,xy.trans (yz.trans l)⟩,
      ⟨(ac.trans (cx.trans xy)).le,yz.trans l⟩,⟨(ac.trans (cx.trans (xy.trans yz))).le,l⟩]

include reg in
theorem Renewing.depth (v : Renewing a b) : FullDepth reg zetaOmega a := by
  refine FullDepth.sup reg fun j => ?_
  obtain ⟨H,_,k⟩ := v.witness reg j
  exact k.2 id (posCopy_of_copy (copy_id _ _))

#print axioms zetaZero_lt_zetaOmega
#print axioms FullForces.adjoin
#print axioms Renewing.witness
#print axioms Renewing.depth

end LogicUnity.CrossRepo.ImageCoreCofinalLift
