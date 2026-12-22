import LogicUnity.CrossRepo.ImageCoreCrossingRootChoice

/-!
# Every limit of signed starts at a last cut reaches the entire stage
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

open Filter
variable {U V : Ultrafilter (Ω → Ω)}

theorem LastCut.path_test (v : LastCut a S) (k : t < S) :
    ∃ F, ∀ f, Copy O F f → f a ≤ t → Threaded (f a) t := by
  obtain ⟨d,h,u⟩ := guarded_below reg k
  let y := max a d
  obtain ⟨G,_,_,r⟩ := (v.threaded (b:=y) (le_max_left ..) (max_lt v.lt h)).guard
  obtain ⟨H,_,j⟩ := u.later reg (show d ≤ y from le_max_right ..)
  exact ⟨G ∪ H,fun f c l => (r _ _ (posCopy_of_copy (copy_mono_subset c
    Finset.subset_union_left))).trim l (j _ (copy_mono_subset c Finset.subset_union_right))⟩

/-- Cofinality in the possible starts, with an arbitrary finite
support, gives reach all the way to S. -/
theorem LastCut.reach_limit (v : LastCut a S) (ab : a < b) (bs : b ≤ S)
    (w : ∀ t < b, ∀ F, ∃ f, Copy O F f ∧ t < f a ∧ f a < b) :
    Reach b S := by
  apply reaches_stage reg bs
  intro z bz zs
  refine reach_of_heads ab (bz.trans (cov_step reg z).1.le) ?_
  intro t tb
  obtain ⟨F,h⟩ := v.path_test reg zs
  obtain ⟨f,c,l,u⟩ := w t tb F
  exact ⟨_,l,u,(h f c (u.le.trans bz)).past reg (u.trans_le bz)⟩

theorem LastCut.bound_reach (v : LastCut a S) (n : ¬Covers (stepUp reg a) S)
    (u : StartBound reg a b) : Reach b S := by
  refine v.reach_limit reg (u.above reg (v.guard reg)) (u.le_stage reg) ?_
  intro t tb F
  obtain ⟨p,l,w⟩ := (not_preceded_iff b).mp (v.bound_limit reg n u) _ tb
  obtain ⟨G,_,h⟩ := u.bound
  obtain ⟨f,c,k,e⟩ := u.move reg w (F ∪ G)
  exact ⟨_,copy_mono_subset c Finset.subset_union_left,l.trans_le e,
    h _ (copy_mono_subset c Finset.subset_union_right) (fun _ j => k _ (Finset.mem_union_right _ j))⟩

theorem LastCut.force_reach (v : LastCut a S) (n : ¬Covers (stepUp reg a) S)
    (u : StartBound reg a b) (k : b < S) :
    ∃ H, ∀ f, Copy O H f → (∀ x ∈ H, f x < S) → Reach (f a) S := by
  obtain ⟨G,_,h⟩ := u.bound
  obtain ⟨F,j⟩ := v.path_test reg k
  refine ⟨F ∪ G,fun f c w => ?_⟩
  have p := h _ (copy_mono_subset c Finset.subset_union_right)
    (fun _ i => w _ (Finset.mem_union_right _ i))
  exact (j _ (copy_mono_subset c Finset.subset_union_left) p.le).reach.trans (v.bound_reach reg n u)

theorem LastCut.roof_reach (v : LastCut a S) (w : SignedLimit r S U)
    (h : a < imageRoof reg U a) (l : ∀ z, ¬z ⋖ imageRoof reg U a) :
    Reach (imageRoof reg U a) S := by
  refine v.reach_limit reg h (imageRoof_le reg _ _) ?_
  intro t k F
  obtain ⟨p,u,e⟩ := (not_preceded_iff _).mp l _ k
  obtain ⟨_,⟨c,_⟩,m,j⟩ := ((w F).and ((imageRoof_high reg e).and (w.roof_low reg a))).exists
  exact ⟨_,copy_lower_parameter c (botI_le reg _),u.trans_le m,j⟩

theorem LastCut.roof_path (v : LastCut a S) (w : SignedLimit r S U)
    (h : a < imageRoof reg U a) (l : ∀ z, ¬z ⋖ imageRoof reg U a)
    (k : imageRoof reg U a < S) :
    ∀ᶠ f in U.toFilter, Threaded (f a) (imageRoof reg U a) ∧ Reach (f a) S := by
  obtain ⟨F,j⟩ := v.path_test reg k
  refine ((w F).and (w.roof_low reg a)).mono fun _ p => ?_
  have g := j _ (copy_lower_parameter p.1.1 (botI_le reg _)) p.2.le
  exact ⟨g,g.reach.trans (v.roof_reach reg w h l)⟩

#print axioms LastCut.path_test
#print axioms LastCut.reach_limit
#print axioms LastCut.bound_reach
#print axioms LastCut.force_reach
#print axioms LastCut.roof_reach
#print axioms LastCut.roof_path

end LogicUnity.CrossRepo.ImageCoreCofinalLift
