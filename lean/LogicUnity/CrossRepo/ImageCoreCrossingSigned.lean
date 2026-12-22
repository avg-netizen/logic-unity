import LogicUnity.CrossRepo.ImageCoreCrossingTail

/-!
# Exact separation of signed obstructions at the least positive core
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

theorem HighLoss.single_bound (v : HighLoss D F G) :
    ∃ b < D, NoSignedCopyIn reg b D G := by
  by_contra! u
  obtain ⟨_,_,_,k⟩ := holes_of_loss v u
  exact (cut_limit_D reg).no_holes reg k

theorem high_loss_exact :
    (∃ F, HighLoss D F G) ↔
    (∀ y ∈ G, D ≤ y) ∧ ∃ b < D, NoSignedCopyIn reg b D G := by
  constructor
  · rintro ⟨F,h⟩
    exact ⟨h.2.1,HighLoss.single_bound reg h⟩
  rintro ⟨k,b,m,h⟩
  exact ⟨{b},highLoss_singleton_of_noSignedCopyIn reg m k h⟩

theorem cofinal_iff_no_high_loss :
    CofinalSignedCopy reg D ↔ ∀ F G, ¬HighLoss D F G := by
  constructor
  · intro u F G v
    obtain ⟨_,_,_,k⟩ := cofinal_holes u v
    exact (cut_limit_D reg).no_holes reg k
  intro u G hi b bd
  by_contra! no
  have k : NoSignedCopyIn reg b D G := by
    intro g t s
    obtain ⟨x,i,e⟩ := no g t
    exact (e (s _ i).1).not_gt (s _ i).2
  exact u _ _ (highLoss_singleton_of_noSignedCopyIn reg bd hi k)

include reg in
/-- At a cut limit, every recurrent sign is forced by the signed
lowering of the single endpoint with arbitrary lower parameters. -/
theorem CutLimit.closed_of_core (H0 : CutLimit d) (v : CoreI d) : ClosedHead d a := by
  intro xs l _ r
  obtain ⟨q,k,u,C⟩ := H0 xs.toFinset (fun _ i => r.below _ (List.mem_toFinset.mp i))
  let F := insert d (insert q xs.toFinset)
  obtain ⟨g,j,m⟩ := v F
  have i : d ∈ F := by simp [F]
  have b : q ∈ F := by simp [F]
  have p (x) (h : x ∈ xs) : x ∈ F := by simp [F,h]
  have s := (j.2.1 _ b k).symm.trans_lt (j.1 _ b _ i k)
  obtain ⟨y,_,h,t⟩ := r.above (m _ i)
  have w := Cut.descend reg C s.le h.le (fun _ z => u _ (List.mem_toFinset.mpr z)) t
  have e := j.2.2 (xs ++ [d]) l (fun _ z => (List.mem_append.mp z).elim (p _)
    (fun a => (List.mem_singleton.mp a).symm ▸ i))
  have eq : xs.map g = xs :=
    (List.map_congr_left (g:=id) (fun _ a => j.2.1 _ (p _ a) (r.below _ a))).trans (List.map_id _)
  rwa [e,List.map_append,eq,List.map_singleton]

theorem signed_exact : D = K ↔
    CofinalSignedCopy reg D ∧ ∀ p < D, ¬EscapeAt D p := by
  constructor
  · intro e
    have v : CoreI D := e.symm ▸ (leastCoreI_spec reg).2.2.1
    have s := (positive_le_signed reg).antisymm ((stageOneI_le_leastCoreI reg).trans_eq e.symm)
    refine ⟨s.symm ▸ signed_stage_cofinal reg,?_⟩
    intro p j k
    exact (escape_iff (leastPosCoreI_posCoreI reg) j).mp k
      ((cut_limit_D reg).closed_of_core reg v)
  rintro ⟨u,t⟩
  by_contra v
  rcases signed_gap reg ((leastPosCoreI_le_leastCoreI reg).lt_of_ne v) with ⟨F,G,h⟩|⟨_,p,i,h⟩
  · exact (cofinal_iff_no_high_loss reg).mp u F G h
  exact t p i h

theorem signed_at_D (e : S = D) :
    S = K ↔ ∀ p < D, ¬EscapeAt D p := by
  have v := signed_stage_cofinal reg
  rw [e] at v ⊢
  exact (signed_exact reg).trans (and_iff_right v)

#print axioms high_loss_exact
#print axioms cofinal_iff_no_high_loss
#print axioms CutLimit.closed_of_core
#print axioms signed_exact
#print axioms signed_at_D

end LogicUnity.CrossRepo.ImageCoreCofinalLift
