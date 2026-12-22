import LogicUnity.CrossRepo.ImageCoreCrossingLastCut

/-!
# Signed and positive pasting at arbitrary limits of cuts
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

open ImageCoreSignedRestart

/-- The cut only has to separate the two finite blocks and their
images. The terminal test is required just on the lower support. -/
theorem Cut.join (c : Cut a)
    (low : ∀ x ∈ F, x < a) (high : ∀ x ∈ H, a ≤ x) (up : ∀ x ∈ H, a ≤ f x)
    (test : ∀ x ∈ H, TerminalType F x = TerminalType F (f x)) (u : Copy r H f) :
    Copy a (F ∪ H) (fun x => if x < a then x else f x) := by
  apply copy_splice_of_mixedFactPreserved low high u
    (fun _ i _ j => (low _ i).trans_le (up _ j))
  let g (x) := if x < a then x else f x
  have left {x} (w : x < a) : g x = x := if_pos w
  have right {x} (i : x ∈ F ∪ H) (w : a ≤ x) : a ≤ g x := by
    have ih := (Finset.mem_union.mp i).resolve_left (fun j => w.not_gt (low _ j))
    exact (up _ ih).trans_eq (if_neg (high _ ih).not_gt).symm
  intro zs l sub _ n lo hi
  change Fact zs l ↔ Fact (zs.map g) l
  obtain ⟨x,i,xl⟩ := lo
  by_cases all : ∀ y ∈ zs.dropLast, y < a
  · have ne : zs ≠ [] := by intro e; simp [e] at n
    have bound : a ≤ zs.getLast ne := by
      obtain ⟨y,j,t⟩ := hi
      rw [← List.dropLast_append_getLast ne] at j
      rcases List.mem_append.mp j with k|k
      · exact (t.not_gt (all _ k)).elim
      exact t.trans_eq (List.mem_singleton.mp k)
    have eq : zs.dropLast.map g = zs.dropLast :=
      (List.map_congr_left (g:=id) (fun _ i => left (all _ i))).trans (List.map_id _)
    have j := (Finset.mem_union.mp (sub _ (List.getLast_mem ne))).resolve_left
      (fun w => bound.not_gt (low _ w))
    have m (z) (i : z ∈ zs.dropLast) : z ∈ F := (Finset.mem_union.mp
      (sub _ (List.mem_of_mem_dropLast i))).resolve_right (fun w => (all z i).not_ge (high _ w))
    have h : Fact (zs.dropLast ++ [zs.getLast ne]) l ↔
        Fact (zs.dropLast ++ [f (zs.getLast ne)]) l := by
      have e := congrFun (congrFun (test _ j) zs.dropLast) l
      exact (and_iff_right m).symm.trans ((iff_of_eq e).trans (and_iff_right m))
    rw [List.dropLast_append_getLast ne] at h
    refine h.trans ?_
    have b : g (zs.getLast ne) = f (zs.getLast ne) := if_neg bound.not_gt
    conv_rhs => rw [← List.dropLast_append_getLast ne,List.map_append,eq,List.map_singleton,b]
  push Not at all
  obtain ⟨y,j,t⟩ := all
  have lt : g x < a := (left xl).trans_lt xl
  exact iff_of_false
    (fun h => t.not_gt (c h n ⟨_,i,xl⟩ _ j))
    (fun h => (right (sub _ (List.mem_of_mem_dropLast j)) t).not_gt
      (c h (by simpa using n) ⟨_,List.mem_map_of_mem i,lt⟩ _
        (by rw [← List.map_dropLast]; exact List.mem_map_of_mem j)))

theorem CutLimit.positive (v : CutLimit d) (h : CofinalSignedCopy reg d) : PosCoreI d := by
  intro A
  let F := A.filter (· < d)
  let G := A.filter (d ≤ ·)
  have lo (x) (i : x ∈ F) := (Finset.mem_filter.mp i).2
  have hi (x) (i : x ∈ G) := (Finset.mem_filter.mp i).2
  have sub : A ⊆ F ∪ G := fun x i => by simp [F,G,i,lt_or_ge x d]
  obtain ⟨q,b,u,k⟩ := v.tests reg lo
  obtain ⟨f,j,w⟩ := h G hi q b
  have p : PosCopy d G f :=
    ⟨j.1,fun _ i l => (l.not_ge (hi _ i)).elim,(posCopy_of_copy j).2.2⟩
  have r := Cut.paste v.cut lo hi (fun _ i _ m => (u _ i).trans (w _ m).1) p
    (fun _ i => k _ _ (w _ i).1.le ((w _ i).2.le.trans (hi _ i)))
  refine ⟨_,posCopy_mono_subset r sub,?_⟩
  intro x i
  split
  · assumption
  exact (w _ (Finset.mem_filter.mpr ⟨i,le_of_not_gt (by assumption)⟩)).2

#print axioms Cut.join
#print axioms CutLimit.positive

end LogicUnity.CrossRepo.ImageCoreCofinalLift
