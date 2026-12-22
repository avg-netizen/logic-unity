import LogicUnity.CrossRepo.ImageCoreCrossingMove
import LogicUnity.CrossRepo.ImageCoreCofinalLiftFixedPoint

/-!
# Lowering the endpoint suffices at an arbitrary cut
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

include reg

/-- A response mapping a finite initial diagram across the cut can be
capped there. Only the descending direction on terminal facts is needed. -/
theorem Cut.cap (c : Cut a) (v : PosCopy a F f)
    (top : ∀ x ∈ F, x ≤ d) (up : a ≤ f d) (low : ∀ x ∈ F, x < d → f x < a) :
    ∃ g, PosCopy a F g ∧ g d = a ∧ ∀ x ∈ F, g x ≤ a := by
  let H := (F.erase d).image f
  have bound (x) (i : x ∈ H) : x < a := by
    obtain ⟨y,k,rfl⟩ := Finset.mem_image.mp i
    obtain ⟨e,j⟩ := Finset.mem_erase.mp k
    exact low _ j ((top _ j).lt_of_ne e)
  have sub (x) (i : x ∈ F) : f x ∈ insert (f d) H := by
    rcases (top _ i).lt_or_eq with l|rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_erase.mpr ⟨l.ne,i⟩))
    exact Finset.mem_insert_self _ _
  have test : Tests H (f d) a := fun _ _ t =>
    ⟨t.1,c.descend reg le_rfl up (fun _ i => bound _ (t.1 _ i)) t.2⟩
  have w := test.endpoint (fun _ i => (bound _ i).trans_le up) bound
  refine ⟨endpoint (f d) a ∘ f,posCopy_comp le_rfl v sub (posCopy_mono_param up w),
    endpoint_eq,?_⟩
  intro x i
  rcases (top _ i).lt_or_eq with e|rfl
  · rw [Function.comp_apply,endpoint_fix ((low _ i e).trans_le up)]
    exact (low _ i e).le
  exact endpoint_eq.le

/-- There is no first immovable coordinate strictly above a cut. -/
theorem Cut.force {B : Finset Ω → (Ω → Ω) → Prop} (c : Cut a) (v : CopyClass a B)
    (free : ∀ F, ∃ f, B F f) (u : ∃ d, HoldsUp a B d) : HoldsUp a B a := by
  let A := {d | HoldsUp a B d}
  let d := wellFounded_lt.min A u
  have t : HoldsUp a B d := wellFounded_lt.min_mem A u
  have lower (x) (l : x < d) : ¬HoldsUp a B x := fun h => wellFounded_lt.not_lt_min A h l
  have split := v.first_split free t lower
  rcases lt_trichotomy a d with ad|ad|ad
  · have step := cov_step reg d
    have h : Pin a d := by
      refine ⟨_,(triple_iff ad step.1).mpr ?_⟩
      intro F _ low
      obtain ⟨f,k,b,r⟩ := split F
      obtain ⟨g,w,e,z⟩ := c.cap reg (v.positive k)
        (fun _ i => le_of_not_gt (fun q => step.2 q (low _ i))) b r
      exact ⟨g,w,e,fun _ i => (z _ i).trans_lt (ad.trans step.1)⟩
    obtain ⟨f,k,b,r⟩ := split {a,d,stepUp reg d}
    have j := (v.positive k).2.2 [a,d,stepUp reg d] 1 (by simp) (h.at_succ step)
    exact (b.not_gt (c j (by simp) ⟨f a,by simp,r _ (by simp) ad⟩ (f d) (by simp))).elim
  · exact (congrArg (HoldsUp a B) ad).mpr t
  obtain ⟨f,k,b,_⟩ := split {d}
  exact (b.not_gt (((v.positive k).2.1 _ (by simp) ad).trans_lt ad)).elim

theorem Cut.lower {B : Finset Ω → (Ω → Ω) → Prop} (c : Cut a) (v : CopyClass a B)
    (move : ∀ F, ∃ f, B F f ∧ f a < a) :
    ∀ F, ∃ f, B F f ∧ ∀ x ∈ F, f x < a := by
  intro F
  by_contra! bad
  have free (G) : ∃ f, B G f := (move G).imp fun _ j => j.1
  obtain ⟨f,k⟩ := free F
  obtain ⟨x,i,_⟩ := bad f k
  have ne : F.Nonempty := ⟨_,i⟩
  have held : HoldsUp a B (F.max' ne) := by
    refine ⟨F,F.max'_mem ne,?_⟩
    intro g j
    obtain ⟨x,i,b⟩ := bad g j
    rcases (F.le_max' x i).lt_or_eq with e|e
    · exact b.trans ((v.positive j).1 _ i _ (F.max'_mem ne) e).le
    rwa [← e]
  obtain ⟨G,_,t⟩ := c.force reg v free ⟨_,held⟩
  obtain ⟨g,w,m⟩ := move G
  exact m.not_ge (t _ w)

theorem Cut.signed_iff (c : Cut a) :
    CoreI a ↔ ∀ F, ∃ f, Copy a F f ∧ f a < a := by
  refine ⟨?_,c.lower reg (signed_class a)⟩
  intro t F
  obtain ⟨f,h,k⟩ := t (insert a F)
  exact ⟨f,copy_mono_subset h (Finset.subset_insert _ _),k _ (Finset.mem_insert_self _ _)⟩

theorem signed_one (c : Cut S) :
    S = K ↔ ∀ F, ∃ f, Copy S F f ∧ f S < S :=
  (stageOneI_eq_leastCoreI_iff reg).trans (c.signed_iff reg)

#print axioms Cut.cap
#print axioms Cut.force
#print axioms Cut.lower
#print axioms Cut.signed_iff
#print axioms signed_one

end LogicUnity.CrossRepo.ImageCoreCofinalLift
