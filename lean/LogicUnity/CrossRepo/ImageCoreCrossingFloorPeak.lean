import LogicUnity.CrossRepo.ImageCoreCrossingFloorReach

/-!
# A limit point of signed starts with all positive upper diagrams in every tail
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

/-- The supremum of the minimal possible starts. It can be attained.
If it is internal, the starts near it can be chosen to reach S. -/
structure StartPeak (a p : Ω) : Prop where
  above : a < p
  upper : p ≤ S
  reach : Reach p S
  forced : ∀ t < p, Forces reg t a
  bounded : ∀ F, ∃ f, Copy O F f ∧ (∀ z ∈ F, f z < S) ∧ f a ≤ p
  near : ∀ t < p, ∀ F, ∃ f, Copy O F f ∧ (∀ z ∈ F, f z < S) ∧
    t < f a ∧ f a ≤ p ∧ (p < S → Reach (f a) S)

theorem LastCut.floor_above (v : LastCut a S) (n : ¬Covers (stepUp reg a) S)
    (w : StartFloor reg a b) : stepUp reg a < b := by
  obtain ⟨F,h⟩ := (no_step_iff reg v.cut (v.positive reg) v.lt).mp n
  obtain ⟨f,j,m,k,l⟩ := w.place reg (w.above reg (v.guard reg)) F
  have low (x) (i : x ∈ F) : a ≤ f x :=
    k.trans ((h.high _ i).eq_or_lt.elim (fun t => (congrArg f t).le)
      (fun t => (j.1 _ h.start _ i t).le))
  have r := (h.obstacle _ j (fun _ i => ⟨low _ i,m _ i⟩)).1
  exact (le_of_not_gt (fun t => (cov_step reg _).2 r t)).trans_lt l

theorem LastCut.peak (v : LastCut a S) (n : ¬Covers (stepUp reg a) S) :
    ∃ p, StartPeak reg a p := by
  obtain ⟨b,w⟩ := start_floor reg a
  have ab := v.floor_above reg n w
  have bs := w.le_stage reg
  by_cases h : ∀ x, ¬x ⋖ b
  · refine ⟨b,w.above reg (v.guard reg),bs,v.floor_limit reg w h,w.prior,?_,?_⟩
    · intro F
      obtain ⟨f,j,l,t⟩ := (not_forced_iff reg).mp w.free F
      exact ⟨_,j,l,t.le⟩
    intro t l F
    obtain ⟨x,tx,xb⟩ := (not_preceded_iff b).mp h _ l
    rcases bs.eq_or_lt with u|u
    · obtain ⟨f,j,m,k,e⟩ := w.place reg xb F
      exact ⟨_,j,m,tx.trans_le k,e.le,fun v => (v.ne u).elim⟩
    obtain ⟨f,j,m,k,e,r⟩ := v.floor_reach reg w u xb F
    exact ⟨_,j,m,tx.trans_le k,e.le,fun _ => r⟩
  push Not at h
  obtain ⟨p,e⟩ := h
  have ap := (cov_step reg a).1.trans_le (le_of_not_gt fun u => e.2 u ab)
  have us := bs.lt_of_ne fun q => stageOneI_not_covBy reg (q ▸ e)
  have r := v.floor_predecessor reg w e us
  have pick (F : Finset Ω) : ∃ f, Copy O F f ∧ (∀ x ∈ F, f x < S) ∧ f a = p := by
    obtain ⟨f,j,m,k,l⟩ := w.place reg e.1 F
    exact ⟨_,j,m,(k.eq_of_not_lt fun t => e.2 t l).symm⟩
  refine ⟨_,ap,(e.1.trans us).le,r,fun _ t => w.prior _ (t.trans e.1),?_,?_⟩
  · intro F
    obtain ⟨f,j,m,k⟩ := pick F
    exact ⟨_,j,m,k.le⟩
  intro t l F
  obtain ⟨f,j,m,k⟩ := pick F
  exact ⟨_,j,m,l.trans_eq k.symm,k.le,fun _ => by rwa [k]⟩

theorem StartPeak.tails (w : StartPeak reg a p) (v : LastCut a S) : UpperTails a p := by
  refine ⟨w.above,?_⟩
  intro t l G hi
  obtain ⟨H,_,_,j⟩ := (v.rooms reg hi).guard reg
  obtain ⟨f,k,_,t',u,_⟩ := w.near _ l H
  obtain ⟨_,_,_,_,r⟩ := j _ (posCopy_of_copy k)
  exact (r _ t').mono le_rfl u

theorem StartPeak.limit (w : StartPeak reg a p) (v : LastCut a S) (x) : ¬x ⋖ p := by
  intro e
  have h := (w.tails reg v).2 _ e.1 {a,stepUp reg a} (by simp [(cov_step reg a).1.le])
  obtain ⟨f,k,m,_⟩ := h
  exact e.2 ((k _ (by simp : a ∈ _)).1.trans_lt
    (m _ (by simp) _ (by simp) (cov_step reg a).1)) (k _ (by simp)).2

theorem StartPeak.unique (w : StartPeak reg a p) (u : StartPeak reg a q) (v : LastCut a S) :
    p = q := by
  have h {x y} (s : StartPeak reg a x) (t : StartPeak reg a y) : x ≤ y := by
    by_contra! l
    obtain ⟨z,r,b⟩ := (not_preceded_iff _).mp (s.limit reg v) _ l
    obtain ⟨H,_,m⟩ := s.forced _ b
    obtain ⟨f,k,i,j⟩ := t.bounded H
    exact r.not_ge ((m f k i).trans j)
  exact (h w u).antisymm (h u w)

#print axioms LastCut.floor_above
#print axioms LastCut.peak
#print axioms StartPeak.tails
#print axioms StartPeak.limit
#print axioms StartPeak.unique

end LogicUnity.CrossRepo.ImageCoreCofinalLift
