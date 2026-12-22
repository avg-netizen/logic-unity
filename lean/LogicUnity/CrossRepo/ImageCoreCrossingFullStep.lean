import LogicUnity.CrossRepo.ImageCoreCrossingRootArray

/-!
# Uniform tests for the whole last-cut branch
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

open ImageCoreLeastFailParamBounds

/-- A root obstruction on one fixed adjacent triple. The support H
is arbitrary and the starting points can be required to lie in any
tail of the same limit r. -/
def EdgeArrays (a : Ω) : Prop :=
  ∃ r y z, ∃ link : Bool, a < r ∧ r ≤ S ∧ Reach r S ∧ (∀ x, ¬x ⋖ r) ∧
    Pin a y ∧ y ⋖ z ∧ (link = false → y = stepUp reg a) ∧
    ∀ t < r, ∀ H, ∀ m : ℕ, ∃ W : ℕ → Ω → Ω,
      (∀ i < m, EdgeColumn reg link a y z r t (W i) ∧
        Copy a H (W i) ∧ ∀ x ∈ H, W i x < S) ∧
      ∀ i j, i < j → j < m → EdgePair link a y z (W i) (W j)

theorem LastCut.edge_arrays (s : LastCut a S) (n : ¬Covers (stepUp reg a) S) :
    EdgeArrays reg a := by
  obtain ⟨U,v⟩ := minimalSigned_iff.mp (s.covers reg)
  obtain ⟨y,z,g,i,e,k,w⟩ := s.select_edge reg n v.free.1
  have t := (v.free.1.cut_up reg s.lt s.cut).1
  have m : ¬RigidOver a a := fun r =>
    n ((signed_step_iff_limit reg).mpr ⟨_,v.free.1,v.free.1.rigid r⟩)
  have l := v.free.roof_limit reg m
  exact ⟨_,_,_,_,t,imageRoof_le reg _ _,s.roof_reach reg v.free.1 t l,l,i,e,k,
    fun _ h H u => array_of_idempotent v.idem (EdgePair g a y z)
      (w.mono fun _ j => j.2) (fun _ _ => v.free.1.keep_edge reg) u _
      ((s.edge_columns reg n v.free i e w h).and (v.free.1 H))⟩

/-- The boundary may depend on the support. Only rows meeting
both [b,c) and [c,infinity) have to be checked. -/
def Repair (b : Ω) (F : Finset Ω) : Prop :=
  ∃ c, b < c ∧ c < S ∧ ∃ f, Copy b F f ∧ (∀ x ∈ F, f x < S) ∧
    (∀ z ∈ F, c ≤ z → c ≤ f z) ∧
    (∀ xs l, SplitRow F b c xs l → ¬Changed c xs l id f)

theorem LastCut.repair_iff (s : LastCut a S) (ab : a ≤ b) (k : b < S) :
    Covers (stepUp reg b) S ↔ ∀ F, b ∈ F → (∀ z ∈ F, a ≤ z) → Repair reg b F := by
  constructor
  · intro h F i _
    obtain ⟨f,j,u⟩ := h F
    have l := (cov_step reg b).1
    have p := j.2.1 _ i l
    have m := (le_of_not_gt fun t => (cov_step reg b).2 k t).lt_of_ne
      (fun e => stageOneI_not_covBy reg (e ▸ cov_step reg b))
    refine ⟨_,l,m,f,copy_param j l.le,u,?_,?_⟩
    · intro z r q
      exact le_of_not_gt fun x => (cov_step reg b).2
        (p.symm.trans_lt (j.1 _ i _ r (l.trans_le q))) x
    intro xs l r g
    apply g
    have eq : xs.map (spliceAt (stepUp reg b) id f) = xs.map f := by
      apply List.map_congr_left
      intro x ix
      unfold spliceAt
      split
      next xk => exact (j.2.1 _ (r.mem _ ix) xk).symm
      rfl
    rw [eq]
    exact j.2.2 xs l r.mem
  intro h
  by_contra! n
  obtain ⟨F,d⟩ := (s.denied_iff reg ab).mp n
  obtain ⟨_,l,u,_,j,w,p,e⟩ := h _ d.1 d.2.1
  obtain ⟨_,_,r,k⟩ := d.error reg l u j w p
  exact e _ _ r k

theorem LastCut.least_step (s : LastCut a S) (g : S < K) :
    ∃ b, a ≤ b ∧ b < S ∧ Covers b S ∧ ¬Covers (stepUp reg b) S := by
  obtain ⟨b,m,t,h,_⟩ := exists_covBy_leastFailParamI reg g
  have k := m.1.trans (leastFailParamI_lt_stageOneI reg g)
  have e := le_covBy_pred_of_covers reg g m (s.covers reg)
  have j := ((le_of_not_gt fun z => (cov_step reg b).2 m.1 z).antisymm
    (le_of_not_gt fun z => m.2 (cov_step reg b).1 z))
  exact ⟨b,e,k,t,j.symm ▸ h⟩

theorem LastCut.all_steps (s : LastCut a S) :
    S = K ↔ ∀ b, a ≤ b → b < S → Covers b S →
      ∀ F, b ∈ F → (∀ z ∈ F, a ≤ z) → Repair reg b F := by
  refine ⟨fun e b i k _ => (s.repair_iff reg i k).mp ?_,fun h => ?_⟩
  · intro F
    obtain ⟨_,m,t⟩ := (stageOneI_eq_leastCoreI_iff reg).mp e F
    exact ⟨_,copy_param m (le_of_not_gt fun l => (cov_step reg b).2 k l),t⟩
  exact (stageOneI_le_leastCoreI reg).eq_of_not_lt fun g => by
    obtain ⟨_,i,k,w,n⟩ := s.least_step reg g
    exact n ((s.repair_iff reg i k).mpr (h _ i k w))

#print axioms LastCut.edge_arrays
#print axioms LastCut.repair_iff
#print axioms LastCut.least_step
#print axioms LastCut.all_steps

end LogicUnity.CrossRepo.ImageCoreCofinalLift
