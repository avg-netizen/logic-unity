import LogicUnity.CrossRepo.ImageCoreCrossingSignedArrays

/-!
# Shifts with prescribed direction and high images arbitrarily late in the stage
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

/-- The translated diagram is entirely inside the stage, and
the external part may be required to lie above an arbitrary t. -/
def InternalDiagram (a b c t : Ω) (F : Finset Ω) (f : Ω → Ω) : Prop :=
  Copy b F f ∧ ∀ x ∈ F, a ≤ f x ∧ f x < S ∧ (c ≤ x → c ≤ f x) ∧ (S ≤ x → t < f x)

def LowerShift (up : Bool) (b c : Ω) (F : Finset Ω) (f g : Ω → Ω) : Prop :=
  if up then f b < g b else ∀ z ∈ F, z < c → g z < f b

def OrderedSplice (c : Ω) (F : Finset Ω) (f g : Ω → Ω) : Prop :=
  ∀ x ∈ F, x < c → ∀ y ∈ F, c ≤ y → f x < g y

theorem SignedLimit.external (v : SignedLimit b S U) (k : t < S) (l : S ≤ x) :
    ∀ᶠ f in U.toFilter, t < f x := by
  have h := v.pull_lt reg k
  exact ((v.pull_high reg h le_rfl).and (v.preserve_lt reg (h.trans_le l))).mono
    fun _ j => j.1.trans_lt j.2

theorem BlockSplit.internal_diagrams (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (s : LastCut a S) (n : DeniedStep reg a b F) (k : t < S) :
    ∀ᶠ f in U.toFilter, InternalDiagram reg a b c t F f := by
  obtain ⟨H,i,j⟩ := s.guard reg
  have e : ∀ᶠ f in U.toFilter, ∀ x ∈ F, S ≤ x → t < f x := by
    refine (eventually_all_finset F).mpr ?_
    intro x _
    by_cases h : S ≤ x
    · exact (v.external reg k h).mono fun _ r _ => r
    exact Eventually.of_forall fun _ l => (h l).elim
  have l : F ⊆ F ∪ H := Finset.subset_union_left
  have m : H ⊆ F ∪ H := Finset.subset_union_right
  refine ((v (F ∪ H)).and ((u.event_high reg F).and e)).mono ?_
  rintro f ⟨⟨w,r⟩,p,h⟩
  have y := j f (copy_param (copy_mono_subset w m) (botI_le reg _))
  refine ⟨copy_mono_subset w l,fun x q => ⟨?_,r _ (l q),p _ q,h _ q⟩⟩
  exact (n.2.1 _ q).eq_or_lt.elim (fun z => y.trans_eq (congrArg f z))
    (fun z => y.trans (w.1 _ (m i) _ (l q) z).le)

theorem BlockSplit.direction (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (s : LastCut a S) (ab : a ≤ b) (F : Finset Ω) :
    ∃ up : Bool, (if up then c = stepUp reg b else a < b ∧ ∀ z, ¬z ⋖ b) ∧
      ∀ᶠ f in U.toFilter, LowerShift up b c F id f := by
  rcases u.moves with ⟨h,w⟩|h
  · exact ⟨true,h,w⟩
  have e := h b u.lt
  have i := ab.lt_of_ne fun eq => by
    subst b
    have w := (v.cut_up reg s.lt s.cut).2
    obtain ⟨_,k,m⟩ := (e.and (v.pull_high reg (w.trans_lt s.lt) w.le)).exists
    exact k.not_ge m
  have lim (z) : ¬z ⋖ b := by
    intro j
    obtain ⟨_,r,k,m⟩ := (e.and (Eventually.and (v.fix_before reg j.1)
      (v.preserve_lt reg j.1))).exists
    exact j.2 (k.symm.trans_lt m) r
  refine ⟨false,⟨i,lim⟩,(eventually_all_finset F).mpr ?_⟩
  intro z _
  by_cases t : z < c
  · exact (h _ t).mono fun _ l _ => l
  exact Eventually.of_forall fun _ l => (t l).elim

theorem SignedLimit.keep_lower (v : SignedLimit b S U) {up : Bool}
    (k : LowerShift up b c F f g) :
    ∀ᶠ h in U.toFilter, LowerShift up b c F (h ∘ f) (h ∘ g) := by
  cases up
  · simp only [LowerShift,Bool.false_eq_true,if_false] at k ⊢
    refine (eventually_all_finset F).mpr ?_
    intro z i
    by_cases j : z < c
    · exact (v.preserve_lt reg (k _ i j)).mono fun _ h _ => h
    exact Eventually.of_forall fun _ l => (j l).elim
  exact v.preserve_lt reg k

theorem SignedLimit.keep_order (v : SignedLimit b S U)
    (k : OrderedSplice c F f g) :
    ∀ᶠ h in U.toFilter, OrderedSplice c F (h ∘ f) (h ∘ g) := by
  refine (v (F.image f ∪ F.image g)).mono ?_
  intro _ j x i p y m l
  exact j.1.1 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f i)) _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem g m)) (k x i p y m l)

#print axioms SignedLimit.external
#print axioms BlockSplit.internal_diagrams
#print axioms BlockSplit.direction
#print axioms SignedLimit.keep_lower
#print axioms SignedLimit.keep_order

end LogicUnity.CrossRepo.ImageCoreCofinalLift
