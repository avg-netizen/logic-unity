import LogicUnity.CrossRepo.ImageCoreCrossingForcedAge

/-!
# Both types of obstruction move beyond every fixed finitely forced depth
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

theorem HighForce.transfer (v : HighForce reg α) (c : (Set.Iio d).Countable)
    (h : CofinalSignedCopy reg d) (l : p < d) :
    ∃ r H, r ∈ H ∧ (∀ x ∈ H, p < x ∧ x < d) ∧
      ImageCoreOrdinal.Forces reg α r H ∧ position p + ω ^ α < position d := by
  obtain ⟨r,G,i,k⟩ := v _ c
  obtain ⟨f,j,s⟩ := h G (fun _ w => (i _ w).le) p l
  obtain ⟨t,u⟩ := s r k.1
  have e := k.image reg (posCopy_of_copy j)
  refine ⟨_,_,e.1,?_,e,((e.here reg).height reg t).trans_lt (position_strict u)⟩
  intro x w
  obtain ⟨z,b,rfl⟩ := Finset.mem_image.mp w
  exact s _ b

theorem HighForce.positive (v : HighForce reg α) (c : (Set.Iio d).Countable)
    (h : PosCoreI d) (l : p < d) :
    ∃ r H, r ∈ H ∧ (∀ x ∈ H, p < x ∧ x < d) ∧
      ImageCoreOrdinal.Forces reg α r H ∧ position p + ω ^ α < position d := by
  obtain ⟨r,G,i,k⟩ := v _ c
  obtain ⟨f,j,s⟩ := h (insert p G)
  have u := Finset.subset_insert p G
  have b (x) (w : x ∈ G) : p < f x ∧ f x < d :=
    ⟨(j.2.1 _ (Finset.mem_insert_self ..) l).symm.trans_lt
      (j.1 _ (Finset.mem_insert_self ..) _ (u w) (l.trans (i _ w))),s _ (u w)⟩
  have e := k.image reg (posCopy_bot reg (posCopy_mono_subset j u))
  refine ⟨_,_,e.1,?_,e,((e.here reg).height reg (b _ k.1).1).trans_lt
    (position_strict (b _ k.1).2)⟩
  intro x w
  obtain ⟨z,m,rfl⟩ := Finset.mem_image.mp w
  exact b _ m

/-- The lower diagram fits with arbitrary parameters strictly below
the image of a, including when the obstacle is a stretched successor. -/
theorem LastCut.force_motion (v : LastCut a S) (n : ¬Covers (stepUp reg a) S)
    (k : HighForce reg α) :
    ∃ H, StepBarrier reg a S H ∧
      ∀ f, Copy O H f → (∀ x ∈ H, a ≤ f x ∧ f x < S) →
        position a + ω ^ α < position (f a) ∧
        ∀ b < f a, ∃ r G, r ∈ G ∧ (∀ x ∈ G, b < x ∧ x < f a) ∧
          ImageCoreOrdinal.Forces reg α r G := by
  have c : (Set.Iio a).Countable :=
    (next_spec reg (Iio_botI_countable reg)).2.2.1.mono (fun _ j => j.trans v.lt)
  obtain ⟨r,G,i,t⟩ := k a c
  have u : ∀ x ∈ insert a G, a ≤ x :=
    fun _ w => (Finset.mem_insert.mp w).elim Eq.ge (fun j => (i _ j).le)
  obtain ⟨B,_,h,g⟩ := (v.rooms reg u).guard reg
  obtain ⟨F,e⟩ := (no_step_iff reg v.cut (v.positive reg) v.lt).mp n
  have sub : F ⊆ F ∪ B := Finset.subset_union_left
  have m : StepBarrier reg a S (F ∪ B) := by
    refine ⟨sub e.start,fun _ j => (Finset.mem_union.mp j).elim (e.high _) (h _),?_⟩
    intro f j p
    obtain ⟨l,d⟩ := e.obstacle f (copy_mono_subset j sub) (fun _ w => p _ (sub w))
    refine ⟨l,d.imp_right ?_⟩
    rintro ⟨x,ix,y,iy,w⟩
    exact ⟨_,sub ix,_,sub iy,w⟩
  refine ⟨_,m,?_⟩
  intro f j p
  obtain ⟨_,_,_,_,o⟩ := g _ (posCopy_of_copy (copy_mono_subset j Finset.subset_union_right))
  have lower (b) (l : b < f a) :
      ∃ x A, x ∈ A ∧ (∀ z ∈ A, b < z ∧ z < f a) ∧ ImageCoreOrdinal.Forces reg α x A := by
    obtain ⟨w,low,mono,pos⟩ := o b l
    have s := Finset.subset_insert a G
    have ma := Finset.mem_insert_self a G
    have d : PosCopy O G w := ⟨fun _ x _ y => mono _ (s x) _ (s y),
      fun x _ r => (r.not_ge (botI_le reg x)).elim,fun _ _ z => pos _ _ (fun _ e => s (z _ e))⟩
    have q := t.image reg d
    refine ⟨_,_,q.1,?_,q⟩
    intro x z
    obtain ⟨y,r',rfl⟩ := Finset.mem_image.mp z
    exact ⟨(low _ ma).1.trans_lt (mono _ ma _ (s r') (i _ r')),(low _ (s r')).2⟩
  obtain ⟨_,_,ix,q,r'⟩ := lower _ (m.obstacle f j p).1
  exact ⟨((r'.here reg).height reg (q _ ix).1).trans_lt (position_strict (q _ ix).2),lower⟩

theorem LastCut.force_zetaZero (v : LastCut a S) (n : ¬Covers (stepUp reg a) S) :
    ∃ H, StepBarrier reg a S H ∧
      ∀ f, Copy O H f → (∀ x ∈ H, a ≤ f x ∧ f x < S) →
        position a + zetaZero < position (f a) := by
  obtain ⟨H,k,m⟩ := v.force_motion reg n (highForce_zetaZero reg)
  exact ⟨H,k,fun _ h u => by simpa only [opow_zetaZero] using (m _ h u).1⟩

#print axioms HighForce.transfer
#print axioms HighForce.positive
#print axioms LastCut.force_motion
#print axioms LastCut.force_zetaZero

end LogicUnity.CrossRepo.ImageCoreCofinalLift
