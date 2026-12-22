import LogicUnity.CrossRepo.ImageCoreCrossingRigid
import LogicUnity.CrossRepo.ImageCoreCofinalLiftCoherentCopies

/-!
# Combining limits of signed copies without losing motion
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

/-- Every finite signed demand, including its parameter and upper
bound conditions, holds eventually. -/
def SignedLimit (a b : Ω) (U : Ultrafilter (Ω → Ω)) : Prop :=
  ∀ F : Finset Ω, ∀ᶠ f in U.toFilter, Copy a F f ∧ ∀ x ∈ F, f x < b

def Drifts (U : Ultrafilter (Ω → Ω)) (x : Ω) : Prop :=
  ∀ y, ∀ᶠ f in U.toFilter, f x ≠ y

def SendsTo (U : Ultrafilter (Ω → Ω)) (x y : Ω) : Prop :=
  ∀ᶠ f in U.toFilter, f x = y

noncomputable def composeCopies (U V : Ultrafilter (Ω → Ω)) : Ultrafilter (Ω → Ω) :=
  U.bind fun f => V.map (fun g => g ∘ f)

theorem signedLimit_iff : Covers a b ↔ ∃ U, SignedLimit a b U :=
  ⟨simultaneous _ (fun s k => ⟨copy_mono_subset k.1 s,fun _ i => k.2 _ (s i)⟩),
    fun ⟨_,h⟩ F => (h F).exists⟩

theorem drift_limit (u : Covers a b) (v : ¬RigidOver a x) :
    ∃ U, SignedLimit a b U ∧ Drifts U x := by
  obtain ⟨U,h⟩ := simultaneous (fun F f => Copy a F f ∧ (∀ t ∈ F, f t < b) ∧ f x ∉ F)
    (fun s k => ⟨copy_mono_subset k.1 s,fun _ i => k.2.1 _ (s i),fun j => k.2.2 (s j)⟩)
    (fun F => flexible_avoid u v F F)
  exact ⟨U,fun F => (h F).mono fun _ k => ⟨k.1,k.2.1⟩,
    fun y => (h {y}).mono fun _ t e => t.2.2 (Finset.mem_singleton.mpr e)⟩

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem drift_or_sends (U : Ultrafilter (Ω → Ω)) (x : Ω) :
    Drifts U x ∨ ∃ y, SendsTo U x y := by
  by_cases j : ∃ y, SendsTo U x y
  · exact .inr j
  exact .inl (fun y => (U.em fun f => f x = y).resolve_left fun h => j ⟨_,h⟩)

theorem SignedLimit.inj (u : SignedLimit a b U) (k : SendsTo U x z) (j : SendsTo U y z) :
    x = y := by
  obtain ⟨_,⟨c,_⟩,l,r⟩ := ((u {x,y}).and (Filter.Eventually.and k j)).exists
  exact copy_injective c (by simp) (by simp) (l.trans r.symm)

theorem SignedLimit.rigid (u : SignedLimit a b U) (v : RigidOver a x) : SendsTo U x x := by
  obtain ⟨G,_,h⟩ := v
  exact (u G).mono fun _ k => h _ k.1

theorem SignedLimit.flexible (u : SignedLimit a b U) (n : ¬RigidOver a x) (e : SendsTo U x y) :
    ¬RigidOver a y :=
  fun r => n ((u.inj e (u.rigid r)).symm ▸ r)

theorem SignedLimit.comp (u : SignedLimit a b U) (v : SignedLimit a b V) :
    SignedLimit a b (composeCopies U V) := by
  intro F
  change ∀ᶠ f in U.toFilter, ∀ᶠ g in V.toFilter,
    Copy a F (g ∘ f) ∧ ∀ t ∈ F, (g ∘ f) t < b
  refine (u F).mono fun f k => (v (F.image f)).mono fun g j => ?_
  have sub (t) (i : t ∈ F) := Finset.mem_image_of_mem f i
  exact ⟨k.1.comp sub j.1,fun _ i => j.2 _ (sub _ i)⟩

theorem Drifts.comp (d : Drifts U x) (v : SignedLimit a b V) :
    Drifts (composeCopies U V) x := by
  intro z
  change ∀ᶠ f in U.toFilter, ∀ᶠ g in V.toFilter, g (f x) ≠ z
  by_cases j : ∃ y, SendsTo V y z
  · obtain ⟨y,h⟩ := j
    exact (d y).mono fun _ e => (V.em _).resolve_left (fun t => e (v.inj t h))
  exact Eventually.of_forall fun _ => (V.em _).resolve_left (fun t => j ⟨_,t⟩)

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem SendsTo.comp_drift (e : SendsTo U x y) (d : Drifts V y) :
    Drifts (composeCopies U V) x := by
  intro z
  change ∀ᶠ f in U.toFilter, ∀ᶠ g in V.toFilter, g (f x) ≠ z
  exact Filter.Eventually.mono e (fun _ h => h.symm ▸ d z)

theorem SignedLimit.move (u : SignedLimit a b U) (c : Covers a b) (F : Finset Ω) :
    ∃ V, SignedLimit a b V ∧ (∀ x, Drifts U x → Drifts V x) ∧
      ∀ x ∈ F, ¬RigidOver a x → Drifts V x := by
  induction F using Finset.induction_on with
  | empty => exact ⟨U,u,fun _ h => h,by simp⟩
  | @insert x F _ ih =>
    obtain ⟨V,v,j,k⟩ := ih
    by_cases i : RigidOver a x
    · exact ⟨V,v,j,fun y h n => k _ ((Finset.mem_insert.mp h).resolve_left
        fun e => n (e.symm ▸ i)) n⟩
    rcases drift_or_sends V x with h|⟨y,e⟩
    · exact ⟨V,v,j,fun _ o n => (Finset.mem_insert.mp o).elim (fun t => t.symm ▸ h)
        (fun t => k _ t n)⟩
    obtain ⟨W,w,d⟩ := drift_limit c (v.flexible i e)
    refine ⟨_,v.comp w,fun _ r => (j _ r).comp w,?_⟩
    intro z m n
    rcases Finset.mem_insert.mp m with rfl|l
    · exact e.comp_drift d
    exact (k _ l n).comp w

def FreeSignedLimit (a b : Ω) (U : Ultrafilter (Ω → Ω)) : Prop :=
  SignedLimit a b U ∧ ∀ x, ¬RigidOver a x → Drifts U x

theorem freeSignedLimit_iff : Covers a b ↔ ∃ U, FreeSignedLimit a b U := by
  refine ⟨?_,fun ⟨U,h,_⟩ => signedLimit_iff.mpr ⟨U,h⟩⟩
  intro c
  obtain ⟨U,u⟩ := signedLimit_iff.mp c
  let admissible (F : Finset Ω) (f : Ω → Ω) := Copy a F f ∧ (∀ x ∈ F, f x < b) ∧
    ∀ x ∈ F, ¬RigidOver a x → ∀ y ∈ F, f x ≠ y
  have all (F) : ∃ f, admissible F f := by
    obtain ⟨V,v,_,k⟩ := u.move c F
    have e : ∀ᶠ f in V.toFilter, ∀ x ∈ F, ¬RigidOver a x → ∀ y ∈ F, f x ≠ y := by
      refine (eventually_all_finset F).mpr (fun x i => ?_)
      by_cases h : RigidOver a x
      · exact Eventually.of_forall (fun _ n => (n h).elim)
      have t : ∀ᶠ f in V.toFilter, ∀ y ∈ F, f x ≠ y :=
        (eventually_all_finset F).mpr fun y _ => k x i h y
      exact t.mono (fun _ j _ => j)
    obtain ⟨f,⟨j,r⟩,g⟩ := ((v F).and e).exists
    exact ⟨f,j,r,g⟩
  obtain ⟨V,w⟩ := simultaneous admissible (fun m k =>
    ⟨copy_mono_subset k.1 m,fun _ i => k.2.1 _ (m i),
      fun _ i n _ j => k.2.2 _ (m i) n _ (m j)⟩) all
  exact ⟨_,fun F => (w F).mono fun _ h => ⟨h.1,h.2.1⟩,
    fun x n y => (w {x,y}).mono fun _ t => t.2.2 x (by simp) n y (by simp)⟩

#print axioms SignedLimit.move
#print axioms freeSignedLimit_iff
#print axioms signedLimit_iff
#print axioms drift_limit
#print axioms drift_or_sends
#print axioms SignedLimit.inj
#print axioms SignedLimit.rigid
#print axioms SignedLimit.flexible
#print axioms SignedLimit.comp
#print axioms Drifts.comp
#print axioms SendsTo.comp_drift

end LogicUnity.CrossRepo.ImageCoreCofinalLift
