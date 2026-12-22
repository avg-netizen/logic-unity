import LogicUnity.CrossRepo.ImageCoreCrossingThreads
import LogicUnity.CrossRepo.ImageCoreCrossingStartSaturation

/-!
# The least threshold admitting low signed starts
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

theorem Forces.weaken (u : Forces reg a x) (k : b ≤ a) : Forces reg b x := by
  obtain ⟨H,i,t⟩ := u
  exact ⟨H,i,fun _ j h => k.trans (t _ j h)⟩

theorem Forces.later (u : Forces reg a x) (k : x ≤ y) : Forces reg a y := by
  rcases k.eq_or_lt with rfl|l
  · exact u
  obtain ⟨H,i,t⟩ := u
  have s := Finset.subset_insert y H
  have w := Finset.mem_insert_self y H
  exact ⟨_,w,fun f j h => (t _ (copy_mono_subset j s)
    (fun _ m => h _ (s m))).trans (j.1 _ (s i) _ w l).le⟩

theorem Forces.high (u : Guarded reg a x) : Forces reg a x := by
  obtain ⟨H,i,t⟩ := u
  exact ⟨H,i,fun _ j _ => t _ j⟩

theorem not_forced_iff :
    ¬Forces reg b a ↔ ∀ F, ∃ f, Copy O F f ∧ (∀ x ∈ F, f x < S) ∧ f a < b := by
  constructor
  · intro n F
    have e : ¬∀ f, Copy O (insert a F) f → (∀ x ∈ insert a F, f x < S) → b ≤ f a :=
      fun t => n ⟨_,Finset.mem_insert_self ..,t⟩
    push Not at e
    obtain ⟨f,w,s,u⟩ := e
    have k := Finset.subset_insert a F
    exact ⟨_,copy_mono_subset w k,fun _ i => s _ (k i),u⟩
  rintro v ⟨F,_,k⟩
  obtain ⟨f,j,h,u⟩ := v F
  exact u.not_ge (k _ j h)

/-- A pointwise lower bound on all placements of a particular
finite support, cofinal in b as the support varies. Every support
still admits at least one placement with start strictly below b. -/
structure StartFloor (a b : Ω) : Prop where
  free : ¬Forces reg b a
  prior : ∀ x < b, Forces reg x a

theorem start_floor (a : Ω) : ∃ b, StartFloor reg a b := by
  let U := {x | ¬Forces reg x a}
  have i : S ∈ U := fun k => ((bounds_stage reg a).before reg k).false
  have n : U.Nonempty := ⟨S,i⟩
  exact ⟨_,wellFounded_lt.min_mem U n,fun _ l => of_not_not
    (fun e => wellFounded_lt.not_lt_min U e l)⟩

theorem StartFloor.le_bound (v : StartFloor reg a b) (w : BoundsStart reg a d) : b ≤ d :=
  le_of_not_gt fun h => (w.before reg (v.prior d h)).false

theorem StartFloor.le_stage (v : StartFloor reg a b) : b ≤ S :=
  v.le_bound reg (bounds_stage reg _)

theorem StartFloor.above (v : StartFloor reg a b) (g : Guarded reg a a) : a < b :=
  lt_of_not_ge fun l => v.free ((Forces.high reg g).weaken reg l)

theorem StartFloor.place (v : StartFloor reg a b) (k : t < b) (F : Finset Ω) :
    ∃ f, Copy O F f ∧ (∀ x ∈ F, f x < S) ∧ t ≤ f a ∧ f a < b := by
  obtain ⟨H,_,j⟩ := v.prior t k
  obtain ⟨f,h,m,e⟩ := (not_forced_iff reg).mp v.free (F ∪ H)
  exact ⟨_,copy_mono_subset h Finset.subset_union_left,fun _ i => m _ (Finset.mem_union_left _ i),
    j _ (copy_mono_subset h Finset.subset_union_right) (fun _ i => m _ (Finset.mem_union_right _ i)),e⟩

/-- Any particular point below S can be reached in a uniformly
bounded signed placement whose start stays in the requested tail. -/
theorem LastCut.start_path (v : LastCut a S) (w : StartFloor reg a b) (k : t < b)
    (bs : b ≤ z) (sz : z < S) (F : Finset Ω) :
    ∃ f, Copy O F f ∧ (∀ x ∈ F, f x < S) ∧ t ≤ f a ∧ f a < b ∧ Threaded (f a) z := by
  obtain ⟨d,h,u⟩ := guarded_below reg sz
  let y := max a d
  obtain ⟨G,_,_,r⟩ := (v.threaded (b:=y) (le_max_left ..) (max_lt v.lt h)).guard
  obtain ⟨H,_,j⟩ := u.later reg (show d ≤ y from le_max_right ..)
  obtain ⟨f,c,m,l,e⟩ := w.place reg k (F ∪ G ∪ H)
  have s : F ⊆ F ∪ G ∪ H := Finset.subset_union_left.trans Finset.subset_union_left
  have i : G ⊆ F ∪ G ∪ H := Finset.subset_union_right.trans Finset.subset_union_left
  have p := r _ f (posCopy_of_copy (copy_mono_subset c i))
  exact ⟨_,copy_mono_subset c s,fun _ q => m _ (s q),l,e,
    p.trim (e.le.trans bs) (j _ (copy_mono_subset c Finset.subset_union_right))⟩

#print axioms Forces.weaken
#print axioms Forces.later
#print axioms Forces.high
#print axioms not_forced_iff
#print axioms start_floor
#print axioms StartFloor.le_bound
#print axioms StartFloor.le_stage
#print axioms StartFloor.above
#print axioms StartFloor.place
#print axioms LastCut.start_path

end LogicUnity.CrossRepo.ImageCoreCofinalLift
