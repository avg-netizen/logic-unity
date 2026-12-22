import LogicUnity.CrossRepo.ImageCoreCrossingPoint

/-!
# Least coordinates forced past a threshold by finite signed diagrams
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

/-- The witness has no parameters and puts no upper bound on any image. -/
def Guarded (a d : Ω) : Prop :=
  ∃ H : Finset Ω, d ∈ H ∧ ∀ f, Copy O H f → a ≤ f d

structure FirstGuard (a d : Ω) : Prop where
  holds : Guarded reg a d
  least : ∀ x, Guarded reg a x → d ≤ x

theorem Guarded.le (v : Guarded reg a d) : a ≤ d := by
  obtain ⟨H,_,t⟩ := v
  exact t id (copy_id _ H)

theorem Guarded.later (v : Guarded reg a d) (de : d ≤ e) : Guarded reg a e := by
  rcases de.eq_or_lt with k|k
  · rwa [← k]
  obtain ⟨H,i,t⟩ := v
  have m := Finset.subset_insert e H
  exact ⟨insert e H,Finset.mem_insert_self ..,fun _ j =>
    (t _ (copy_mono_subset j m)).trans (j.1 d (m i) e (Finset.mem_insert_self ..) k).le⟩

theorem Guarded.weaken (v : Guarded reg a d) (ba : b ≤ a) : Guarded reg b d := by
  obtain ⟨H,i,t⟩ := v
  exact ⟨H,i,fun _ j => ba.trans (t _ j)⟩

/-- A least maximum below the signed stage gives an unrestricted guard. -/
theorem guarded_below (v : a < S) : ∃ x < S, Guarded reg a x := by
  obtain ⟨G,t,w,u,l,m,n⟩ := limitOfTopsI_stageOneI reg a v
  obtain ⟨g,j,b⟩ := u.1
  refine ⟨t,m.trans n,insert t (G.image g),Finset.mem_insert_self _ _,?_⟩
  intro f k
  have sub (x) (i : x ∈ G) : g x ∈ insert t (G.image g) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i)
  obtain ⟨x,i,h⟩ := u.2 _ (j.comp sub k)
  apply (l.trans h).trans
  change f (g x) ≤ f t
  rcases (b _ i).lt_or_eq with q|q
  · exact (k.1 _ (sub _ i) _ (Finset.mem_insert_self _ _) q).le
  rw [q]


theorem first_guard (v : a < S) : ∃ d < S, FirstGuard reg a d := by
  obtain ⟨x,k,u⟩ := guarded_below reg v
  let B := {x | Guarded reg a x}
  have h : B.Nonempty := ⟨x,u⟩
  exact ⟨_,(wellFounded_lt.min_le (s:=B) u).trans_lt k,wellFounded_lt.min_mem B h,
    fun _ j => wellFounded_lt.min_le (s:=B) j⟩

theorem FirstGuard.fixed (v : FirstGuard reg a d) : Guarded reg d d := by
  obtain ⟨H,i,j⟩ := v.holds
  refine ⟨H,i,fun f k => v.least _ ⟨H.image f,Finset.mem_image_of_mem f i,?_⟩⟩
  intro g h
  exact j _ (k.comp (fun _ m => Finset.mem_image_of_mem _ m) h)

theorem FirstGuard.split (v : FirstGuard reg a d) (F : Finset Ω) :
    ∃ f, Copy O F f ∧ ∀ x ∈ F, x < d ↔ f x < a := by
  obtain ⟨G,m,k⟩ := v.holds
  let H := F ∪ G
  let L := F.filter (· < d)
  have sf : F ⊆ H := Finset.subset_union_left
  have sg : G ⊆ H := Finset.subset_union_right
  have choose : ∃ f, Copy O H f ∧ ∀ z ∈ L, f z < a := by
    rcases L.eq_empty_or_nonempty with b|b
    · exact ⟨id,copy_id _ _,by simp [b]⟩
    have ix := L.max'_mem b
    have t := Finset.mem_filter.mp ix
    have e : ¬ ∀ f, Copy O H f → a ≤ f (L.max' b) :=
      fun h => t.2.not_ge (v.least _ ⟨H,sf t.1,h⟩)
    push Not at e
    obtain ⟨f,j,w⟩ := e
    refine ⟨f,j,?_⟩
    intro x i
    rcases (L.le_max' x i).lt_or_eq with q|q
    · exact (j.1 _ (sf (Finset.mem_filter.mp i).1) _ (sf t.1) q).trans w
    rw [q]; exact w
  obtain ⟨f,j,w⟩ := choose
  have ad := k f (copy_mono_subset j sg)
  refine ⟨f,copy_mono_subset j sf,?_⟩
  intro x i
  refine ⟨fun t => w _ (Finset.mem_filter.mpr ⟨i,t⟩),fun t => lt_of_not_ge (fun dx => ?_)⟩
  apply t.not_ge
  rcases dx.lt_or_eq with s|s
  · exact ad.trans (j.1 _ (sg m) _ (sf i) s).le
  rw [← s]; exact ad


theorem FirstGuard.cut (v : FirstGuard reg a d) (c : Cut a) : Cut d := by
  rintro zs l h n ⟨x,i,e⟩ y j
  obtain ⟨f,k,w⟩ := v.split reg zs.toFinset
  have m (z) (s : z ∈ zs) := List.mem_toFinset.mpr s
  have u := (k.2.2 _ _ m).mp h
  have b := c u (by simpa using n) ⟨f x,List.mem_map_of_mem i,(w _ (m _ i)).mp e⟩
  apply (w _ (m _ (List.mem_of_mem_dropLast j))).mpr
  exact b _ (by rw [← List.map_dropLast];exact List.mem_map_of_mem j)

theorem Cut.guarded_above (c : Cut a) (u : a < S) :
    ∃ d, a ≤ d ∧ d < S ∧ Cut d ∧ Guarded reg d d := by
  obtain ⟨d,j,v⟩ := first_guard reg u
  exact ⟨d,v.holds.le reg,j,v.cut reg c,v.fixed reg⟩

#print axioms guarded_below
#print axioms first_guard
#print axioms FirstGuard.fixed
#print axioms FirstGuard.split
#print axioms FirstGuard.cut
#print axioms Cut.guarded_above

end LogicUnity.CrossRepo.ImageCoreCofinalLift
