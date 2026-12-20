import LogicUnity.CrossRepo.ImageCoreCofinalLiftRequestGap

/-!
# Pulling a cut back through all finite signed diagrams

Fix a target cut a below the first signed stage S.  Marking a point
x in a finite diagram may force its image to be at least a in every
copy below S.  At the first such point t, *every* finite diagram can
be copied below S with its split at t sent to the split at a.  The
marked diagram forcing t controls the right side, while minimality
at the largest left coordinate controls the left side.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


open ImageCoreSignedRestart
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
local notation "O" => botI reg

def Forces (a x : Ω) : Prop :=
  ∃ F : Finset Ω, x ∈ F ∧ ∀ f, Copy (botI reg) F f →
    (∀ z ∈ F, f z < stageOneI reg) → a ≤ f x

def Split (a d : Ω) : Prop :=
  ∀ F : Finset Ω, ∃ f, Copy (botI reg) F f ∧
    (∀ z ∈ F, f z < stageOneI reg) ∧ (∀ z ∈ F, z < d ↔ f z < a)

theorem forces_below (v : a < S) : ∃ x < S, Forces reg a x := by
  obtain ⟨G,t,w,u,l,m,n⟩ := limitOfTopsI_stageOneI reg a v
  obtain ⟨g,j,b⟩ := u.1
  refine ⟨t,m.trans n,insert t (G.image g),Finset.mem_insert_self _ _,?_⟩
  intro f k _
  have sub (x) (i : x ∈ G) : g x ∈ insert t (G.image g) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i)
  obtain ⟨x,i,h⟩ := u.2 _ (j.comp sub k)
  apply (l.trans h).trans
  change f (g x) ≤ f t
  rcases (b _ i).lt_or_eq with q|q
  · exact (k.1 _ (sub _ i) _ (Finset.mem_insert_self _ _) q).le
  rw [q]

theorem first_forces (v : a < S) :
    ∃ d < S, Forces reg a d ∧ ∀ x < d, ¬Forces reg a x := by
  obtain ⟨x,k,u⟩ := forces_below reg v
  let A := {x | Forces reg a x}
  have h : A.Nonempty := ⟨x,u⟩
  exact ⟨_,(wellFounded_lt.min_le (s:=A) u).trans_lt k,wellFounded_lt.min_mem A h,
    fun _ l e => wellFounded_lt.not_lt_min A e l⟩

theorem Forces.split (v : Forces reg a d) (u : ∀ x < d, ¬Forces reg a x) :
    Split reg a d := by
  intro F
  obtain ⟨G,m,k⟩ := v
  let H := F ∪ G
  let L := F.filter (· < d)
  have sf : F ⊆ H := Finset.subset_union_left
  have sg : G ⊆ H := Finset.subset_union_right
  have choose : ∃ f, Copy O H f ∧ (∀ z ∈ H, f z < S) ∧ ∀ z ∈ L, f z < a := by
    rcases L.eq_empty_or_nonempty with b|b
    · obtain ⟨f,j,l⟩ := (next_spec reg (Iio_botI_countable reg)).2.1 H
      exact ⟨f,j,l,by simp [b]⟩
    have ix := L.max'_mem b
    have t := Finset.mem_filter.mp ix
    have e : ¬ ∀ f, Copy O H f → (∀ z ∈ H, f z < S) → a ≤ f (L.max' b) :=
      fun h => u _ t.2 ⟨H,sf t.1,h⟩
    push Not at e
    obtain ⟨f,j,l,w⟩ := e
    refine ⟨f,j,l,?_⟩
    intro x i
    rcases (L.le_max' x i).lt_or_eq with q|q
    · exact (j.1 _ (sf (Finset.mem_filter.mp i).1) _ (sf t.1) q).trans w
    rw [q]; exact w
  obtain ⟨f,j,l,w⟩ := choose
  have ad := k f (copy_mono_subset j sg) (fun _ i => l _ (sg i))
  refine ⟨f,copy_mono_subset j sf,fun _ i => l _ (sf i),?_⟩
  intro x i
  refine ⟨fun t => w _ (Finset.mem_filter.mpr ⟨i,t⟩),fun t => lt_of_not_ge (fun dx => ?_)⟩
  apply t.not_ge
  rcases dx.lt_or_eq with s|s
  · exact ad.trans (j.1 _ (sg m) _ (sf i) s).le
  rw [← s]; exact ad

theorem split_below (v : a < S) : ∃ d < S, Split reg a d := by
  obtain ⟨d,k,u,j⟩ := first_forces reg v
  exact ⟨d,k,u.split reg j⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.first_forces
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Forces.split
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.split_below

