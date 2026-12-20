import LogicUnity.CrossRepo.ImageCoreCofinalLiftLastPin

/-!
# Closing a positive placement at a designated pin

Pin witnesses can be added directly in the image. A rooted
placement through p fits its own witnesses through the first
successor of its last image. Any reach strictly beyond that
successor moves the entire placement, still rooted, strictly
below the reaching point.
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


structure PinnedTop (d : Ω) (G : Finset Ω) (p : Ω) : Prop where
  start : d ∈ G
  range : ToPivot d p G
  pin : Pin d p

theorem PinnedTop.high (u : PinnedTop d G p) (z) (i : z ∈ G) : d ≤ z := (u.range.2 _ i).1

theorem PinnedTop.last (u : PinnedTop d G p) (k : Rooted d G f) (z) (i : z ∈ G) :
    f d ≤ f z ∧ f z ≤ f p :=
  ⟨(u.high _ i).lt_or_eq.elim (fun l => (k.1.1 _ u.start _ i l).le)
    (fun l => (congrArg f l).le),
    (u.range.2 _ i).2.lt_or_eq.elim (fun l => (k.1.1 _ i _ u.range.1 l).le)
      (fun l => (congrArg f l).le)⟩

variable (reg : Reg Ω)

theorem Pin.cover (t : Pin a b) : Reach a (stepUp reg b) :=
  ((pin_iff_width reg).mp t).cover

theorem PinnedTop.cover (u : PinnedTop d G p) (k : Rooted d G f) :
    Reach (f d) (stepUp reg (f p)) :=
  (k.2 _ u.range.1 u.pin).cover reg

theorem Rooted.lower (w : Rooted d G f) (u : PinnedTop d G p) (below : x ≤ f d)
    (r : Reach x y) (l : stepUp reg (f p) < y) (low : ∀ z ∈ F, z < x) :
    ∃ g, Rooted d G g ∧ (∀ z ∈ G, g z < x) ∧ (∀ z ∈ F, z < g d) ∧ Tests F x (g d) := by
  let A := F ∪ (G.image f ∪ (G.image f).image (stepUp reg))
  have sf : F ⊆ A := Finset.subset_union_left
  have sub (z) (i : z ∈ G) : f z ∈ A := Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem f i))
  have onA (z) (i : z ∈ A) : z < y := by
    rcases Finset.mem_union.mp i with a|a
    · exact (low _ a).trans_le r.1
    rcases Finset.mem_union.mp a with j|j
    · obtain ⟨t,b,rfl⟩ := Finset.mem_image.mp j
      exact (u.last w _ b).2.trans_lt ((cov_step reg _).1.trans l)
    obtain ⟨t,b,rfl⟩ := Finset.mem_image.mp j
    obtain ⟨q,c,rfl⟩ := Finset.mem_image.mp b
    exact (run_mono reg (u.last w _ c).2 1).trans_lt l
  obtain ⟨g,k,b⟩ := r.2 A onA
  refine ⟨g ∘ f,⟨⟨fun _ i _ j t => k.1 _ (sub _ i) _ (sub _ j) (w.1.1 _ i _ j t),
    fun _ i t => (t.not_ge (u.high _ i)).elim,?_⟩,?_⟩,fun _ i => b _ (sub _ i),
    fun _ i => (k.2.1 _ (sf i) (low _ i)).symm.trans_lt
      (k.1 _ (sf i) _ (sub _ u.start) ((low _ i).trans_le below)),?_⟩
  · intro xs n h t
    rw [← List.map_map]
    apply k.2.2 _ _ _ (w.1.2.2 _ _ h t)
    intro z i
    obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
    exact sub _ (h _ j)
  · intro z i t
    have m : stepUp reg (f z) ∈ A := Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem f i)))
    exact ⟨_,k.2.2 [f d,f z,stepUp reg (f z)] 1 (by simp [sub _ u.start,sub _ i,m])
      ((w.2 _ i t).at_succ (cov_step reg _))⟩
  have lim := ((u.last w _ u.start).2.trans_lt ((cov_step reg _).1.trans l)).le
  have s : Tests F x (f d) := fun _ _ h =>
    ⟨h.1,lift_fact (r.trim below lim) h.2⟩
  exact s.transfer k sf low (sub _ u.start)


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Pin.cover
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.PinnedTop.cover
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Rooted.lower

