import LogicUnity.CrossRepo.JointPinsIntervalProbe

/-!
# Deriving the seed graph from first images

Strict increase on seeds forces every intermediate input into the
single open interval following the new critical image.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Intervals
universe u v
variable {X : Type u} [LinearOrder X] {s : ℕ → X} {F : Segment → X → X}
  {x y z : Segment}

theorem axis (u : StrictMono s) (v : ∀ x, StrictMono (F x ∘ s))
    (l : ∀ x i, i < x.lo → F x (s i) = s i)
    (r : ∀ x, F x (s x.lo) = s x.hi)
    (t : ∀ x i, x.hi ≤ i → F x (s i) = s (i+1)) : Axis s F := by
  refine ⟨u,?_,v⟩
  intro x i j
  have h := x.lt
  unfold Segment.acts
  rcases lt_trichotomy i x.lo with e|e|e
  · rw [l x _ e,u.injective.eq_iff];omega
  · rw [e,r,u.injective.eq_iff];omega
  rcases lt_or_ge i x.hi with g|g
  · have m := (r x).symm.trans_lt (v x e)
    have n := (v x g).trans_eq (t x _ le_rfl)
    simp only [Function.comp_apply] at m n
    constructor
    · intro p
      rw [p,u.lt_iff_lt] at m n
      omega
    omega
  rw [t x _ g,u.injective.eq_iff];omega

theorem Complete.transport {Y : Type v} [LinearOrder Y] {t : ℕ → Y}
    {G : Segment → Y → Y} (v : Complete s F) {e : X → Y} (m : StrictMono e)
    (u : ∀ i, e (s i) = t i) (w : ∀ x a, G x (e a) = e (F x a))
    (onto : Function.Surjective e) : Complete t G := by
  have h : t = e ∘ s := funext fun i => (u i).symm
  rw [h]
  refine ⟨⟨m.comp v.inc,?_,?_⟩,?_⟩
  · intro x i j
    rw [Function.comp_apply,w,Function.comp_apply,m.injective.eq_iff,v.read]
  · intro x i j l
    simp only [Function.comp_apply,w]
    exact m (v.increase x l)
  intro x y z p a
  obtain ⟨b,rfl⟩ := onto a
  simp only [Square,w]
  exact congrArg e (v.squares x y z p b)

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Complete.transport
