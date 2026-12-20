import LogicUnity.CrossRepo.ImageCoreCofinalLiftRelativeRefl

/-!
# A positive extension test forced by reflection in an image

Only the original positive table of G is demanded. Entries
strictly before the row and the specified shifts are anchored
to the given images. There is no reflection condition in the test.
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


structure ShiftWitness (d c : Ω) (xs : List Ω) (l : ℕ) (G : Finset Ω)
    (f m : Ω → Ω) : Prop where
  positive : PosCopy d G m
  inside : ∀ x ∈ G, f d ≤ m x ∧ m x < f c
  fixed : ∀ x ∈ G, (∀ z ∈ xs, x < z) → m x = f x
  shifts : ∀ i a b, xs[i]? = some a → xs[i+l]? = some b → b ∈ G → m b = f a

def ShiftsAt (d c : Ω) (xs : List Ω) (l : ℕ) (G : Finset Ω) (f : Ω → Ω) :=
  ∃ m, ShiftWitness d c xs l G f m

theorem shifts_self : ShiftsAt d c xs l G id ↔ ∃ m, Solved d c xs l G m :=
  ⟨fun ⟨m,v⟩ => ⟨m,v.positive,v.inside,v.fixed,v.shifts⟩,
    fun ⟨m,v⟩ => ⟨m,v.positive,v.inside,v.fixed,v.shifts⟩⟩

theorem shifts_in_image (u : Challenge d c G) (sc : c ∈ H) (sub : G ⊆ H)
    (lim : ∀ z ∈ xs, z ∈ H ∧ d < z ∧ z < c) (k : PosCopy d H f)
    (v : Refl (BelowR Fact (f c)) (xs.map f) (f c) l) : ShiftsAt d c xs l G f := by
  have ins (x) (i : x ∈ xs.map f) : f d < x ∧ x < f c := by
    obtain ⟨z,j,rfl⟩ := List.mem_map.mp i
    obtain ⟨a,b,r⟩ := lim _ j
    exact ⟨k.1 _ (sub u.1) _ a b,k.1 _ a _ sc r⟩
  have on (x) (i : x ∈ G) := Finset.mem_image_of_mem f i
  have p : Challenge (f d) (f c) (G.image f) := by
    refine ⟨on _ u.1,?_⟩
    intro y i
    obtain ⟨x,j,rfl⟩ := Finset.mem_image.mp i
    refine ⟨?_,k.1 _ (sub j) _ sc (u.2 _ j).2⟩
    rcases (u.2 _ j).1.eq_or_lt with rfl|l
    exacts [le_rfl,(k.1 _ (sub u.1) _ (sub j) l).le]
  obtain ⟨g,t,h,e,w⟩ := solve_challenge ins v p
  refine ⟨g ∘ f,⟨?_,fun _ i j => (j.not_ge (u.2 _ i).1).elim,?_⟩,fun x i => h _ (on _ i),?_,?_⟩
  · intro x i y j xy
    exact t.1 _ (on _ i) _ (on _ j) (k.1 _ (sub i) _ (sub j) xy)
  · intro zs n m a
    rw [← List.map_map]
    apply t.2.2 _ _ _ (k.2.2 _ _ (fun _ i => sub (m _ i)) a)
    intro y i
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp i
    exact on _ (m _ j)
  · intro x i a
    apply e _ (on _ i)
    intro z j
    obtain ⟨y,r,rfl⟩ := List.mem_map.mp j
    exact k.1 _ (sub i) _ (lim _ r).1 (a _ r)
  intro i x y a b j
  exact w i _ _ (by simp [a]) (by simp [b]) (on _ j)

theorem failed_shift (s : Cut d) (reach : OpenReach d c) (dc : d < c)
    (lim : ∀ x ∈ xs, d < x ∧ x < c) (no : ¬Refl (BelowR Fact c) xs c l) :
    ∃ G, Challenge d c G ∧ ¬ ShiftsAt d c xs l G id := by
  rw [relative_refl s reach dc lim] at no
  push Not at no
  obtain ⟨G,u,v⟩ := no
  exact ⟨G,u,fun h => (shifts_self.mp h).elim v⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.shifts_in_image
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.failed_shift

