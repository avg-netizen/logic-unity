import LogicUnity.CrossRepo.ImageCoreCofinalLiftShortCopies

/-!
# Reduced signed tests for generated diagrams

A root edge followed by another edge already attains the largest
possible gap when the image root has bounded widths. No later image
label can receive a triple from that pair. This leaves only root
tests without a continuation and non-root tests on free pairs.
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

variable {reg : Reg Ω}

def Continues (G : Finset Ω) (x : Ω) :=
  ∃ y ∈ G, Edge G x y ∧ ∃ z ∈ G, Edge G y z

theorem Cap.last (s : Cap reg n a) (t : Fact [a,b,c] 1) (k : Pin a c)
    (w : Fact [a,b,z] 1) : z ≤ c := by
  obtain ⟨m,_,eq⟩ := run_index (triple_shape t).2 (s.bound t)
  exact (cap_of_pinned_gap t le_rfl k eq.ge).bound w |>.trans_eq eq

theorem Generated.continues (u : Generated reg d G) (v : ShortEdges G)
    (k : PosCopy p G f) (c : Cap reg n (f d))
    (i : y ∈ G) (j : z ∈ G) (yz : y < z) (e : Continues G y)
    (w : Fact [f d,f y,f z] 1) : Fact [d,y,z] 1 := by
  obtain ⟨a,m,l,b,r,h⟩ := e
  have t := u.mark v i m l
  have h₁ : Fact [f d,f y,f a] 1 := k.2.2 [d,y,a] 1 (by simp [u.root,i,m]) t
  have h₂ : Pin (f d) (f a) :=
    ⟨f b,k.2.2 [d,a,b] 1 (by simp [u.root,m,r]) (u.mark v m r h)⟩
  have le := c.last h₁ h₂ w
  have e₁ : z ≤ a := le_of_not_gt fun q => le.not_gt (k.1 _ m _ j q)
  have e₂ : a ≤ z := le_of_not_gt fun q => (v _ u.root _ i _ m t).2 yz q
  rwa [e₁.antisymm e₂]

structure ReducedTests (d : Ω) (G : Finset Ω) (f : Ω → Ω) : Prop where
  root : ∀ y ∈ G, ∀ z ∈ G, d < y → y < z → ¬Continues G y →
    Fact [f d,f y,f z] 1 → Fact [d,y,z] 1
  free : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, d < x → x < y → y < z → Free G x → Free G y →
    Fact [f x,f y,f z] 1 → Fact [x,y,z] 1

theorem Generated.reduced (u : Generated reg d G) (v : ShortEdges G)
    (k : PosCopy p G f) (c : Cap reg n (f d)) : Copy p G f ↔ ReducedTests d G f := by
  constructor
  · intro h
    refine ⟨fun y i z j _ _ _ t => (h.2.2 [d,y,z] 1 (by simp [u.root,i,j])).mpr t,
      fun x i y j z l _ _ _ _ _ t => (h.2.2 [x,y,z] 1 (by simp [i,j,l])).mpr t⟩
  intro h
  apply v.near.signed k
  intro x i y j z l xy yz w
  rcases (u.high _ i).eq_or_lt with e|e
  · subst x
    by_cases t : Continues G y
    · exact u.continues v k c j l yz t w
    exact h.root _ j _ l xy yz t w
  obtain ⟨a,b⟩ := u.free_pair v k c i j e w
  exact h.free _ i _ j _ l e xy yz a b w

/-- A positive image outside the finite-width case has an infinite
gap at every continued root edge at once. -/
theorem Generated.width_cases (u : Generated reg d G) (v : ShortEdges G)
    (k : PosCopy p G f) :
    (∃ n, Cap reg n (f d) ∧ (Copy p G f ↔ ReducedTests d G f)) ∨
      ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Edge G x y → Edge G y z →
        crest reg (f x) ≤ f y ∧ Wide reg (f d) (f x) := by
  rcases pinned_roofs reg (f d) with ⟨n,h,_⟩|h
  · exact .inl ⟨n,h,u.reduced v k h⟩
  right
  intro x i y j z l e t
  have a : Fact [f d,f x,f y] 1 := k.2.2 [d,x,y] 1 (by simp [u.root,i,j]) (u.mark v i j e)
  have b : Pin (f d) (f y) :=
    ⟨_,k.2.2 [d,y,z] 1 (by simp [u.root,j,l]) (u.mark v j l t)⟩
  exact h _ _ _ a le_rfl b

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cap.last
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.reduced
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.width_cases

