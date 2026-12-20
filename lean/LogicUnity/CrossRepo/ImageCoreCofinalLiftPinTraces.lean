import LogicUnity.CrossRepo.ImageCoreCofinalLiftFirstLabels

/-!
# Positive witnesses for terminal traces

A finite positive pattern placed below a pinned endpoint can
always be moved below the pin's head with that head as the
endpoint. This applies even when the head is not stopped.
In particular every incoming pin pulls terminal traces
and contact back to its head.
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


structure AtPin (d z : Ω) (H A : Finset Ω) (f : Ω → Ω) : Prop where
  pin : Pin d z
  below : ∀ x ∈ A, d ≤ f x ∧ f x < z
  strict : ∀ x ∈ A, ∀ y ∈ A, x < y → f x < f y
  positive : ∀ xs l, (∀ x ∈ xs, x ∈ A) → Fact xs l → Fact (xs.map f) l
  endrow : ∀ xs l, (∀ x ∈ xs, x ∈ A) → ∀ t ∈ H, t ∉ A →
    Fact (xs ++ [t]) l → Fact (xs.map f ++ [z]) l

theorem AtPin.earlier (v : AtPin d z H A f) (u : Pin x d) : AtPin x z H A f :=
  ⟨u.trans v.pin,fun _ i => ⟨u.lt.le.trans (v.below _ i).1,(v.below _ i).2⟩,
    v.strict,v.positive,v.endrow⟩

theorem AtPin.echo (v : AtPin d z H A f) : Echo d H A := by
  intro F l
  let G := insert z (A.image f)
  have top : z ∈ G := Finset.mem_insert_self _ _
  have sub (x) (i : x ∈ A) : f x ∈ G := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i)
  have high (x) (i : x ∈ G) : d ≤ x ∧ x ≤ z := by
    rcases Finset.mem_insert.mp i with rfl|j
    · exact ⟨v.pin.lt.le,le_rfl⟩
    obtain ⟨t,u,rfl⟩ := Finset.mem_image.mp j
    exact ⟨(v.below _ u).1,(v.below _ u).2.le⟩
  obtain ⟨g,k,e,r,s⟩ := v.pin.coherent l top high
  have onG (xs : List Ω) (w : ∀ x ∈ xs, x ∈ A) (x) (i : x ∈ xs.map f) : x ∈ G := by
    obtain ⟨t,u,rfl⟩ := List.mem_map.mp i
    exact sub _ (w _ u)
  refine ⟨g ∘ f,⟨fun _ i _ j t => k.1 _ (sub _ i) _ (sub _ j) (v.strict _ i _ j t),
    fun _ i => (k.1 _ (sub _ i) _ top (v.below _ i).2).trans_eq e,
    fun _ i _ j => r _ j _ (sub _ i),?_,?_,?_⟩⟩
  · intro x i xs n w
    exact s _ (sub _ i) _ _ ⟨w.1,lift_fact (v.pin.reach.trim
      (v.below _ i).1 (v.below _ i).2.le) w.2⟩
  · intro xs n u w
    rw [← List.map_map]
    exact k.2.2 _ _ (onG xs u) (v.positive _ _ u w)
  intro xs n u t i j w
  have m := k.2.2 (xs.map f ++ [z]) n
    (fun _ h => (List.mem_append.mp h).elim (onG xs u _)
      (fun a => (List.mem_singleton.mp a).symm ▸ top)) (v.endrow _ _ u t i j w)
  rwa [List.map_append,List.map_map,List.map_singleton,e] at m

theorem Echo.pull (t : Echo z H A) (v : Pin d z) : Echo d H A := by
  obtain ⟨f,k⟩ := t {d} (by simpa using v.lt)
  exact (show AtPin d z H A f from ⟨v,fun _ i =>
    ⟨(k.high _ i d (Finset.mem_singleton_self _)).le,k.low _ i⟩,
    k.strict,k.positive,k.endrow⟩).echo

theorem Pin.contact (p : Pin d c) (u : d ≤ a) (v : Fact [a,b,c] 1) : Contact d := by
  intro F low
  obtain ⟨ab,bc⟩ := triple_shape v
  let G : Finset Ω := {a,b,c}
  have ha : a ∈ G := by simp [G]
  have hb : b ∈ G := by simp [G]
  have hc : c ∈ G := by simp [G]
  have hi (x) (i : x ∈ G) : d ≤ x ∧ x ≤ c := by
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with e|e|e <;> rw [e]
    exacts [⟨u,(ab.trans bc).le⟩,⟨u.trans ab.le,bc.le⟩,⟨p.lt.le,le_rfl⟩]
  obtain ⟨g,k,e,t,q⟩ := p.coherent low hc hi
  have j := k.2.2 [a,b,c] 1 (by simp [ha,hb,hc]) v
  simp only [List.map_cons,List.map_nil,e] at j
  have push (x) (i : x ∈ G) : Tests F d (g x) := fun _ _ h =>
    q _ i _ _ ⟨h.1,lift_fact (p.reach.trim (hi _ i).1 (hi _ i).2) h.2⟩
  exact ⟨g a,g b,j,fun _ i => t _ i _ ha,fun _ _ w => ⟨push _ ha _ _ w,push _ hb _ _ w⟩⟩

theorem Contact.pull (t : Contact z) (p : Pin d z) : Contact d := by
  obtain ⟨_,_,w,l,_⟩ := t {d} (by simpa using p.lt)
  exact p.contact (l _ (Finset.mem_singleton_self _)).le w

theorem Pin.trace_le (p : Pin d z) : TraceLe z d := fun _ _ _ _ h => h.pull p


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.AtPin.echo
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Echo.pull
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Pin.contact
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Contact.pull
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Pin.trace_le
