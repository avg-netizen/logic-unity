import LogicUnity.CrossRepo.ImageCoreCofinalLiftPinDiscrepancy

/-!
# The first occurrence of finitely many true root tests

The earlier point can be required to fail every test with a copy
of the entire prescribed positive diagram strictly below its last
point. In fact the diagram, with witnesses to its designated pins,
cannot occur in the open part of any interval reached from the
chosen point, even in a stretched positive copy.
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


def Passes (d x : Ω) (G : Finset Ω) :=
  ∀ y, Pin d y → ∀ H : Finset Ω, H ⊆ G → ToPivot d y H → Echo x H (H.erase y)

theorem Passes.pull (v : Passes d x G) (k : Pin a x) : Passes d a G :=
  fun _ h _ sub t => (v _ h _ sub t).pull k

theorem passes_of_positive (id : d ∈ G) (k : PosCopy d G f)
    (r : ∀ y ∈ G, Pin d y → Pin (f d) (f y)) : Passes d (f d) G := by
  intro y h H s t
  have sub := (Finset.erase_subset y H).trans s
  refine AtPin.echo (f:=f) ⟨r _ (s t.1) h,?_,fun _ i _ j => k.1 _ (sub i) _ (sub j),
    fun _ _ u => k.2.2 _ _ (fun _ i => sub (u _ i)),?_⟩
  · intro z i
    obtain ⟨n,j⟩ := Finset.mem_erase.mp i
    have v := t.2 _ j
    exact ⟨v.1.lt_or_eq.elim (fun l => (k.1 _ id _ (sub i) l).le) (fun l => (congrArg f l).le),
      k.1 _ (sub i) _ (s t.1) (v.2.lt_of_ne n)⟩
  intro xs n u z i j w
  have m : z = y := of_not_not (fun a => j (Finset.mem_erase.mpr ⟨a,i⟩))
  have b := k.2.2 (xs ++ [z]) n
    (fun _ v => (List.mem_append.mp v).elim (fun t => sub (u _ t))
      (fun a => (List.mem_singleton.mp a).symm ▸ s i)) w
  rwa [List.map_append,List.map_singleton,m] at b

structure FirstTests (d x p : Ω) (G F : Finset Ω) : Prop where
  stop : Stopped p
  prev : ∃ a, a ⋖ p
  low : ∀ z ∈ F, z < p
  above : p ≤ x
  test : Tests F d x
  accepts : Passes d x G
  least : ∀ a, p ≤ a → Tests F d a → Passes d a G → x ≤ a

variable (reg : Reg Ω)

include reg in
theorem FirstTests.first (v : FirstTests d x p G F) : First x := by
  intro a k
  have pa : p ≤ a := le_of_not_gt (fun t => v.stop _ t (k.reach.trim t.le v.above))
  exact k.lt.not_ge (v.least _ pa
    ((reach_tests reg v.stop pa v.low k.reach).mpr v.test) (v.accepts.pull k))

local notation "D" => leastPosCoreI reg

theorem first_tests (high : ∀ z ∈ G, D ≤ z) (low : ∀ z ∈ F, z ≤ b) (bd : b < D) :
    ∃ x p, Inside F b D x ∧ First x ∧ b < p ∧ FirstTests D x p G F := by
  obtain ⟨p,pd,l,s,o⟩ := stopped_successor reg bd
  obtain ⟨a,k,_,h⟩ := simultaneous_tests reg high (fun _ i => (low _ i).trans l.le) pd
  let A := {z | p ≤ z ∧ Tests F D z ∧ Passes D z G}
  have ia : a ∈ A := ⟨k.1.le,k.2.2,fun _ v _ j t => h _ v _ j t.1 (fun _ m => (t.2 _ m).2)⟩
  let x := wellFounded_lt.min A ⟨_,ia⟩
  have ix : x ∈ A := wellFounded_lt.min_mem A _
  have t : FirstTests D x p G F := ⟨s,o,fun _ i => (low _ i).trans_lt l,ix.1,ix.2.1,ix.2.2,
    fun _ i j m => wellFounded_lt.min_le (s:=A) ⟨i,j,m⟩⟩
  exact ⟨x,p,⟨l.trans_le ix.1,(wellFounded_lt.min_le ia).trans_lt k.2.1,ix.2.1⟩,t.first reg,l,t⟩

variable {reg : Reg Ω}

def Witnessed (d : Ω) (G H : Finset Ω) :=
  G ⊆ H ∧ ∀ y ∈ G, Pin d y → ∃ z ∈ H, Fact [d,y,z] 1

theorem witnessed_steps (reg : Reg Ω) (d : Ω) (G : Finset Ω) :
    Witnessed d G (G ∪ G.image (stepUp reg)) :=
  ⟨Finset.subset_union_left,fun y i k =>
    ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _ i),k.at_succ (cov_step reg y)⟩⟩

theorem FirstTests.blocks (v : FirstTests d x p G F) (id : d ∈ G)
    (w : Witnessed d G H) (k : PosCopy d H f) (h : p ≤ f d)
    (t : Tests F d (f d)) : x ≤ f d := by
  refine v.least _ h t (passes_of_positive id (posCopy_mono_subset k w.1) ?_)
  intro y i u
  obtain ⟨z,j,b⟩ := w.2 y i u
  exact ⟨f z,k.2.2 [d,y,z] 1 (by simp [w.1 id,w.1 i,j]) b⟩

theorem FirstTests.forbids (v : FirstTests d x p G F) (id : d ∈ G)
    (w : Witnessed d G H) (high : ∀ z ∈ H, d ≤ z) (s : H ⊆ A) : ¬ Echo x L A := by
  intro u
  obtain ⟨a,j⟩ := v.prev
  have i := s (w.1 id)
  obtain ⟨f,k⟩ := u (insert a F) (fun _ m =>
    ((Finset.mem_insert.mp m).elim (fun h => h.trans_lt j.1) (v.low _)).trans_le v.above)
  have m : PosCopy d H f :=
    ⟨fun _ r _ t => k.strict _ (s r) _ (s t),fun _ r l => (l.not_ge (high _ r)).elim,
      fun _ _ h => k.positive _ _ (fun _ t => s (h _ t))⟩
  have l : p ≤ f d :=
    le_of_not_gt fun t => j.2 (k.high _ i _ (Finset.mem_insert_self _ _)) t
  have t : Tests F d (f d) := fun _ _ r =>
    (k.test _ i).subset (Finset.subset_insert _ _) _ _ (v.test _ _ r)
  exact (k.low _ i).not_ge (v.blocks id w m l t)

theorem FirstTests.no_open (v : FirstTests d x p G F) (id : d ∈ G)
    (w : Witnessed d G H) (high : ∀ z ∈ H, d ≤ z) (k : PosCopy d H f) (t : Reach x y)
    (lim : ∀ z ∈ H, x ≤ f z ∧ f z < y) : False := by
  obtain ⟨a,j⟩ := v.prev
  let A := insert a F
  have low (z) (m : z ∈ A) : z < x :=
    ((Finset.mem_insert.mp m).elim (fun h => h.trans_lt j.1) (v.low _)).trans_le v.above
  let B := A ∪ H.image f
  have sub : A ⊆ B := Finset.subset_union_left
  have onB (z) (i : z ∈ H) : f z ∈ B := Finset.mem_union_right _ (Finset.mem_image_of_mem _ i)
  have b (z) (i : z ∈ B) : z < y := by
    rcases Finset.mem_union.mp i with h|h
    · exact (low _ h).trans_le t.1
    obtain ⟨r,q,rfl⟩ := Finset.mem_image.mp h
    exact (lim _ q).2
  obtain ⟨g,u,l⟩ := t.2 B b
  have m : PosCopy d H (g ∘ f) := by
    refine ⟨fun _ r _ m i => u.1 _ (onB _ r) _ (onB _ m) (k.1 _ r _ m i),
      fun _ r i => (i.not_ge (high _ r)).elim,?_⟩
    intro xs n h fact
    rw [← List.map_map]
    apply u.2.2 _ _ _ (k.2.2 _ _ h fact)
    intro z i
    obtain ⟨r,q,rfl⟩ := List.mem_map.mp i
    exact onB _ (h _ q)
  have i := w.1 id
  have ma : a ∈ A := Finset.mem_insert_self _ _
  have e := (u.2.1 _ (sub ma) (low _ ma)).symm.trans_lt
    (u.1 _ (sub ma) _ (onB _ i) ((low _ ma).trans_le (lim _ i).1))
  have r : Tests F d (f d) := fun _ _ h =>
    ⟨h.1,lift_fact (t.trim (lim _ i).1 (lim _ i).2.le) (v.test _ _ h).2⟩
  exact (l _ (onB _ i)).not_ge (v.blocks id w m (le_of_not_gt fun t => j.2 e t)
    (r.transfer u ((Finset.subset_insert _ _).trans sub) (fun _ i =>
      (v.low _ i).trans_le v.above) (onB _ i)))


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.passes_of_positive
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.first_tests
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstTests.blocks
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstTests.forbids
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstTests.no_open
