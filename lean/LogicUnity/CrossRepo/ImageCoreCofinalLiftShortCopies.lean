import LogicUnity.CrossRepo.ImageCoreCofinalLiftPinnedRoofs

/-!
# Exact positive images of diagrams with short edges

On a near diagram only triple reflection is needed, even if its
positive image has no sparsity assumptions. For a generated short
diagram each used edge is also marked by the root. A finite bound
on the root's widths then eliminates every other image triple
whose head or pivot was a marked roof.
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


def TripleBack (G : Finset Ω) (f : Ω → Ω) :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, x < y → y < z → Fact [f x,f y,f z] 1 → Fact [x,y,z] 1

theorem Near.signed (v : Near G) (k : PosCopy d G f) (t : TripleBack G f) :
    Copy d G f := by
  have refl (x) (i : x ∈ G) (y) (j : y ∈ G) (w : f x < f y) : x < y := by
    by_contra! n
    rcases n.eq_or_lt with e|e
    · exact w.ne (congrArg f e.symm)
    exact w.asymm (k.1 _ j _ i e)
  have near : Near (G.image f) := by
    intro a m b n c p h u r w
    obtain ⟨x,i,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp n
    obtain ⟨z,l,rfl⟩ := Finset.mem_image.mp p
    obtain ⟨u,s,rfl⟩ := Finset.mem_image.mp r
    obtain ⟨xy,yz⟩ := triple_shape h
    have q := t _ i _ j _ l (refl _ i _ j xy) (refl _ j _ l yz) h
    exact le_of_not_gt fun e =>
      (v _ i _ j _ l q _ s (refl _ j _ s w)).not_gt (refl _ s _ l e)
  refine ⟨k.1,k.2.1,fun zs l m => ⟨k.2.2 _ _ m,?_⟩⟩
  intro h
  have sh := (shape_map_iff_of_strictMonoOn k.1 m).mpr (fact_shape h)
  rcases lt_or_ge zs.length (l+2) with n|n
  · exact (fact_iff_shape_of_len_lt n).mpr sh
  have mapped (x) (i : x ∈ zs.map f) : x ∈ G.image f := by
    obtain ⟨_,j,rfl⟩ := List.mem_map.mp i
    exact Finset.mem_image_of_mem _ (m _ j)
  have n' : zs.length = l+2 := by simpa using near.short mapped h (by simpa using n)
  have ne : zs ≠ [] := by intro t; simp [t] at n
  have top := List.getLast?_eq_some_getLast ne
  have eq : (zs.map f).getLast? = some (f (zs.getLast ne)) := by
    rw [List.getLast?_map,top];rfl
  have xy : zs[0]'(by omega) < zs[l]'(by omega) := List.pairwise_iff_getElem.mp sh.1 _ _ _ _ sh.2.1
  have yz : zs[l]'(by omega) < zs.getLast ne := by
    rw [List.getLast_eq_getElem ne]
    exact List.pairwise_iff_getElem.mp sh.1 _ _ _ _ (by omega)
  rw [one_pin_iff sh n' top]
  rw [one_pin_iff (fact_shape h) (by simpa using n') eq,List.getElem_map,List.getElem_map] at h
  exact t _ (m _ (List.getElem_mem _)) _ (m _ (List.getElem_mem _)) _
    (m _ (List.getLast_mem ne)) xy yz h

variable {reg : Reg Ω}

theorem Generated.head_pin (u : Generated reg d G) (v : ShortEdges G)
    (i : x ∈ G) (h : Pin x y) : d = x ∨ Pin d x := by
  rcases (u.high _ i).eq_or_lt with e|e
  · exact .inl e
  rcases u.step _ i e with k|⟨a,j,b,m,n⟩
  · exact .inr k.1
  exact (h.no_prev _ (v _ j _ m _ i n)).elim

theorem Generated.mark (u : Generated reg d G) (v : ShortEdges G)
    (j : y ∈ G) (l : z ∈ G) (w : Edge G y z) : Fact [d,y,z] 1 := by
  obtain ⟨x,i,s⟩ := w
  have h : Pin x y := ⟨z,s⟩
  rcases u.head_pin v i h with e|e
  · rwa [e]
  exact (e.trans h).at_succ (v _ i _ j _ l s)

theorem Generated.free_pair (u : Generated reg d G) (v : ShortEdges G)
    (k : PosCopy p G f) (c : Cap reg n (f d))
    (i : x ∈ G) (j : y ∈ G) (dx : d < x) (w : Fact [f x,f y,f z] 1) :
    Free G x ∧ Free G y := by
  have mark (a) (m : a ∈ G) (b) (h : b ∈ G) (e : Edge G a b) : Fact [f d,f a,f b] 1 :=
    k.2.2 [d,a,b] 1 (by simp [u.root,m,h]) (u.mark v m h e)
  constructor
  · intro a m h
    have s := mark _ m _ i h
    obtain ⟨_,t⟩ := run_limit reg (triple_shape s).2 (c.bound s)
    exact no_triple_succ t _ _ w
  intro a m h
  exact c.no_pin (mark _ m _ j h) (k.1 _ u.root _ i dx) ⟨_,w⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Near.signed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.mark
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.free_pair

