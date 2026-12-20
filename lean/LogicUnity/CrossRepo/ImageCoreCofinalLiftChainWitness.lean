import LogicUnity.CrossRepo.ImageCoreCofinalLiftWideChains

/-!
# Positive finite witnesses for arbitrarily long all-width chains

Fix three points forming a row above the first uncountable cut.
Enlarge a countable diagram hull repeatedly, moving its image
of the cut strictly upward at every step. Each move supplies an
edge whose roof is the head of the retained row in the larger
collapse. All edges therefore remain all-width after any positive
copy of this finite certificate.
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


def ActiveEdge (a b : Ω) := ∃ x y z, Fact [a,b,x] 1 ∧ Fact [x,y,z] 1

def ActiveChain : ℕ → Ω → Ω → Prop
  | 0, a, b => ActiveEdge a b
  | n+1, a, b => ∃ t, ActiveChain n a t ∧ ActiveEdge t b

theorem ActiveEdge.lt (v : ActiveEdge a b) : a < b := by
  obtain ⟨_,_,_,u,_⟩ := v
  exact (triple_shape u).1

theorem ActiveChain.lt (v : ActiveChain n a b) : a < b := by
  induction n generalizing b with
  | zero => exact ActiveEdge.lt v
  | succ n ih =>
    obtain ⟨t,k,m⟩ := v
    exact (ih k).trans m.lt

variable (reg : Reg Ω)

theorem ActiveEdge.test (v : ActiveEdge a b) :
    ∃ F : Finset Ω, a ∈ F ∧ b ∈ F ∧ (∀ t ∈ F, a ≤ t) ∧
      ∀ f, PosCopy d F f → Wide reg (f a) (f b) := by
  obtain ⟨x,y,z,u,w⟩ := v
  obtain ⟨ab,bx⟩ := triple_shape u
  obtain ⟨xy,yz⟩ := triple_shape w
  have ax := ab.trans bx
  exact ⟨{a,b,x,y,z},by simp,by simp,by simp [ab.le,ax.le,(ax.trans xy).le,
    (ax.trans (xy.trans yz)).le],fun f k => wide_of_active_roof reg
      (k.2.2 [a,b,x] 1 (by simp) u) (d:=f y) ⟨f z,k.2.2 [x,y,z] 1 (by simp) w⟩⟩

theorem ActiveChain.test (v : ActiveChain n a b) :
    ∃ F : Finset Ω, a ∈ F ∧ b ∈ F ∧ (∀ t ∈ F, a ≤ t) ∧
      ∀ f, PosCopy d F f → WideChain reg n (f a) (f b) := by
  induction n generalizing b with
  | zero => exact ActiveEdge.test reg v
  | succ n ih =>
    obtain ⟨t,k,m⟩ := v
    obtain ⟨F,i,_,l,q⟩ := ih k
    obtain ⟨G,_,j,r,p⟩ := m.test reg (d:=d)
    refine ⟨F ∪ G,Finset.mem_union_left _ i,Finset.mem_union_right _ j,?_,?_⟩
    · intro x h
      exact (Finset.mem_union.mp h).elim (l x) (fun w => k.lt.le.trans (r _ w))
    intro f w
    exact ⟨_,q f (posCopy_mono_subset w Finset.subset_union_left),
      p f (posCopy_mono_subset w Finset.subset_union_right)⟩

section
variable {Λ : Type 1} [LinearOrder Λ] [WellFoundedLT Λ]
variable {p x y z : Λ}

include reg in
theorem UncountableCut.active_chain (k : UncountableCut p) (u : ∀ x : Λ, ∃ y, x < y)
    (ca : (Set.Iio a).Countable) (l : p < x) (h : Fact [x,y,z] 1) (n : ℕ) :
    ∃ (C : Set Λ) (g : Λ → Ω) (r : Ω), {x,y,z} ⊆ C ∧ p ∈ C ∧
      DiagramHull C ∧ Collapse C g ∧ a < r ∧ ActiveChain n r (g p) := by
  have ix : x ∈ ({x,y,z} : Set Λ) := by simp
  have iy : y ∈ ({x,y,z} : Set Λ) := by simp
  have iz : z ∈ ({x,y,z} : Set Λ) := by simp
  induction n with
  | zero =>
    obtain ⟨C,g,r,sub,i,d,m,b,_,w⟩ := k.roofs (A:={x,y,z}) reg u (by simp) ca
    exact ⟨C,g,r,sub,i,d,m,b,g x,g y,g z,w _ ix l,
      (m.facts [x,y,z] 1 (by simp [sub ix,sub iy,sub iz])).mp h⟩
  | succ n ih =>
    obtain ⟨B,f,r,sub,i,d,m,b,t⟩ := ih
    obtain ⟨s,e,j⟩ := k.sub d
    obtain ⟨C,q,o⟩ := exists_diagramHull s (d.count.insert s)
    obtain ⟨g,v⟩ := o.collapse reg u
    have bc : B ⊆ C := (Set.subset_insert _ _).trans q
    have w := m.moved v d bc i k.2 (q (Set.mem_insert _ _)) e j
    exact ⟨C,g,r,sub.trans bc,bc i,o,v,b,_,t,g x,g y,g z,
      m.long_row v d bc i k (sub ix) l w,
      (v.facts [x,y,z] 1 (by simp [bc (sub ix),bc (sub iy),bc (sub iz)])).mp h⟩

end

include reg in
theorem active_chain (ca : (Set.Iio a).Countable) (n : ℕ) :
    ∃ x y, a < x ∧ ActiveChain n x y := by
  obtain ⟨p,k⟩ : ∃ p : Ordinal.{0}, UncountableCut p := ⟨_,uncountable_ordinal⟩
  obtain ⟨x,y,z,l,h⟩ := SetHull.above p
  obtain ⟨_,_,r,_,_,_,_,b,t⟩ := k.active_chain reg (reg_nomax reg_ordinal) ca l h n
  exact ⟨r,_,b,t⟩

local notation "D" => leastPosCoreI reg

theorem wide_chain_below (n : ℕ) (low : ∀ x ∈ F, x < D) (bd : b < D) :
    ∃ x y, Inside F b D x ∧ Inside F b D y ∧ WideChain reg n x y := by
  obtain ⟨x,y,l,t⟩ := active_chain reg (Iio_leastPosCoreI_countable reg) n
  obtain ⟨G,i,j,u,v⟩ := t.test reg (d:=D)
  obtain ⟨f,k,q,m⟩ := screened_positive reg low (fun _ i => l.le.trans (u _ i)) bd
  exact ⟨f x,f y,⟨(q _ i).1,(q _ i).2,m _ i⟩,⟨(q _ j).1,(q _ j).2,m _ j⟩,v _ k⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ActiveChain.test
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UncountableCut.active_chain
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.active_chain
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.wide_chain_below
