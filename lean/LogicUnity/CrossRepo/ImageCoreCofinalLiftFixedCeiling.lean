import LogicUnity.CrossRepo.ImageCoreCofinalLiftUnitLoss

/-!
# A forced endpoint and the least head at successive roofs

For every unit loss above D, a fixed finite support forces the
endpoint to stay put in every positive self-placement fixing D.
A triple ending one step later therefore supplies cofinally many
new heads for a triple at the endpoint itself.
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

open Filter
variable {U : Ultrafilter (Ω → Ω)}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "R" => reachRoot reg

def CeilingGuard (a p : Ω) (F : Finset Ω) :=
  (∀ z ∈ F, z ≤ p) ∧ p ∈ F ∧ ∀ f, PosCopy a F f → p ≤ f p

theorem UnitLoss.guard (v : UnitLoss reg a p) : ∃ F, CeilingGuard a p F := by
  unfold UnitLoss Local at v
  push Not at v
  obtain ⟨G,h,k⟩ := v
  have b (z) (i : z ∈ G) : z ≤ p := le_of_not_gt fun t => (cov_step reg _).2 t (h _ i)
  have s := Finset.subset_insert p G
  have j := Finset.mem_insert_self p G
  refine ⟨insert p G,⟨fun _ i => (Finset.mem_insert.mp i).elim Eq.le (b _),j,?_⟩⟩
  intro f t
  obtain ⟨x,i,m⟩ := k f (posCopy_mono_subset t s)
  exact m.trans ((b _ i).lt_or_eq.elim (fun e => (t.1 _ (s i) _ j e).le)
    (fun e => (congrArg f e).le))

theorem CeilingGuard.fixed (g : CeilingGuard a p F) (s : F ⊆ G) (ab : a ≤ b)
    (k : PosCopy b G f) (u : f p ≤ p) : f p = p :=
  le_antisymm u (g.2.2 _ (posCopy_mono_param ab (posCopy_mono_subset k s)))

theorem predecessor_triple (c : p ⋖ q) (h : Fact [x,y,q] 1) (j : y < p) :
    Fact [x,y,p] 1 := by
  obtain ⟨xy,yq⟩ := triple_shape h
  refine (triple_iff xy j).mpr ?_
  intro F i b
  have s := Finset.subset_insert p F
  have m := Finset.mem_insert_self p F
  obtain ⟨f,k,t,u⟩ := (triple_iff xy yq).mp h (insert p F) (s i)
    (fun _ r => (Finset.mem_insert.mp r).elim (fun e => e.trans_lt c.1)
      (fun a => (b _ a).trans c.1))
  have l : f p ≤ p := le_of_not_gt fun e => c.2 e (u _ m)
  exact ⟨f,posCopy_mono_subset k s,t,fun _ i => (k.1 _ (s i) _ m (b _ i)).trans_le l⟩

theorem UnitLoss.predecessors (v : UnitLoss reg a p) (ax : a ≤ x) (xp : x < p)
    (h : Fact [x,y,stepUp reg p] 1) (b : r < x) :
    ∃ u, r < u ∧ u < x ∧ Fact [u,x,p] 1 := by
  obtain ⟨F,w⟩ := v.guard reg
  obtain ⟨xy,yq⟩ := triple_shape h
  let G := insert r (insert x (insert y F))
  have s : F ⊆ G := fun _ i => by simp [G,i]
  have i : r ∈ G := by simp [G]
  have j : x ∈ G := by simp [G]
  have m : y ∈ G := by simp [G]
  have t := cov_step reg p
  have low (z) (k : z ∈ G) : z < stepUp reg p := by
    simp only [G,Finset.mem_insert] at k
    rcases k with rfl|rfl|rfl|k
    exacts [b.trans (xy.trans yq),xy.trans yq,yq,(w.1 _ k).trans_lt t.1]
  obtain ⟨f,k,e,l⟩ := (triple_iff xy yq).mp h G m low
  have fp := w.fixed s ax k (le_of_not_gt fun u => t.2 u (l _ (s w.2.1)))
  have yp : y < p := (le_of_not_gt (fun u => t.2 u yq)).lt_of_ne
    (fun u => xp.ne (e.symm.trans ((congrArg f u).trans fp)))
  have u := k.2.2 [x,y,p] 1 (by simp [j,m,s w.2.1]) (predecessor_triple t h yp)
  simp only [List.map_cons,List.map_nil,e,fp] at u
  exact ⟨f x,(k.2.1 _ i b).symm.trans_lt (k.1 _ i _ j b),(triple_shape u).1,u⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.guard
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.predecessor_triple
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.predecessors

