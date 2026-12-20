import LogicUnity.CrossRepo.ImageCoreCofinalLiftPositiveTables

/-!
# Relabelling finite terminal tests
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


variable {H' A' : Finset Ω}

theorem TestMap.trace (v : TestMap H A H' A' f) (s : A ⊆ H)
    (u : Trace x H' A' F g) : Trace x H A F (g ∘ f) := by
  have sub (z) (i : z ∈ A) := (v.mem _ (s i)).mp i
  have map (zs : List Ω) (t : ∀ z ∈ zs, z ∈ A) (a) (i : a ∈ zs.map f) : a ∈ A' := by
    obtain ⟨z,j,rfl⟩ := List.mem_map.mp i
    exact sub _ (t _ j)
  refine ⟨fun _ i _ j t => u.strict _ (sub _ i) _ (sub _ j) (v.strict _ (s i) _ (s j) t),
    fun _ i => u.low _ (sub _ i),fun _ i => u.high _ (sub _ i),fun _ i => u.test _ (sub _ i),
    ?_,?_⟩
  · intro zs l t h
    rw [← List.map_map]
    exact u.positive _ _ (map _ t) (v.facts _ _ (fun _ i => s (t _ i)) h)
  intro zs l t a i j h
  have k := v.facts (zs ++ [a]) l
    (fun _ r => (List.mem_append.mp r).elim (fun p => s (t _ p))
      (fun p => (List.mem_singleton.mp p).symm ▸ i)) h
  rw [List.map_append,List.map_singleton] at k
  rw [← List.map_map]
  exact u.endrow _ _ (map _ t) _ (v.on _ i) (mt (v.mem _ i).mpr j) k

theorem TestMap.echo (v : TestMap H A H' A' f) (s : A ⊆ H)
    (u : Echo x H' A') : Echo x H A := by
  intro F low
  obtain ⟨g,k⟩ := u F low
  exact ⟨_,v.trace s k⟩

def Describes (q : SmallTable (Fin n)) (H A : Finset Ω) :=
  A ⊆ H ∧ ∃ w : Fin n → Ω, smallTable w A = q ∧ ∀ z, z ∈ H ↔ ∃ i, w i = z

theorem describes (s : A ⊆ H) :
    ∃ q : SmallTable (Fin H.card), Describes q H A := by
  let w := (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
  refine ⟨_,s,fun i => (w i).1,rfl,?_⟩
  intro z
  constructor
  · intro i
    exact ⟨w.symm ⟨z,i⟩,congrArg Subtype.val (w.apply_symm_apply _)⟩
  rintro ⟨i,rfl⟩
  exact (w i).2

variable {T : SmallTable (Fin n)}

theorem Describes.test (a : Describes T H A) (b : Describes T H' A') :
    ∃ f, TestMap H A H' A' f := by
  obtain ⟨_,_,u,i⟩ := a
  obtain ⟨_,_,v,j⟩ := b
  exact table_map (u.trans v.symm) i j

theorem Describes.echo (a : Describes T H A) (b : Describes T H' A') :
    Echo x H A ↔ Echo x H' A' := by
  obtain ⟨_,u⟩ := a.test b
  obtain ⟨_,v⟩ := b.test a
  exact ⟨v.echo b.1,u.echo a.1⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.TestMap.trace
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.describes
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Describes.echo

