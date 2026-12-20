import LogicUnity.CrossRepo.ImageCoreCofinalLiftPartialBlock

/-!
# Projecting an arbitrary multiple of a reflection stride

Iterating a reflection on its finite image gives a simultaneous
shift by any prescribed multiple of its stride. All the old
relations stay positive and all images stay below the same roof.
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


def Moves (xs : List Ω) (l : ℕ) (F : Finset Ω) (f : Ω → Ω) :=
  ∀ i a b, xs[i]? = some a → xs[i+l]? = some b → b ∈ F → f b = a

theorem stride_test (h : Fact (xs ++ [z]) l) (hd : xs.head? = some a)
    (n : ℕ) (low : ∀ y ∈ F, y < z) :
    ∃ f, PosCopy a F f ∧ Moves xs (n*l) F f ∧ ∀ y ∈ F, f y < z := by
  induction n generalizing F with
  | zero =>
    refine ⟨id,posCopy_id _ _,?_,low⟩
    intro i p q u v _
    simp only [Nat.zero_mul,Nat.add_zero] at v
    exact Option.some.inj (v.symm.trans u)
  | succ n ih =>
    have r := (fact_unfold (c:=z) (by simp) h).1.2.1
    rw [List.dropLast_concat] at r
    obtain ⟨f,b,m,e,t,k⟩ := bounded_refl (before_last h) r low
    have u : PosCopy a F f := by
      refine ⟨m,?_,fun _ _ v s => k _ _ s v⟩
      intro y j o
      apply e _ j
      intro p i
      obtain ⟨w,g,rfl⟩ := List.mem_iff_getElem.mp i
      have p := (List.pairwise_append.mp (fact_shape h).1).1
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
      exact o.trans_le (hd.ge.trans (low_of_at p g (Nat.zero_le _) le_rfl))
    have lim (x) (i : x ∈ F.image f) : x < z := by
      obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
      exact b _ j
    obtain ⟨g,c,d,w⟩ := ih lim
    have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
    refine ⟨g ∘ f,posCopy_comp le_rfl u sub c,?_,fun _ i => w _ (sub _ i)⟩
    intro i x y v j o
    rw [Nat.succ_mul,←Nat.add_assoc] at j
    have r := (List.getElem?_eq_some_iff.mp j).1
    have a' : i+n*l < xs.length := by omega
    have s := List.getElem?_eq_getElem a'
    have p := t _ _ _ s j o
    exact (congrArg g p).trans (d _ x _ v s (p ▸ sub _ o))

theorem stride_refl (h : Fact (xs ++ [z]) l) (hd : xs.head? = some a)
    (i : a ∈ ys) (n : ℕ)
    (select : ∀ j x y, ys[j]? = some x → ys[j+m]? = some y →
      ∃ k, xs[k]? = some x ∧ xs[k+n*l]? = some y) :
    Refl (BelowR Fact z) ys z m := by
  intro F low
  obtain ⟨f,k,u,w⟩ := stride_test h hd n low
  refine ⟨f,k.1,fun _ l s => k.2.1 _ l (s _ i),?_,?_⟩
  · intro j x y p t d
    obtain ⟨r,e,b⟩ := select _ _ _ p t
    exact u _ _ _ e b d
  intro v j g t
  refine ⟨k.2.2 v j t g.1,?_⟩
  intro y r
  obtain ⟨x,i,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? r)
  exact w _ (t _ i)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.stride_test
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.stride_refl
