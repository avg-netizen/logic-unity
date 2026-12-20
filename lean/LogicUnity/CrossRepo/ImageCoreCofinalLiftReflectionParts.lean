import LogicUnity.CrossRepo.ImageCoreCofinalLiftReplyTests

/-!
# The two possible reflection clauses

The terminal label does not occur in either list. In particular
a failure of the special pointer clause also has a finite test
strictly below the roof.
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


def Part (xs : List Ω) (l : ℕ) (ys : List Ω) (n : ℕ) :=
  (ys = xs ∧ n = l) ∨ (l = 3 ∧ xs.length = 5 ∧ ys = xs.drop 3 ∧ n = 1)

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem Part.sub (u : Part xs l ys n) : ∀ x ∈ ys, x ∈ xs := by
  rcases u with ⟨rfl,_⟩|⟨_,_,rfl,_⟩
  exacts [fun _ => id,fun _ j => List.mem_of_mem_drop j]

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem Part.map (u : Part xs l ys n) (f : Ω → Ω) : Part (xs.map f) l (ys.map f) n := by
  rcases u with ⟨rfl,rfl⟩|⟨rfl,j,rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,by simpa using j,List.map_drop ..,rfl⟩

theorem basic_parts (sh : ShapedFacts.Shape (xs ++ [c]) l) :
    Basic (BelowR Fact c) c (xs ++ [c]) l ↔
      ∀ ys n, Part xs l ys n → Refl (BelowR Fact c) ys c n := by
  have eq (h : xs.length = 5) : (xs ++ [c]).drop 3 = xs.drop 3 ++ [c] :=
    List.drop_append_of_le_length (by omega)
  constructor
  · intro h ys n p
    rcases p with ⟨rfl,rfl⟩|⟨rfl,j,rfl,rfl⟩
    · simpa using h.2.1
    have r := (h.2.2 rfl (by simp [j])).2
    rwa [eq j,List.dropLast_concat] at r
  intro k
  refine ⟨sh,by rw [List.dropLast_concat];exact k _ _ (.inl ⟨rfl,rfl⟩),?_⟩
  intro u n
  have t : xs.length = 5 := by simpa using n
  refine ⟨⟨sh.1.drop,by decide,by simp [t]⟩,?_⟩
  rw [eq t,List.dropLast_concat]
  exact k _ _ (.inr ⟨u,t,rfl,rfl⟩)

theorem part_in_image (v : Fact ((xs ++ [c]).map f) l) (p : Part xs l ys n) :
    Refl (BelowR Fact (f c)) (ys.map f) (f c) n := by
  simp only [List.map_append,List.map_cons,List.map_nil] at v
  exact (basic_parts (fact_shape v)).mp (fact_iff_one_reply.mp v).1 _ _ (p.map f)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.basic_parts
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.part_in_image

