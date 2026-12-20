import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitLoss

/-!
# Interior extra signs force a fixed positive discrepancy

The same finite extension test survives every finite enlargement,
with all decisions of the limit and arbitrarily many low tests.
Its support is entirely below the original roof.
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

def Unexpected (d c : Ω) (U : Ultrafilter (Ω → Ω)) (xs : List Ω) (l : ℕ) :=
  ∃ T : ExtensionTest Ω, T.valid d c xs l ∧ ¬ T.holds d c xs l id ∧
    ∀ᶠ f in U.toFilter, T.holds d c xs l f

theorem Coherent.unexpected (h : Coherent d U)
    (s : Cut d) (r : OpenReach d c) (hi : ∀ z ∈ xs ++ [c], d < z)
    (t : ExtraSign U (xs ++ [c]) l) : Unexpected d c U xs l := by
  have sh := h.shape t.2
  have lim (z) (i : z ∈ xs) : d < z ∧ z < c :=
    ⟨hi _ (List.mem_append_left _ i),
      (List.pairwise_append.mp sh.1).2.2 _ i c (List.mem_singleton_self _)⟩
  obtain ⟨T,v,m⟩ := ExtensionTest.missing s r
    (hi _ (List.mem_append_right _ (List.mem_singleton_self _))) lim sh t.1
  let H := (xs ++ [c]).toFinset ∪ T.support
  have k (x) (i : x ∈ xs ++ [c]) : x ∈ H :=
    Finset.mem_union_left _ (List.mem_toFinset.mpr i)
  exact ⟨T,v,m,((h H).and t.2).mono fun _ e =>
    T.forced v lim k Finset.subset_union_right e.1.1 e.2⟩

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem Coherent.internal_extra (h : Coherent D U) (hi : ∀ z ∈ zs, D < z)
    (t : ExtraSign U zs l) :
    ∃ xs c, zs = xs ++ [c] ∧ Unexpected D c U xs l := by
  have sh := h.shape t.2
  have a := sh.2.2
  have ne := List.ne_nil_of_length_pos (by omega : 0 < zs.length)
  have v : ∃ xs c, zs = xs ++ [c] := ⟨_,_,(List.dropLast_append_getLast ne).symm⟩
  obtain ⟨xs,c,rfl⟩ := v
  have b := hi c (List.mem_append_right _ (List.mem_singleton_self _))
  have r : Reach D c := ⟨b.le,Local.of_covers (leastPosCoreI_posCoreI reg)⟩
  exact ⟨xs,c,rfl,h.unexpected (cut_of_stopped ((least_blocks reg).stopped reg))
    (Reach.open_reach r) hi t⟩

theorem Coherent.passes (h : Coherent D U) (low : ∀ z ∈ F, z < D)
    (high : ∀ z ∈ G, D ≤ z) (bd : b < D) :
    ∀ᶠ f in U.toFilter, ∀ y ∈ G, Inside F b D (f y) := by
  apply (eventually_all_finset G).mpr
  intro y i
  let H := insert y F
  have j : y ∈ H := Finset.mem_insert_self _ _
  refine ((h H).and (h.above bd (high _ i))).mono ?_
  rintro f ⟨k,u,v⟩
  refine ⟨u,v,?_⟩
  intro xs l o
  exact ⟨o.1,positive_type low k.1 (Finset.subset_insert ..) j _ _ o.1
    ((least_terminal reg (high _ i) (fun _ m => low _ (o.1 _ m))).mpr o.2)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.unexpected
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.internal_extra
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.passes

