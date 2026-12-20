import LogicUnity.CrossRepo.ImageCoreCofinalLiftCoherentCopies

/-!
# A single simultaneous decision on every row of any finite support

The limit relation contains the original facts. A positive
ultrafilter giving equality on the entire order exists exactly
at a signed core.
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

def RealizesLimit (U : Ultrafilter (Ω → Ω)) (F : Finset Ω) (f : Ω → Ω) :=
  ∀ xs l, (∀ y ∈ xs, y ∈ F) → (Fact (xs.map f) l ↔ LimitFact U xs l)

theorem Coherent.realize (h : Coherent d U) (F : Finset Ω) :
    ∀ᶠ f in U.toFilter, RealizesLimit U F f := by
  let T := (F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card+1)
  have k : ∀ᶠ f in U.toFilter, ∀ i ∈ T, Fact (i.1.map f) i.2 ↔ LimitFact U i.1 i.2 :=
    (eventually_all_finset T).mpr fun _ _ => limit_decides ..
  refine (k.and (h F)).mono ?_
  rintro f ⟨m,s,_⟩ xs l sub
  have test (sh : ShapedFacts.Shape xs l) : (xs,l) ∈ T := by
    have sel := sorted_test sh.1 sub
    have z := (List.mem_sublists.mp (List.mem_toFinset.mp sel)).length_le
    rw [Finset.length_sort] at z
    exact Finset.mem_product.mpr ⟨sel,Finset.mem_range.mpr
      (show l < F.card + 1 from by have := sh.2.2;omega)⟩
  refine ⟨fun t => (m (xs,l) (test ?_)).mp t,fun t => (m (xs,l) (test (h.shape t))).mpr t⟩
  exact (shape_map_iff_of_strictMonoOn s.1 sub).mpr (fact_shape t)

theorem Coherent.fixed (h : Coherent d U) (low : ∀ z ∈ xs, z < d) :
    LimitFact U xs l ↔ Fact xs l := by
  refine ⟨fun t => ?_,h.includes⟩
  obtain ⟨f,k,v⟩ := ((h xs.toFinset).and t).exists
  rwa [List.map_congr_left (f:=f) (g:=id) (fun _ i =>
    k.1.2.1 _ (List.mem_toFinset.mpr i) (low _ i)),List.map_id] at v

theorem coherent_signed_iff : CoreI d ↔
    ∃ U, Coherent d U ∧ ∀ xs l, LimitFact U xs l → Fact xs l := by
  constructor
  · intro t
    obtain ⟨U,h⟩ := simultaneous (fun F f => Copy d F f ∧ ∀ y ∈ F, f y < d)
      (fun s k => ⟨copy_mono_subset k.1 s,fun _ i => k.2 _ (s i)⟩) t
    refine ⟨U,fun F => (h F).mono (fun _ k => ⟨posCopy_of_copy k.1,k.2⟩),?_⟩
    intro xs l s
    obtain ⟨_,k,m⟩ := ((h xs.toFinset).and s).exists
    exact (k.1.2.2 _ _ (fun _ i => List.mem_toFinset.mpr i)).mpr m
  rintro ⟨U,h,e⟩ F
  obtain ⟨f,⟨k,m⟩,r⟩ := ((h F).and (h.realize F)).exists
  exact ⟨f,⟨k.1,k.2.1,fun xs l s =>
    ⟨k.2.2 xs l s,fun a => e _ _ ((r xs l s).mp a)⟩⟩,m⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.realize
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.fixed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.coherent_signed_iff
