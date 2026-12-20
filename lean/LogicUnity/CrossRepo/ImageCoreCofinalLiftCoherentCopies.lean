import LogicUnity.CrossRepo.ImageCoreCofinalLiftExtensionTests
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite

/-!
# Coherent choices over all finite diagrams

The same ultrafilter decides all rows on the entire index order.
No completeness or measure assumption enters the construction.
Every finite block of its decisions still has ordinary witnesses.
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

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem simultaneous (P : Finset Ω → (Ω → Ω) → Prop)
    (down : ∀ {F G f}, F ⊆ G → P G f → P F f) (s : ∀ F, ∃ f, P F f) :
    ∃ U : Ultrafilter (Ω → Ω), ∀ F, ∀ᶠ f in U.toFilter, P F f := by
  classical
  choose m h using s
  let V := Filter.map m (atTop : Filter (Finset Ω))
  refine ⟨Ultrafilter.of V,fun F => Eventually.filter_mono (Ultrafilter.of_le V) ?_⟩
  exact eventually_map.mpr ((eventually_ge_atTop F).mono fun G i => down i (h G))

def Coherent (d : Ω) (U : Ultrafilter (Ω → Ω)) :=
  ∀ F : Finset Ω, ∀ᶠ f in U.toFilter, PosCopy d F f ∧ ∀ y ∈ F, f y < d

def LimitFact (U : Ultrafilter (Ω → Ω)) (xs : List Ω) (l : ℕ) :=
  ∀ᶠ f in U.toFilter, Fact (xs.map f) l

theorem coherent_iff : PosCoreI d ↔ ∃ U, Coherent d U := by
  exact ⟨simultaneous _ (fun s k =>
    ⟨posCopy_mono_subset k.1 s,fun _ i => k.2 _ (s i)⟩),
    fun ⟨_,k⟩ F => (k F).exists⟩

theorem Coherent.includes (h : Coherent d U) (v : Fact xs l) : LimitFact U xs l :=
  (h xs.toFinset).mono fun _ k => k.1.2.2 xs l (fun _ i => List.mem_toFinset.mpr i) v

theorem Coherent.shape (h : Coherent d U) (v : LimitFact U xs l) :
    ShapedFacts.Shape xs l := by
  obtain ⟨_,k,t⟩ := ((h xs.toFinset).and v).exists
  exact (shape_map_iff_of_strictMonoOn k.1.1 (fun _ i => List.mem_toFinset.mpr i)).mpr
    (fact_shape t)

theorem Coherent.above (h : Coherent d U) (v : b < d) (t : d ≤ x) :
    ∀ᶠ f in U.toFilter, b < f x ∧ f x < d := by
  have j : b ∈ ({b,x} : Finset Ω) := by simp
  have i : x ∈ ({b,x} : Finset Ω) := by simp
  exact (h {b,x}).mono fun _ k =>
    ⟨(k.1.2.1 _ j v).symm.trans_lt (k.1.1 _ j _ i (v.trans_le t)),k.2 _ i⟩

theorem limit_decides (U : Ultrafilter (Ω → Ω)) (xs : List Ω) (l : ℕ) :
    ∀ᶠ f in U.toFilter, Fact (xs.map f) l ↔ LimitFact U xs l := by
  rcases U.em (fun f => Fact (xs.map f) l) with h|h
  · exact h.mono fun _ j => iff_of_true j h
  exact h.mono fun _ j => iff_of_false j (Ultrafilter.eventually_not.mp h)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.simultaneous
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.coherent_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.above
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.limit_decides
