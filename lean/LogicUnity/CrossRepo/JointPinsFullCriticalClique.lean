import LogicUnity.CrossRepo.JointPinsFullCriticalBasic

/-!
# On every list of critical points the image predicate is exactly shape

For a fixed stride and length the truth value is independent of the
chosen increasing indices. For the completion case use a jump and a
second mover, then transfer the entire fact by elementarity.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
open Proofs.III25 RealizeAbstractRestriction
namespace Critical
variable {X : Type v} [LinearOrder X] [WellFoundedLT X]
  {B : EmbeddingAlgebra.{v,w} X} (z : B.A) {i j m n : ℕ}
local notation "g" => gamma B z
variable {r : ℕ} {f h : X → X} {p q : ℕ → ℕ} {x y : ℕ → X}
open SubtleReflection (Refl)
local notation "Ft" => SubtleOmega.Fact
local notation "Form" => ReflectionCompletion.ShapedFacts.Shape
variable {xs ys : List X} {c : X} {l : ℕ}

variable {z} (d : Logical (B:=B) z)

include d in
theorem mover (h : i < j) :
    MoverI (B.act (jump (B:=B) z i j)) (g i) := by
  rw [←cut z h]
  exact (d _ _ h).mover (B.crit_fix _) (B.crit_lt _)

variable (L : Leveled)
include L d

theorem suitable_example (s : 2 ≤ l) :
    ∃ ys : List X, Marked (B:=B) z ys ∧ ys.length = 2*l+1 ∧ Ft ys l := by
  let j := B.act (jump (B:=B) z 0 l)
  let k := B.act (jump (B:=B) z 0 1)
  let A := (List.range l).map (g)
  have u : MoverI j (g 0) := mover d (by omega)
  have v : MoverI k (g 0) := mover d (by decide)
  have mj : ∀ x ∈ Set.range g, j x ∈ Set.range g := by
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(RealizeAbstractTables.acts B z L _ i).symm⟩
  have m : Marked (B:=B) z A := by
    intro x h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨i,rfl⟩
  have len : A.length = l := by simp [A]
  have start : ∃ T, A = g 0 :: k (g 0) :: T := by
    have b : k (g 0) = g 1 := sends z (by decide)
    rw [b]
    unfold A
    rw [show l = l-2+1+1 by omega,List.range_succ_eq_map,List.range_succ_eq_map]
    exact ⟨_,rfl⟩
  have hd : A.head? = some (g 0) := by obtain ⟨T,e⟩ := start;rw [e];rfl
  have inc : A.Pairwise (· < ·) :=
    List.pairwise_map.mpr (List.pairwise_lt_range.imp fun a => strict B z a)
  have bound : ∀ x ∈ A, x < j (g 0) := by
    intro x hx
    obtain ⟨i,b,rfl⟩ := List.mem_map.mp hx
    exact (strict B z (List.mem_range.mp b)).trans_eq (sends z (by omega)).symm
  have f := double_complete u v (fun xs n => ((d _ _ (show 0 < l by omega)).facts xs n).mpr)
    le_rfl A hd inc bound start
  rw [len] at f
  refine ⟨_,?_,by simp [len];omega,f⟩
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact m x h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨y,e,rfl⟩ := List.mem_map.mp h
    exact mj y (m y e)
  rw [List.mem_singleton] at h
  rw [h]
  exact mj _ (mj _ ⟨0,rfl⟩)

theorem fact_iff (a : Marked (B:=B) z xs) (l : ℕ) :
    Ft xs l ↔ Form xs l := by
  refine ⟨fact_shape,fun q => ?_⟩
  obtain ⟨b,p,f⟩ := q
  by_cases h : Suitable xs l
  · obtain ⟨ys,m,len,u⟩ := suitable_example d L h.2
    exact (logical_eq L d a m b (fact_shape u).1 (h.1.trans len.symm) l).mpr u
  have e := List.getLast?_eq_some_getLast (l:=xs) (List.ne_nil_of_length_pos (by omega))
  exact fact_of_basic e (basic L d a b p f e) h


end Critical

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.mover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.suitable_example
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.fact_iff
