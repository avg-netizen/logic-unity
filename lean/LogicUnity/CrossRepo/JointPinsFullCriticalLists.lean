import LogicUnity.CrossRepo.JointPinsFullCriticalTypes

/-!
# Normal forms for increasing critical lists

Each finite increasing list extends to an increasing sequence of
dyadic critical points. Under the jump elementarity hypothesis the
image-system truth of two such lists depends only on their length.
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

def Marked (xs : List X) := ∀ x ∈ xs, x ∈ Set.range g

variable {z}

theorem sequence (a : Marked (B:=B) z xs) (b : xs.Pairwise (· < ·)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ i (h : i < xs.length), xs[i] = g (p i) := by
  by_cases h : xs.length = 0
  · exact ⟨id,strictMono_id,fun i e => by omega⟩
  let d := fun i => Function.invFun (g) (xs.getD i (g 0))
  have e (i) (l : i < xs.length) : g (d i) = xs[i] := by
    dsimp [d]
    rw [List.getD_eq_getElem _ _ l]
    exact Function.invFun_eq (a _ (List.getElem_mem _))
  have a' (i j) (t : i < j) (u : j ≤ xs.length-1) : d i < d j := by
    apply (strict B z).lt_iff_lt.mp
    rw [e i (by omega),e j (by omega)]
    exact List.pairwise_iff_getElem.mp b _ _ _ _ t
  obtain ⟨p,hp,u⟩ := prolong a'
  exact ⟨p,hp,fun i v => by rw [u i (by omega),e i v]⟩

theorem of_sequence (a : ∀ i (h : i < xs.length), xs[i] = g (p i)) :
    Marked (B:=B) z xs := by
  intro x hx
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨_,(a i h).symm⟩

theorem of_map (p : ℕ → ℕ) (t : List ℕ) : Marked (B:=B) z (t.map (g ∘ p)) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨_,rfl⟩

theorem logical_eq (L : Leveled) (d : Logical (B:=B) z)
    (mx : Marked (B:=B) z xs) (my : Marked (B:=B) z ys)
    (ax : xs.Pairwise (· < ·)) (ay : ys.Pairwise (· < ·))
    (e : xs.length = ys.length) (l : ℕ) : Ft xs l ↔ Ft ys l := by
  obtain ⟨p,a,u⟩ := sequence mx ax
  obtain ⟨q,b,v⟩ := sequence my ay
  obtain ⟨f,h,k,t,w⟩ := sync z L 0 xs.length a b (Nat.zero_le _) (Nat.zero_le _)
  have eq : xs.map f = ys.map h := by
    apply List.ext_getElem (by simp [e])
    intro i l r
    simp only [List.length_map] at l r
    rw [List.getElem_map,List.getElem_map,u i l,v i r,w i l]
  rw [←(k.logic d).facts,←(t.logic d).facts ys,eq]


end Critical

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.sequence
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.of_sequence
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.of_map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.logical_eq
