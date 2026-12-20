import LogicUnity.CrossRepo.JointPinsFullCriticalPins

/-!
# Indiscernibility over every earlier point

The two signed languages may be used independently. Variables may
repeat, and named parameters below the starting cut may be mixed with
critical points in any positions.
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

def Logical := ∀ i j, i < j → Elementary (B.act (jump (B:=B) z i j))

def Signed := ∀ i j, i < j → ∀ n (x y : ℕ → X), E n x y ↔
    E n (B.act (jump (B:=B) z i j) ∘ x) (B.act (jump (B:=B) z i j) ∘ y)

def Paired (r n : ℕ) (p q : ℕ → ℕ) (a b : X) :=
  (a = b ∧ a < g r) ∨ ∃ k < n, a = g (p k) ∧ b = g (q k)

variable {z} {x' y' : ℕ → X}

theorem Route.aligned (u : Route (B:=B) z r f) (v : Route (B:=B) z r h)
    (c : ∀ k < n, f (g (p k)) = h (g (q k))) {a b : X}
    (e : Paired (B:=B) z r n p q a b) : f a = h b := by
  rcases e with ⟨rfl,l⟩|⟨k,t,rfl,rfl⟩
  · exact (u.fixed l).trans (v.fixed l).symm
  · exact c k t

theorem Route.logic (d : Logical (B:=B) z) (u : Route (B:=B) z r f) : Elementary f := by
  induction u with
  | nil => exact fun _ _ => Iff.rfl
  | push _ _ e ih => exact (d _ _ e).comp ih

theorem Route.rows (d : Signed (B:=B) z) (u : Route (B:=B) z r f)
    (m : ℕ) (x y : ℕ → X) : E m x y ↔ E m (f ∘ x) (f ∘ y) := by
  induction u with
  | nil => exact Iff.rfl
  | push _ _ e ih => exact ih.trans (d _ _ e _ _ _)

variable (L : Leveled) (a : StrictMono p) (b : StrictMono q)
    (l : r ≤ p 0) (o : r ≤ q 0)
include L a b l o

theorem logic (d : Logical (B:=B) z) (φ : Fm)
    (e : ∀ i < bd φ, Paired (B:=B) z r n p q (x i) (y i)) :
    Sat φ x ↔ Sat φ y := by
  obtain ⟨f,h,u,v,c⟩ := sync z L r n a b l o
  exact (u.logic d φ x).symm.trans ((sat_congr φ (fun i t => u.aligned v c (e i t))).trans
    (v.logic d φ y))

theorem rows (d : Signed (B:=B) z)
    (e : ∀ i ≤ m, Paired (B:=B) z r n p q (x i) (x' i))
    (e' : ∀ i ≤ m, Paired (B:=B) z r n p q (y i) (y' i)) :
    E m x y ↔ E m x' y' := by
  obtain ⟨f,h,u,v,c⟩ := sync z L r n a b l o
  rw [u.rows d m x y,v.rows d m x' y']
  exact ⟨fun t => t.congr (fun i k => u.aligned v c (e i k)) (fun i k => u.aligned v c (e' i k)),
    fun t => t.congr (fun i k => (u.aligned v c (e i k)).symm)
      (fun i k => (u.aligned v c (e' i k)).symm)⟩


end Critical

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.Route.aligned
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.Route.logic
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.Route.rows
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.logic
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.rows
