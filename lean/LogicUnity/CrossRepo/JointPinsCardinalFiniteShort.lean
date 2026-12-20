import LogicUnity.CrossRepo.JointPinsCardinalFinitePeak

/-!
# No descent can keep returning to short prefixes
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace Segment

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full
open Full.Limit
universe w
variable {X : Type v} [LinearOrder X] {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
variable {F G T : Finset X} {a b : X} {x y t : State X} {i j n m k d : ℕ}

variable {p : WithTop X}

def Short (p : WithTop X) (n : ℕ) (T : Finset X) (x : State X) :=
  (small p x.1).card ≤ n ∧ large p x.1 = T

theorem descent {f : ℕ → State X} (l : ∀ i, Less z (f (i+1)) (f i))
    (q : i < j) : Less z (f j) (f i) := by
  induction j, q using Nat.le_induction with
  | base => exact l i
  | succ j _ ih => exact Full.Limit.trans z (l _) ih

theorem short_wf [WellFoundedLT X] (v : Decreasing z n) (p : WithTop X) (T : Finset X) :
    WellFounded (fun x y => Less z x y ∧ Short p n T x) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨f,d⟩
  have b (i) : large p (f (i+1)).1 = T := (d i).2.2
  have r (i) : small p (f (i+1)).1 ∪ T = (f (i+1)).1 := by rw [←b i,split]
  obtain ⟨i,j,l,t⟩ := bounded (T:=T) v (fun i => small p (f (i+1)).1) (fun i => (f (i+1)).2)
    (fun i => (d i).2.1) (fun i => by rw [←b i];exact precedes _ _)
  rw [r,r] at t
  exact t (descent (f:=f) (fun i => (d i).1) (Nat.succ_lt_succ l))

variable {f : ℕ → State X}

/-- The interval at index i consists of all states reachable below
the i-th term which are still reachable from some later term. -/
def Along (z : D.A) (n : ℕ) (f : ℕ → State X) (i : ℕ) (x : State X) :=
  Reach z n x (f i) ∧ ∃ j, Reach z n (f j) x

def Descending (z : D.A) (n : ℕ) (f : ℕ → State X) :=
  ∀ i, Drop z n (f (i+1)) (f i)

theorem Descending.below (h : Descending z n f) (l : i ≤ j) : Reach z n (f j) (f i) := by
  induction j, l using Nat.le_induction with
  | base => exact .refl
  | succ j _ ih => exact (h _).2.trans ih

theorem Along.earlier (a : Along z n f j x) (h : Descending z n f) (l : i ≤ j) :
    Along z n f i x := ⟨a.1.trans (h.below l),a.2⟩

theorem Along.base (z : D.A) (n : ℕ) (f : ℕ → State X) (i : ℕ) :
    Along z n f i (f i) := ⟨.refl,i,.refl⟩

theorem eventual [WellFoundedLT X] (v : Decreasing z n) (h : Descending z n f)
    (u : ∀ x, Along z n f i x → large p x.1 = T) :
    ∃ j, i ≤ j ∧ ∀ x, Along z n f j x → Thick p n x.1 := by
  let B := {x : State X | Along z n f i x ∧ Short p n T x}
  by_cases e : B.Nonempty
  · have q := short_wf v p T
    have m := q.min_mem B e
    obtain ⟨k,r⟩ := m.1.2
    refine ⟨max i (k+1),le_max_left _ _,fun x t => ?_⟩
    have s₀ := t.earlier h (le_max_left _ _)
    have s₁ := t.earlier h (le_max_right _ _)
    by_contra y
    have l : Short p n T x := ⟨not_lt.mp y,u x s₀⟩
    exact q.not_lt_min B (show x ∈ B from ⟨s₀,l⟩)
      ⟨r.weak.after (s₁.1.weak.strict (h k).1),l⟩
  exact ⟨i,le_rfl,fun x b => lt_of_not_ge fun l => e ⟨x,b,l,u x b⟩⟩

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.short_wf
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Descending.below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.eventual
