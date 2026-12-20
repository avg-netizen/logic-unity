import LogicUnity.CrossRepo.JointPinsCardinalPairPeriods
import Mathlib.Order.WellQuasiOrder

/-!
# Comparisons with a finite set of allowed insertions

To realize just the omissions up to n, only insertions among the
first n+1 positions are required. The suffix after those positions
will be held fixed while we compare the varying prefixes.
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

/-- Adjacent square inequalities below n. -/
def Decreasing (z : D.A) (n : ℕ) : Prop :=
  ∀ i < n, ∀ j, step z (i+1) j ≤ step z i j

def Weak (z : D.A) (x y : State X) : Prop := ¬ Less z y x

theorem Weak.refl : Weak z x x := refl_false _ _

theorem Weak.trans (h : Weak z x y) (g : Weak z y t) : Weak z x t :=
  fun l => (middle z t y x l).elim g h

theorem Weak.strict (h : Weak z x y) (g : Less z y t) : Less z x t :=
  (middle z y x t g).resolve_left h

theorem Weak.after (h : Weak z y t) (g : Less z x y) : Less z x t :=
  (middle z x t y g).resolve_right h

theorem add_left (a : X) (x y : State X) : Less z (add z x a) y ↔ Less z x y := by
  have e := left z (insert a ∅) x y
  rwa [insert_any,empty] at e

theorem last (f : ∀ x ∈ F, x < a) (g : ∀ y ∈ T, a < y) :
    pos (F ∪ T) a = F.card := by
  have p : (F ∪ T).filter (· < a) = F := by
    ext x
    rw [Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨h,l⟩
      exact h.resolve_right fun w => l.asymm (g _ w)
    exact fun h => ⟨.inl h,f _ h⟩
  exact congrArg Finset.card p

theorem replace (v : Decreasing z n) (h : F.card < n)
    (l : ∀ x ∈ F, x < a) (r : ∀ x ∈ T, b < x) (u : a ≤ b) (i : ℕ) :
    Weak z (insert a F ∪ T,i) (insert b F ∪ T,i) := by
  rcases u.eq_or_lt with e|e
  · rw [e]
    exact .refl
  have w : a ∉ F ∪ T := by
    intro j
    exact (Finset.mem_union.mp j).elim (fun k => lt_irrefl _ (l _ k))
      (fun k => e.asymm (r _ k))
  have m : b ∉ F ∪ T := by
    intro j
    exact (Finset.mem_union.mp j).elim (fun k => e.asymm (l _ k))
      (fun k => lt_irrefl _ (r _ k))
  have pa := last l (fun x t => e.trans (r x t))
  have pb := last (fun x t => (l x t).trans e) r
  rw [Finset.insert_union,Finset.insert_union,Weak,
    ←add_iff z b,←add_left (z:=z) a,fresh z (show a ∉ insert b (F ∪ T) by simp [e.ne,w]),
    fresh z (show b ∉ insert a (F ∪ T) by simp [e.ne',m]),
    pos_left e.le,pos_right w e,pa,pb,Finset.insert_comm,fiber]
  exact (v _ h i).not_gt

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Weak.trans
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.replace
