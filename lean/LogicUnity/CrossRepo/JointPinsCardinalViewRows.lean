import LogicUnity.CrossRepo.JointPinsCardinalViewComposition

/-!
# Exact cut tests throughout the completion

Local membership on the entire level is completely determined
by one finite table entry. The represented order type of a
completed map occupies the corresponding reversed slot.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v w

namespace Ground
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy

namespace Rank
open ZFSet Ordinal Order Horizon
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "A" => universeAlgebra ho
local notation "B" => Horizon.algebra (horizon ho)
variable {a b l : (horizon ho).Arrow}
variable {i j k d : Set.Iio o} {x y c r : Space o}

namespace Completion
open RealizeDyadicSlots RealizeDyadicApplication Filter
variable (z : (universeAlgebra ho).A)
local notation "γ" => gamma B z.val
local notation "P" => position z.val z.prop
local notation "W" => applied z.val
variable {L : Leveled} {s t : LTerm} {p q n m : ℕ}
variable {e r' : ℕ → LTerm} {f g : ℕ → ℕ} {F G : Space o → Space o}

theorem near_test (t : RealizeClosedShifts.Closed L f)
    (u : RealizeClosedShifts.Closed L g) (n : ℕ) :
    Local (γ n) (extend z t) (extend z u) ↔ table f n = table g n := by
  obtain ⟨e,p,m⟩ := represents z t
  obtain ⟨r,q,k⟩ := represents z u
  obtain ⟨i,d,b⟩ := (((uniform_iff z L).mpr m n).and (p.table_eq n)).exists
  obtain ⟨j,l,h⟩ := (((uniform_iff z L).mpr k n).and (q.table_eq n)).exists
  rw [b,h,← near_iff (a:=z.val) z.prop]
  unfold Local
  exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun s =>
    by rw [d _ s,l _ s]

theorem represented_value (m : Same z n F G) :
    measureOf (γ n) F = measureOf (γ n) G := by
  have d : ReprSet (γ n) F = ReprSet (γ n) G := by
    ext i
    constructor
    · rintro ⟨x,y,t,u,p⟩
      exact ⟨x,y,t,u,by rw [←m x t,p]⟩
    rintro ⟨x,y,t,u,p⟩
    exact ⟨x,y,t,u,by rw [m x t,p]⟩
  exact congrArg (fun U : Set (Set.Iio o) => Ordinal.type (α:=U) (· < ·)) d

def slot (n : ℕ) (f : ℕ → ℕ) := start n + (2^n - table f n)

theorem read_score (t : RealizeClosedShifts.Closed L f) (n : ℕ) :
    measureOf (γ n) (extend z t) = before (P (slot n f)) := by
  obtain ⟨e,p,m⟩ := represents z t
  obtain ⟨i,d,b⟩ := (((uniform_iff z L).mpr m n).and (p.table_eq n)).exists
  have h : slot n f = mark n (e i) := by rw [slot,b]; rfl
  rw [represented_value z d,h,position_mark]
  exact read_address z.val z.prop n (e i)

end Completion
end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.near_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.represented_value
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.read_score
