import LogicUnity.CrossRepo.JointPinsCardinalViewRows

/-!
# Membership tests recognize the closed rank family

For a strong map, having one of the finite table patterns at
every critical level already suffices. A test of the singleton
of an input upgrades agreement of low memberships to literal
agreement whenever the tested output is itself low.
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

theorem single_low (v : IsSuccPrelimit d.val) (w : objMem x (V d)) :
    ∃ y, objMem y (V d) ∧ Two y x x := by
  have t : ({x.val,x.val} : ZFSet).rank < d.val := by
    rw [rank_pair,max_self]
    exact v.succ_lt (rank_lt.mp w)
  exact ⟨⟨_,mem_vonNeumann.mpr (t.trans d.prop)⟩,rank_lt.mpr t,rfl⟩

theorem low_mem (m : Strong F) (t : objMem x y) : objMem (F x) (F y) :=
  (m.form (Form.member (0 : Fin 2) 1) ![x,y]).mp t

theorem local_same (v : IsSuccPrelimit d.val) (m : Strong F) (p : Strong G)
    (e : Local d F G) (w : objMem x (V d)) (u : objMem (F x) (V d)) : F x = G x := by
  obtain ⟨y,t,k⟩ := single_low v w
  have b := low_mem m ((two_iff y x x).mp k x |>.mpr (.inl rfl))
  have l : Two (G y) (G x) (G x) := (p.form (Form.two (0 : Fin 2) 1 1) ![y,x]).mp k
  exact (((two_iff _ _ _).mp l _).mp ((e y (F x) t u).mp b)).elim id id

def LocalRows (F : Space o → Space o) :=
  ∀ n, ∃ t : LTerm, Local (γ n) F (W t).val

theorem rows_iff (m : Strong F) : Approximable z F ↔ LocalRows z F := by
  constructor
  · intro p n
    obtain ⟨t,b⟩ := p n
    exact ⟨t,fun x _ w _ => by rw [b _ w]⟩
  intro p n
  obtain ⟨k,h⟩ := region z (F (V (γ n)))
  let j := max k n
  obtain ⟨t,b⟩ := p j
  refine ⟨t,fun x w => local_same (Strong.prelimit (a:=W (dyadic j)) (Strong.term z.prop _))
    m (Strong.term z.prop _) b
    (raise w ((RealizeAbstractTables.strict B z.val).monotone (le_max_right k n))) ?_⟩
  exact raise (rank_lt.mpr ((rank_lt_of_mem (low_mem m w)).trans (rank_lt.mp h)))
    ((RealizeAbstractTables.strict B z.val).monotone (le_max_left k n))

theorem recognize (L : Leveled) (m : Strong F) :
    LocalRows z F ↔ ∃ f, ∃ t : RealizeClosedShifts.Closed L f, extend z t = F :=
  (rows_iff z m).symm.trans (onto z L)

end Completion
end Rank

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.single_low
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.low_mem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.local_same
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.rows_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Rank.Completion.recognize
