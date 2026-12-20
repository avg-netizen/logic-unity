import LogicUnity.CrossRepo.JointPinsWellorderNumbers
import LogicUnity.CrossRepo.JointPinsFullLimitSlots

/-!
# The second critical band and its numerical addresses

These calculations do not assume a well-founded limit. A packed slot
receives a critical address. Ordinary insertions preserve that address
exactly. A fresh final insertion together with a product lowers it.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeDyadicSlots (level mark start mark_lt level_mark move_mark encode label)
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X]
variable {α : Type v} [LinearOrder α] [WellFoundedLT α]
variable {B : EmbeddingAlgebra.{v,w} α} {r : Finset X → B.A}
variable {F G : Finset X} {p q : State X} {a c : B.A} {b : α}
variable (L : Leveled)
local notation "zₛ" => (gen L)
local notation "Dₛ" => (system L)


local notation "D₀" => (initial L)
local notation "j₀" => (root L)
local notation "CP" => (Position (D:=D₀) j₀ X)
local notation "SP" => (Position (D:=Dₛ) zₛ X)
local notation "CPut" => (Diagram.put (levels (D:=D₀) j₀ X))
local notation "SPut" => (Diagram.put (levels (D:=Dₛ) zₛ X))
variable {i n : ℕ} {t : LTerm} {x : X}

section General
variable {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)

theorem axis_at (F : Finset X) (j : ℕ) :
    (levels z X).put F (kappa D z (F.card+j)) = (levels z X).put ∅ (kappa D z j) := by
  induction F using Finset.induction_on with
  | empty => rw [Finset.card_empty,Nat.zero_add]
  | insert a F h ih =>
    have e := jump_put (points z) h (kappa D z (F.card+j))
    change (levels z X).put _ (step z (pos F a) _) = _ at e
    rw [base,skipAt,if_neg ((limit_pos F a).trans (Nat.le_add_right _ j)).not_gt] at e
    rw [Finset.card_insert_of_notMem h,Nat.add_right_comm F.card 1 j]
    exact e.trans ih
end General

noncomputable def gate (X : Type) [LinearOrder X] (j : ℕ) :
    Position (D:=D₀) j₀ X := (levels (D:=D₀) j₀ X).put ∅ (sig L (uL j))

abbrev SecondBand (X : Type) [LinearOrder X] := Set.Ioo (gate L X 1) (gate L X 2)

noncomputable def roof (X : Type) [LinearOrder X] :
    Position (D:=Dₛ) zₛ X := (levels (D:=Dₛ) zₛ X).put ∅ (kappa Dₛ zₛ 0)

abbrev Interior (X : Type) [LinearOrder X] := Set.Iio (roof L X)

theorem gate_at (F : Finset X) (j : ℕ) :
    CPut F (sig L (uL (F.card+j))) = gate L X j := by
  rw [gate,←address_nat,←address_nat,axis_at]

theorem below_roof (F : Finset X) (i : ℕ) :
    SPut F i < roof L X ↔ i < start (sig L (uL F.card)) := by
  rw [roof,← axis_at (D:=Dₛ) zₛ F 0,(level_strict _ _).lt_iff_lt,
    Nat.add_zero,←dyadic_base,address_nat]

noncomputable def addressOf (F : Finset X) (t : LTerm) : CP :=
  CPut F (probeNumber L F.card t)

theorem address_below (F : Finset X) : addressOf L F .gen < gate L X 2 := by
  rw [addressOf,←gate_at L F 2]
  exact level_strict _ _ (probe_upper L _)

theorem address_above (h : 0 < depthAt (sig L (uL F.card)) t) :
    gate L X 1 < addressOf L F t := by
  rw [addressOf,←gate_at L F 1]
  exact level_strict _ _ (probe_lower L h)

theorem address_insert (h : x ∉ F) (t : LTerm) :
    addressOf L (insert x F) (.dot (uL (pos F x)) t) = addressOf L F t := by
  rw [addressOf,addressOf,Finset.card_insert_of_notMem h,
    ←probe_natural L (limit_pos F x),←read_critical]
  exact jump_put (points (D:=D₀) j₀) h _

theorem address_tick (w : ∀ a ∈ F, a < x) (l : 0 < depthAt (sig L (uL F.card)) t) :
    addressOf L (insert x F) (advance F.card t) < addressOf L F t := by
  rw [←address_insert L (max_fresh w) t,max_pos w,addressOf,addressOf,
    Finset.card_insert_of_notMem (max_fresh w),←probe_natural L le_rfl]
  exact level_strict _ _ (probe_advance L l)

def Displays (p : State X) (t : LTerm) :=
  Packed (sig L (uL p.1.card)) p.2 t

theorem Displays.add (h : Displays L p t) (x : X) :
    ∃ u, Displays L (Limit.add (D:=Dₛ) zₛ p x) u ∧
      addressOf L (Limit.add (D:=Dₛ) zₛ p x).1 u = addressOf L p.1 t := by
  rcases p with ⟨F,i⟩
  by_cases a : x ∈ F
  · rw [present _ a]
    exact ⟨_,h,rfl⟩
  rw [fresh _ a,read_slot]
  refine ⟨_,?_,address_insert L a t⟩
  have m := Packed.move L h (uL (pos F x))
  change Packed (action L _ (sig L (uL F.card))) _ _ at m
  rw [orbit_move L (limit_pos F x),← Finset.card_insert_of_notMem a] at m
  exact m

theorem Displays.grow (h : Displays L p t) (G : Finset X) :
    ∃ u, Displays L (Limit.grow (D:=Dₛ) zₛ G p) u ∧
      addressOf L (Limit.grow (D:=Dₛ) zₛ G p).1 u = addressOf L p.1 t := by
  induction G using Finset.induction_on with
  | empty =>
    rw [empty]
    exact ⟨_,h,rfl⟩
  | insert a G _ ih =>
    rw [insert_any]
    obtain ⟨u,e,v⟩ := ih
    obtain ⟨w,f,b⟩ := e.add L a
    exact ⟨w,f,b.trans v⟩

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.address_tick
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Displays.grow
