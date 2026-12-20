import LogicUnity.CrossRepo.JointPinsFullCriterion

/-!
# Inserting a point at any position in a finite set

Positions are counted from the left. Each insertion acts on the
critical or table index by the corresponding orbit word. Inserting
two points commutes even when their order in the final set differs
from their insertion order.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type v} [LinearOrder X] {Y : Type*} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z


def step (i : ℕ) := D.act (uWord D z i)

theorem increasing (i : ℕ) : StrictMono (step z i) := D.act_strictMono _

theorem diamond (h : i ≤ j) (m : ℕ) :
    step z (j+1) (step z i m) = step z i (step z j m) := by
  rw [step,step,step,←Products.Abstract.jj z h,D.act_app]

theorem fixed (h : n < ax i) : step z i n = n :=
  D.crit_fix _ _ (by rw [crit_uWord];exact h)

theorem base (i n : ℕ) : step z i (ax n) = ax (skipAt i n) := orbit_shift z i n

def pos (F : Finset X) (a : X) := (F.filter (· < a)).card

theorem limit_pos (F : Finset X) (a : X) : pos F a ≤ F.card := Finset.card_filter_le _ _

theorem pos_mono (F : Finset X) (l : a ≤ b) : pos F a ≤ pos F b :=
  Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ h => lt_of_lt_of_le h l))

theorem pos_less (t : a ∈ F) (l : a < b) : pos F a < pos F b := by
  apply Finset.card_lt_card
  refine ⟨Finset.monotone_filter_right _ (fun _ _ h => h.trans l),fun c => ?_⟩
  exact lt_irrefl a (Finset.mem_filter.mp (c (Finset.mem_filter.mpr ⟨t,l⟩))).2

theorem pos_lt (t : a ∈ F) : pos F a < F.card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _,fun h =>
    lt_irrefl a (Finset.mem_filter.mp (h t)).2⟩

theorem pos_right (h : a ∉ F) (l : a < b) : pos (insert a F) b = pos F b + 1 := by
  unfold pos
  rw [Finset.filter_insert,if_pos l,Finset.card_insert_of_notMem
    (fun e => h (Finset.mem_filter.mp e).1)]

theorem pos_left (l : a ≤ b) : pos (insert b F) a = pos F a := by
  unfold pos
  rw [Finset.filter_insert,if_neg l.not_gt]

abbrev State (X : Type v) := Finset X × ℕ

def add (t : State X) (a : X) : State X :=
  if a ∈ t.1 then t else (insert a t.1,step z (pos t.1 a) t.2)

theorem present (h : a ∈ F) (n : ℕ) : add z (F,n) a = (F,n) := if_pos h

theorem fresh (h : a ∉ F) (n : ℕ) :
    add z (F,n) a = (insert a F,step z (pos F a) n) := if_neg h

theorem mem_add (t : State X) (a : X) : (add z t a).1 = insert a t.1 := by
  rw [add]
  split
  · exact (Finset.insert_eq_of_mem ‹_›).symm
  rfl

theorem commute_lt (l : a < b) (t : State X) :
    add z (add z t a) b = add z (add z t b) a := by
  rcases t with ⟨F,n⟩
  by_cases h : a ∈ F
  · rw [present z h]
    exact (if_pos (show a ∈ (add z (F,n) b).1 from by rw [mem_add];exact Finset.mem_insert_of_mem h)).symm
  by_cases k : b ∈ F
  · rw [present z k]
    exact if_pos (show b ∈ (add z (F,n) a).1 from by rw [mem_add];exact Finset.mem_insert_of_mem k)
  rw [fresh z h,fresh z k,fresh z (by simp [l.ne',k] : b ∉ insert a F),
    fresh z (by simp [l.ne,h] : a ∉ insert b F),pos_right h l,pos_left l.le,
    diamond z (pos_mono F l.le),Finset.insert_comm]

theorem commute (t : State X) (a b : X) :
    add z (add z t a) b = add z (add z t b) a := by
  rcases lt_trichotomy a b with l|rfl|l
  · exact commute_lt _ l _
  · rfl
  exact (commute_lt _ l _).symm

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.diamond
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.pos_right
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.commute
