import LogicUnity.CrossRepo.JointPinsFullLimitPad

/-!
Essential positions detected by two adjacent omissions

The diamond law alone gives the exact transport rule. No measure or
well-foundedness hypothesis on the comparison is used here.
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
variable {x y t : State X}


abbrev Care (n i : ℕ) := step z i n ≠ step z (i+1) n

theorem insensitive (n i : ℕ) : ¬Care z (step z i n) i :=
  fun h => h (diamond z le_rfl n).symm

theorem care_skip (n i j : ℕ) : Care z (step z i n) (skipAt i j) ↔ Care z n j := by
  unfold Care
  rcases lt_or_ge j i with h|h
  · rw [skipAt,if_pos h,←diamond z h.le,←diamond z (show j+1 ≤ i from h)]
    exact (increasing z (i+1)).injective.ne_iff
  rw [skipAt,if_neg h.not_gt,diamond z h,diamond z (Nat.le_succ_of_le h)]
  exact (increasing z i).injective.ne_iff

theorem care_above (l : n < ax i) : ¬Care z n i := by
  have r := l.trans (kappa_strictMono D z (Nat.lt_succ_self i))
  exact fun h => h ((fixed z l).trans (fixed z r).symm)

theorem care_last (l : ax i ≤ n) (r : n < ax (i+1)) : Care z n i := by
  have q := (increasing z i).monotone l
  rw [base,skipAt,if_neg (lt_irrefl _)] at q
  rw [Care,fixed z r]
  exact (r.trans_le q).ne'

def active (x : State X) := x.1.filter (fun a => Care z x.2 (pos x.1 a))

theorem mem_active : a ∈ active z x ↔ a ∈ x.1 ∧ Care z x.2 (pos x.1 a) :=
  Finset.mem_filter

theorem active_add (x : State X) (a : X) : active z (add z x a) = active z x := by
  rcases x with ⟨F,n⟩
  by_cases h : a ∈ F
  · rw [present z h]
  rw [fresh z h]
  ext b
  rw [mem_active,mem_active]
  change b ∈ insert a F ∧ Care z (step z (pos F a) n) (pos (insert a F) b) ↔ b ∈ F ∧ _
  by_cases m : b = a
  · subst b
    rw [pos_left le_rfl]
    simp only [h,insensitive,false_and,and_false]
  rw [Finset.mem_insert,or_iff_right m]
  exact and_congr_right fun l => by rw [new_pos h l,care_skip]

theorem active_grow (F : Finset X) (x : State X) : active z (grow z F x) = active z x := by
  induction F using Finset.induction_on with
  | empty => rw [empty]
  | insert a F _ ih => rw [insert_any,active_add,ih]

theorem active_map (e : X ↪o Y) (x : State X) :
    active z (map e x) = (active z x).map e.toEmbedding := by
  rw [active,active,map,Finset.filter_map]
  congr 2
  ext a
  change Care z x.2 (pos (x.1.map e.toEmbedding) (e a)) ↔ Care z x.2 (pos x.1 a)
  rw [pos_map]

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.insensitive
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.care_skip
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.care_above
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.care_last
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.active_add
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.active_grow
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.active_map
