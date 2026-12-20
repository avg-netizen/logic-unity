import LogicUnity.CrossRepo.JointPinsWellorderConsequences

/-!
# Coding a complete slot in the depth at a higher cap

The code for a slot i starts at depth i+1. The allowed larger depths
are precisely those with the same residue modulo the slot's block
length. Left application preserves this condition. A witness can thus
be transported to a common support before comparing any two slots,
including slots in different blocks.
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


open AppMovingObserver Proofs.III25

def depthAt (m : ℕ) (t : LTerm) := 2^m - evalL m t

theorem depth_lt (m : ℕ) (t : LTerm) : depthAt m t < 2^m :=
  Nat.sub_lt (Nat.two_pow_pos _) (evalL_range _ _).1

theorem depth_mod {k m : ℕ} (h : k ≤ m) (t : LTerm) :
    depthAt m t % 2^k = depthAt k t := by
  obtain ⟨a,b⟩ := evalL_range m t
  obtain ⟨c,d⟩ := evalL_range k t
  have e := AppMovingLowKeyResidue.sub_mod_of_residue (pow_dvd_pow 2 h) dvd_rfl a b c d
    ((evalL_residue h t).trans (positiveResidue_identity c d).symm)
  change _ = depthAt k t % _ at e
  rwa [Nat.mod_eq_of_lt (depth_lt k t)] at e

def Packed (m i : ℕ) (t : LTerm) :=
  ∃ k < m, i = mark k t ∧ 2^k ≤ depthAt m t

theorem Packed.lt {m i : ℕ} {t : LTerm} (h : Packed m i t) : i < depthAt m t := by
  obtain ⟨k,b,e,u⟩ := h
  have p := depth_mod b.le t
  rw [Nat.mod_eq_sub_mod u] at p
  have d := (p.symm.trans_le (Nat.mod_le _ _))
  change depthAt k t ≤ _ at d
  rw [e]
  change (2^k-1)+depthAt k t < depthAt m t
  have := Nat.two_pow_pos k
  omega

theorem packed_exact {m i : ℕ} {t : LTerm} (h : depthAt m t = i+1) :
    Packed m i t := by
  let k := level i
  have l := (RealizeDyadicSlots.level_iff i k).mp rfl
  have a := depth_lt m t
  have p := Nat.two_pow_pos k
  unfold start at l
  rw [pow_succ] at l
  have u : 2^k ≤ depthAt m t := by omega
  have b : k < m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (u.trans_lt a)
  have e := depth_mod b.le t
  rw [Nat.mod_eq_sub_mod u,Nat.mod_eq_of_lt (show depthAt m t - 2^k < 2^k by omega)] at e
  refine ⟨k,b,?_,u⟩
  change i = (2^k-1)+depthAt k t
  omega

theorem packed_boundary {m k : ℕ} (h : k < m) (a t : LTerm)
    (u : 2^k ≤ depthAt m t) :
    2^(action L a k) ≤ depthAt (action L a m) (.dot a t) := by
  have g : evalL m t ≤ 2^m-2^k := by unfold depthAt at u;have := (evalL_range m t).2;omega
  have e : observer L a m (evalL m t) ≤ observer L a m (2^m-2^k) := by
    rcases g.lt_or_eq with l|l
    · exact (observer_increases L a m (evalL_range _ _).1 l (Nat.sub_le ..)).le
    exact (congrArg _ l).le
  rw [depthAt,observe_app,←canonical_binary_depth_transport L a h]
  exact Nat.sub_le_sub_left e _

theorem Packed.move {m i : ℕ} {t : LTerm} (h : Packed m i t) (a : LTerm) :
    Packed (action L a m) (RealizeDyadicSlots.move L a i) (.dot a t) := by
  obtain ⟨k,b,rfl,u⟩ := h
  exact ⟨_,action_mono L a b,move_mark L _ _ _,packed_boundary L b _ _ u⟩

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Packed.lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.packed_exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Packed.move
