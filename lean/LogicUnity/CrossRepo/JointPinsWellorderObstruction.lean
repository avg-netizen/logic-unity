import LogicUnity.CrossRepo.JointPinsWellorderSign
import LogicUnity.CrossRepo.AppMovingJumpValuation

/-!
# The adjacent finite-table test fails exactly from iterate three

Under total F the first three iterates pass, then there is a
counterexample at every later iterate. A right product from a term
whose critical point lies strictly between the previous two orbit
points gives a strict increase in the proposed rank.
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


open AppMovingJumpValuation (sigAt_iff sigAt_u1 sigAt_u2 sigAt_u3)

theorem orbit_gap (i : ℕ) (h : 2 ≤ i) :
    sig L (uL i) + 1 < sig L (uL (i+1)) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [(sigAt_iff L _ _).mp sigAt_u2,(sigAt_iff L _ _).mp sigAt_u3]
    decide
  | succ n _ ih =>
    have inc := action_mono L .gen
    have a := inc (Nat.lt_succ_self (sig L (uL n)))
    have b := inc ih
    have s (j : ℕ) : sig L (uL (j+1)) = action L .gen (sig L (uL j)) := sig_app L _ _
    rw [s (n+1),s n]
    rw [s n] at b
    exact lt_of_le_of_lt (Nat.succ_le_of_lt a) b

theorem probe_exact (i : ℕ) : ProbeAt L i ↔ i ≤ 2 := by
  rcases i with _|i
  · have z := at_zero L
    rw [address_nat] at z
    exact ⟨fun _ => Nat.zero_le _,fun _ t l => (Nat.not_lt_zero _ (z ▸ l)).elim⟩
  rw [probe_at_iff L]
  by_cases b : 2 ≤ i
  · have q := orbit_gap L _ b
    omega
  interval_cases i
  · have z := at_zero L
    rw [address_nat] at z
    rw [(sigAt_iff L _ _).mp sigAt_u1,z]
    decide
  rw [(sigAt_iff L _ _).mp sigAt_u2,(sigAt_iff L _ _).mp sigAt_u1]
  decide

include L in
theorem finite_obstruction (i : ℕ) :
    (∀ n ≥ i, Adjacent n i) ↔ i ≤ 2 := (adjacent_iff L i).symm.trans (probe_exact L i)

include L in
theorem no_adjacent_tail : ¬ AdjacentTail := by
  rintro h
  obtain ⟨j,e⟩ := (tail_iff L).mpr h
  have z := (probe_exact L _).mp (e (j+3) (Nat.le_add_right _ _))
  omega

/-- The direction is strictly reversed on these inputs. -/
theorem strict_reversal (i : ℕ) (h : 2 ≤ i) :
    let t := dyadic (sig L (uL i)+1)
    sig L t < sig L (uL (i+1)) ∧
    probeNumber L (i+1) t < probeNumber L (i+1) (.dot t .gen) := by
  intro t
  have u : sig L t = sig L (uL i)+1 := sig_single L _
  have s := u.trans_lt (orbit_gap L i h)
  refine ⟨s,?_⟩
  let B := initial L
  let g := root L
  let J := uWord B g (i+1)
  let d := kappa B g i
  let x := term B g t
  have l : d < B.crit J := (kappa_lt_succ B g i).trans_eq (crit_uWord _ _ _).symm
  have e : B.act g d = B.crit J := (crit_uWord B g (i+1)).symm
  have p : B.crit x < B.crit J := by
    rw [identifies B g L,crit_uWord,address L,(strict _ _).lt_iff_lt]
    exact s
  have w : B.act x d < B.crit J := by
    rw [show d = gamma B g (sig L (uL i)) from address L _ _ _,acts B g L,
      action_fix L t (by omega),crit_uWord,address L,(strict _ _).lt_iff_lt]
    omega
  have m : B.crit J < probe B J x := by
    change B.crit J < B.act (B.app J x) (B.crit J)
    have r : B.crit (B.app J x) < B.crit J := by rw [B.crit_app,B.crit_fix _ _ p];exact p
    rw [show J = term B g (uL (i+1)) from (u_eval _ _ _).symm] at r ⊢
    exact RealizeAbstractTables.moves B g (.dot (uL (i+1)) t) (uL (i+1)) r.le
  have a := probe_up l e.ge w m
  change probe B (uWord B g _) (term B g t) <
    probe B (uWord B g _) (term B g (.dot t .gen)) at a
  rwa [probe_value L,probe_value L,(strict _ _).lt_iff_lt] at a

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.probe_exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.finite_obstruction
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.no_adjacent_tail
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.strict_reversal
