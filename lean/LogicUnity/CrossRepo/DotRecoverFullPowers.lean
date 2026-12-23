import LogicUnity.CrossRepo.DotRecoverFullTransfer
import LogicUnity.CrossRepo.RoadRecoverPattern
import LogicUnity.CrossRepo.JointPinsRankLaws
import LogicUnity.CrossRepo.JointPinsRankCofinal
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace LogicUnity.CrossRepo.DotRecoverFullPowers
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RoadRecover
open DotRecoverFullGrid
universe u v

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

private theorem add_nat_below {a b : Ordinal.{u}} (B : IsSuccPrelimit b) (H : a<b) (n : ℕ) :
    a+n<b := by
  induction n with
  | zero => simpa using H
  | succ n ih =>
    rw [Nat.cast_succ,←add_assoc,←succ_eq_add_one]
    exact B.succ_lt ih

theorem next_prelimit (z : Self ho) : IsSuccPrelimit (criticalSeq z.val 1).val := by
  have H := Strong.prelimit (a:=Horizon.dot z.val z.val) (Strong.dot z.prop z.prop)
  rw [first_dot] at H
  exact H

def lowSeed (z : Self ho) (n : ℕ) : Set.Iio o :=
  ⟨n,(natCast_lt_omega0 n).trans (Strong.above_omega z.prop) |>.trans (firstMove z.val).prop⟩

noncomputable def highSeed (z : Self ho) (n : ℕ) : Set.Iio o :=
  ⟨(criticalSeq z.val 0).val+n,
    (add_nat_below (next_prelimit z) (show (criticalSeq z.val 0).val<(criticalSeq z.val 1).val
      from critical_strict z.val (by decide)) n).trans (criticalSeq z.val 1).prop⟩

theorem highSeed_upper (z : Self ho) (n : ℕ) :
    highSeed z n<criticalSeq z.val 1 :=
  add_nat_below (next_prelimit z) (critical_strict z.val (by decide)) n

/-- All actual movers have the abstract cofinal shift structure.
Infinite parallel seeds follow from the next critical ordinal being
a prelimit, rather than any assumed homogeneity of its gaps. -/
noncomputable def system (z : Self ho) : ShiftSystem (Set.Iio o) where
  f := Horizon.index z.val
  c := criticalSeq z.val
  mono := Horizon.index_strict z.val
  order := critical_strict z.val
  cofinal := Strong.cofinal z.prop
  next := fun n=>rfl
  fixed := fun x H=>earlier z.val H
  lo := OrderEmbedding.ofStrictMono (lowSeed z) (by intro n m H;change (n:Ordinal.{u}) < (m:Ordinal.{u});exact_mod_cast H)
  hi := OrderEmbedding.ofStrictMono (highSeed z) (by
    intro n m H
    change (criticalSeq z.val 0).val+n < (criticalSeq z.val 0).val+m
    exact (Ordinal.isNormal_add_right _).strictMono (by exact_mod_cast H))
  lo_bound := fun n=>natCast_lt_omega0 n |>.trans (Strong.above_omega z.prop)
  hi_lower := fun n=>by
    change (criticalSeq z.val 0).val≤(criticalSeq z.val 0).val+n
    exact le_self_add
  hi_upper := highSeed_upper z

theorem act_power (z : Self ho) (n : ℕ) (x : Set.Iio o) :
    (universeAlgebra ho).act (RealizeQiSource.eval (universeComp ho) z (power n)) x =
      (system z).f^[n+1] x := by
  induction n with
  | zero => simp [power,RealizeQiSource.eval,system,universeAlgebra]
  | succ n ih =>
    rw [power,RealizeQiSource.eval,(universeComp ho).act_comp,ih]
    change (system z).f ((system z).f^[n+1] x)=(system z).f^[n+1+1] x
    exact (Function.iterate_succ_apply' _ _ _).symm

/-- The entire signed finite age for all the generator's composition
powers is independent of the actual mover and even of the ambient
rank. W need not itself be finite. Every negative as well as positive
graph edge is transferred, together with the full order. -/
theorem power_observes_iff (z : Self ho) (z' : Self ho') {ι : Type} [Finite ι]
    {W : Set Code} (H : W⊆Set.range power) (P : Pattern ι) :
    Observes (universeComp ho) z W P ↔ Observes (universeComp ho') z' W P := by
  classical
  letI := Fintype.ofFinite ι
  constructor
  · rintro ⟨x,S⟩
    refine ⟨(system z).transfer (system z') x,?_,?_⟩
    · intro i j
      exact ((system z).transfer_order (system z') x i j).trans (S.1 i j)
    · intro w Hw i j
      obtain ⟨n,rfl⟩ := H Hw
      rw [act_power]
      exact ((system z).transfer_edge (system z') x i j (n+1)).trans
        (by simpa only [act_power] using S.2 (power n) Hw i j)
  · rintro ⟨x,S⟩
    refine ⟨(system z').transfer (system z) x,?_,?_⟩
    · intro i j
      exact ((system z').transfer_order (system z) x i j).trans (S.1 i j)
    · intro w Hw i j
      obtain ⟨n,rfl⟩ := H Hw
      rw [act_power]
      exact ((system z').transfer_edge (system z) x i j (n+1)).trans
        (by simpa only [act_power] using S.2 (power n) Hw i j)

#print axioms system
#print axioms act_power
#print axioms power_observes_iff
end LogicUnity.CrossRepo.DotRecoverFullPowers
