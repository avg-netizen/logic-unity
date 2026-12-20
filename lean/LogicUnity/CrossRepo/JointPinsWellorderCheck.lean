import LogicUnity.CrossRepo.JointPinsWellorderProbe

/-!
# A first-order Laver-table criterion for lifting critical well-foundedness

In A_(n+1), let y be the i-th self-iterate of 1, and H(x) = (y ⋆ x) ⋆ y.
For adjacent x,x+1 within a block of length lowbit(y), require
H(x) = top whenever H(x+1) is divisible by half the table size.
This finite-table condition is sufficient for lifting the critical
order to the full table order over any X. Its validity is open here.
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


open Proofs.III25

def column (N y x : ℕ) : ℕ := Proofs.III25.value N (Proofs.III25.value N y x) y

/-- For fixed n,i all remaining quantifiers are bounded. -/
def Adjacent (n i : ℕ) :=
  let N := 2^(n+1)
  let y := evalL (n+1) (uL i)
  ∀ x, 0 < x → x < N → ∀ q ≤ n, 2^q ∣ y → ¬ 2^q ∣ x →
    2^n ∣ column N y (x+1) → column N y x = N

theorem column_dvd (n i : ℕ) (t : LTerm) {q : ℕ} (b : q ≤ n) :
    2^q ∣ column (2^n) (evalL n (uL i)) (evalL n t) ↔ q ≤ probeNumber L i t := by
  change 2^q ∣ evalL n (.dot (.dot (uL i) t) (uL i)) ↔ _
  rw [eval_dvd _ b,sig_zero L,sig_app L]
  rfl

theorem next_dvd (n i : ℕ) (t : LTerm) (l : evalL n t < 2^n) {q : ℕ} (b : q ≤ n) :
    2^q ∣ column (2^n) (evalL n (uL i)) (evalL n t + 1) ↔
      q ≤ probeNumber L i (.dot t .gen) := by
  have e : evalL n (.dot t .gen) = evalL n t + 1 :=
    (value_source _).first (evalL_range n t).1 l
  rw [←e,column_dvd L _ _ _ b]

theorem adjacent_iff (i : ℕ) :
    ProbeAt L i ↔ ∀ n ≥ i, Adjacent n i := by
  constructor
  · intro h n _ x p d q b r u f
    let t := shiftWord (x-1)
    have e : evalL (n+1) t = x := by
      rw [show t = shiftWord (x-1) from rfl,shiftWord_eval,Nat.sub_add_cancel p]
      exact positiveResidue_identity p d.le
    have c : sig L t < sig L (uL i) := by
      rw [←e,eval_dvd _ (b.trans (Nat.le_succ _)),sig_zero L] at u
      rw [eval_dvd _ (b.trans (Nat.le_succ _)),sig_zero L] at r
      exact (not_le.mp u).trans_le r
    rw [←e] at f ⊢
    have j := (next_dvd L _ _ _ (e.trans_lt d) (Nat.le_succ n)).mp f
    have a := (column_dvd L (n+1) i t (le_refl _)).mpr (j.trans_lt (h t c))
    exact le_antisymm (evalL_range _ (.dot (.dot (uL i) t) (uL i))).2
      (Nat.le_of_dvd (evalL_range (n+1) (.dot (.dot (uL i) t) (uL i))).1 a)
  intro h t b
  let n := probeNumber L i t
  have c : sig L (uL i) ≤ n := (action_mono L (.dot (uL i) t)).le_apply
  have z : i ≤ n := by
    rw [←address_nat L] at c
    exact (kappa_strictMono (initial L) (root L)).le_apply.trans c
  have d : evalL (n+1) t < 2^(n+1) :=
    lt_of_le_of_ne (evalL_range _ _).2 (mt (sig_zero L _ _).mp
      ((b.trans_le c).trans (Nat.lt_succ_self _)).not_ge)
  by_contra! j
  have k := h n z _ (evalL_range _ t).1 d _ c
    ((eval_dvd _ (c.trans (Nat.le_succ _))).mpr ((sig_zero L _ _).mpr le_rfl))
    (mt (fun r => (sig_zero L t _).mp ((eval_dvd _ (c.trans (Nat.le_succ _))).mp r)) b.not_ge)
    ((next_dvd L _ i t d (Nat.le_succ n)).mpr j)
  exact (Nat.not_succ_le_self n) ((column_dvd L _ i t (le_refl (n+1))).mp (dvd_of_eq k.symm))

def AdjacentTail := ∃ j, ∀ n, ∀ i ≥ j, i ≤ n → Adjacent n i

theorem tail_iff : ProbeTail L ↔ AdjacentTail := by
  constructor
  · rintro ⟨j,e⟩
    exact ⟨j,fun n i d f => (adjacent_iff L i).mp (e i d) n f⟩
  rintro ⟨j,e⟩
  exact ⟨j,fun i d => (adjacent_iff L i).mpr fun n f => e n i d f⟩

theorem critical_lift (h : AdjacentTail) (X : Type) [LinearOrder X] :
    WellFounded (Less (X:=X) (D:=initial L) (root L)) →
      WellFounded (Less (X:=X) (D:=Dₛ) zₛ) :=
  probe_lift L ((tail_iff L).mpr h) X

theorem critical_iff_tables (h : AdjacentTail) : Critical ↔ Tables := by
  refine ⟨fun c => ?_,lower⟩
  obtain ⟨L,u⟩ := c
  exact ⟨L,fun X _ _ _ => critical_lift L h X (u X)⟩

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.adjacent_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.tail_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.critical_lift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.critical_iff_tables
