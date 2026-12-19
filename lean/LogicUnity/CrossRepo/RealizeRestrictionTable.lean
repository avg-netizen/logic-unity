import LogicUnity.CrossRepo.RealizeRestrictionTail

/-!
# One finite table certifies all exceptions for a compiler word

A certificate is one level n at which the critical orbit has not yet
reached the top at the specified endpoint. Validity and the calculations
on its lower part are unconditional finite computations.
-/

namespace LogicUnity.CrossRepo.RealizeRestriction

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    (C : ComposeLaws E) (j : E.A) {a b : Code} {i k n m p : ℕ}

local notation "κ" => kappa E j

open RealizeQiFactors (factors nest reassemble term_nest project)

def atOrbit (w : Code) (i : ℕ) := nest (factors w) (uL i)

variable {C} (L : Laver E C)

include L in
theorem apply_pure (w : Code) (t : LTerm) :
    E.app (eval C j w) (term E j t) = term E j (nest (factors w) t) := by
  have p : dot E (eval (composition E) (single E j) w) (single E (term E j t)) =
      single E (term E j (nest (factors w) t)) := by
    rw [reassemble,term_nest]
    rfl
  have e := congrArg (extend L (id : E.A → E.A) (fun _ _ => rfl)) p
  rw [extend_dot,project,extend_single,extend_single] at e
  exact e

include L in
theorem orbit_crit (w : Code) (i : ℕ) :
    E.crit (term E j (atOrbit w i)) = E.act (eval C j w) (κ i) := by
  rw [atOrbit,←apply_pure j L,E.crit_app,u_eval,crit_uWord]

def read (n : ℕ) (t : LTerm) := Nat.findGreatest (fun k => 2^k ∣ evalL n t) n

theorem top_read (t : LTerm) : evalL (read n t) t = 2^(read n t) := by
  apply (eval_dvd t (t:=read n t) (n:=n) (Nat.findGreatest_le _)).mp
  exact Nat.findGreatest_spec (P:=fun k => 2^k ∣ evalL n t) (Nat.zero_le n) (by simp)

theorem read_lt (t : LTerm) (u : evalL n t ≠ 2^n) : read n t < n := by
  have b : read n t ≤ n := Nat.findGreatest_le _
  exact b.lt_of_ne fun e => u (by simpa only [e] using top_read (n:=n) t)

theorem read_crit (t : LTerm) (z : E.crit (term E j t) < gamma E j n) :
    E.crit (term E j t) = gamma E j (read n t) := by
  have b := read_lt t (fun e => z.not_ge ((at_top E j n t).mp e))
  apply exact_at _ _ _ _ (top_read _)
  intro a
  exact Nat.findGreatest_is_greatest (P:=fun k => 2^k ∣ evalL n t)
    (Nat.lt_succ_self (read n t)) b ((eval_dvd t b).mpr a)

def bound (w : Code) := cutoff w + weight w

def accepts (n : ℕ) (w : Code) : Bool := evalL n (uL (bound w)) != 2^n

include E j in
theorem accepts_iff : accepts n a = true ↔ κ (bound a) < gamma E j n := by
  simp only [accepts,bne_iff_ne,ne_eq,at_top E j,u_eval,crit_uWord,not_le]

theorem read_old (c : accepts n a = true) (b : k < bound a) :
    κ k = gamma E j (read n (uL k)) := by
  have l := (kappa_strictMono E j b).trans ((accepts_iff j).mp c)
  rw [←crit_uWord,←u_eval] at l ⊢
  exact read_crit j _ l

include L in
theorem read_new (c : accepts n a = true) (b : i < cutoff a) :
    E.act (eval C j a) (κ i) = gamma E j (read n (atOrbit a i)) := by
  rw [←orbit_crit j L]
  apply read_crit
  rw [orbit_crit j L]
  exact (short C j a b).trans ((accepts_iff j).mp c)

include L in
theorem finite_orbit (c : accepts n a = true) (b : i < cutoff a) (d : k < bound a) :
    read n (atOrbit a i) = read n (uL k) ↔ E.act (eval C j a) (κ i) = κ k := by
  rw [read_new j L c b,read_old j c d,(strict E j).injective.eq_iff]

end LogicUnity.CrossRepo.RealizeRestriction

#print axioms LogicUnity.CrossRepo.RealizeRestriction.apply_pure
#print axioms LogicUnity.CrossRepo.RealizeRestriction.orbit_crit
#print axioms LogicUnity.CrossRepo.RealizeRestriction.top_read
#print axioms LogicUnity.CrossRepo.RealizeRestriction.read_crit
#print axioms LogicUnity.CrossRepo.RealizeRestriction.accepts_iff
#print axioms LogicUnity.CrossRepo.RealizeRestriction.read_old
#print axioms LogicUnity.CrossRepo.RealizeRestriction.read_new
#print axioms LogicUnity.CrossRepo.RealizeRestriction.finite_orbit
