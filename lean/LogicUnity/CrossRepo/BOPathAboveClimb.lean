import LogicUnity.CrossRepo.BOPathAboveLift
import Mathlib.SetTheory.Ordinal.Veblen

/-!
# Each further pointer adds one exponent to the tower

The nth tape extends an actual block by n rows, with all its
children stable and free of deletions.
-/

namespace LogicUnity.CrossRepo.BOPath.Above
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


variable {A : family} {f : O → O} {c d : ℕ}

def climb (D : Pat) (c : ℕ) : ℕ → Pat
  | 0 => D
  | n+1 => climb (push D c) (point D) n

noncomputable def power (n : ℕ) : O := (fun x : O => ω^x)^[n+1] 0

theorem power_zero : power 0 = 1 := by simp [power]

theorem power_next (n : ℕ) : power (n+1) = ω ^ power n :=
  Function.iterate_succ_apply' _ _ _

theorem Scheme.climb_rank (t : Scheme c A f) (h : A D a) (n : ℕ) :
    Solid (climb D c n) (f (a * power n)) := by
  induction n generalizing c A f a D with
  | zero => rw [power_zero,mul_one]; exact t.rank h
  | succ n ih =>
    have r := ih (t.lift h) (t.begin h)
    simpa only [climb,power_next,one_mul] using r

theorem Solid.climb (h : Solid D a) (n : ℕ) :
    Solid (Above.climb D 3 n) (a * power n) :=
  basic.climb_rank h n

theorem climb_len (D : Pat) (c n : ℕ) : (climb D c n).length = D.length+n := by
  induction n generalizing D c with
  | zero => simp [climb]
  | succ n ih =>
    rw [climb,ih,push,List.length_append,List.length_singleton]
    omega

theorem climb_prefix (D : Pat) (c : ℕ) {m n : ℕ} (l : m ≤ n) :
    climb D c m <+: climb D c n := by
  induction n generalizing D c m with
  | zero => rw [Nat.eq_zero_of_le_zero l]
  | succ n ih =>
    cases m with
    | zero =>
      have u : D <+: push D c := List.prefix_append D _
      exact u.trans (ih (push D c) (point D) (Nat.zero_le n))
    | succ k => exact ih (push D c) (point D) (Nat.le_of_succ_le_succ l)

theorem power_lt (n : ℕ) : power n < ε₀ := iterate_omega0_opow_lt_epsilon_zero (n+1)

theorem sup_power : (⨆ n, power n) = (ε₀ : O) := by
  apply le_antisymm (Ordinal.iSup_le fun n => (power_lt n).le)
  by_contra! t
  obtain ⟨n,w⟩ := lt_epsilon_zero.mp t
  cases n with
  | zero => exact (not_lt_zero w).elim
  | succ n => exact w.not_ge (Ordinal.le_iSup power n)


end LogicUnity.CrossRepo.BOPath.Above

#print axioms LogicUnity.CrossRepo.BOPath.Above.Scheme.climb_rank
#print axioms LogicUnity.CrossRepo.BOPath.Above.Solid.climb
#print axioms LogicUnity.CrossRepo.BOPath.Above.climb_len
#print axioms LogicUnity.CrossRepo.BOPath.Above.climb_prefix
#print axioms LogicUnity.CrossRepo.BOPath.Above.power_lt
#print axioms LogicUnity.CrossRepo.BOPath.Above.sup_power
