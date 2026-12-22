import LogicUnity.CrossRepo.RealizeCompletionForceLock

/-!
# A sufficient condition for failure of reverse projection

It is enough to find two strictly comparable inputs with the same
roof, where a reply on the larger input forces its entire earlier
prefix under joint comparison. The same suffix works for both.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open RealizeTapePointwise
open AppDyadicCritical (Leveled)
open RoadmapFront (MinimalChart front exact_front)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {xs ys zs us vs : List ℕ} {p k n : ℕ} {H : Leveled}

namespace Force

theorem append_below (d : xs ⊑ ys) (e : us ⊑ vs) : xs ++ us ⊑ ys ++ vs := by
  induction d with
  | nil => exact e
  | cons h _ ih => exact .cons h ih

theorem powers_mono (d : xs ⊑ ys) (p n : ℕ) : powers xs p n ⊑ powers ys p n := by
  induction n with
  | zero => exact d
  | succ n ih =>
    rw [powers,powers]
    exact append_below ih (reflexive _)

theorem chart_mono (d : xs ⊑ ys) (n : ℕ) : chart xs n ⊑ chart ys n :=
  append_below (powers_mono d (exponent n) (2^n)) (reflexive _)

theorem chart_ne (d : xs ⊑ ys) (u : xs ≠ ys) (n : ℕ) : chart xs n ≠ chart ys n := by
  intro w
  apply u
  apply ext_read d.length_eq
  intro i l
  rw [read_prefix (chart_prefix _ n) l,read_prefix (chart_prefix _ n) (l.trans_eq d.length_eq),w]

end Force

variable {s : Step P k}

theorem Step.Locks.counterexample (d : s.Locks H xs us)
    (a : Admitted P xs) (z : read xs 0 = 0) (e : last xs = Force.start n) (l : 0 < n)
    (b : Admitted P ys) (m : ys ⊑ xs) (u : ys ≠ xs) (v : last ys = last xs) :
    Seen H (Force.suffix P n) k (Force.chart xs n) ∧
    Force.chart xs n ∉ front H (Force.suffix P n) ∧ ¬Descends H (Force.suffix P n) k := by
  have t := d.seen a z e l
  have y : read ys 0 = 0 := Nat.eq_zero_of_le_zero (((pointwise_iff m.length_eq).mp m 0
    (by rw [b.length];omega)).trans_eq z)
  have h : Force.chart xs n ∉ front H (Force.suffix P n) :=
    fun g => Force.chart_ne m u n (((exact_front H).mp g).2 _
      (Force.chart_ok b y (v.trans e)) (Force.chart_mono m n))
  refine ⟨t,h,?_⟩
  obtain ⟨zs,f,q⟩ := t
  intro r
  exact h (q ▸ r _ f)

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.Locks.counterexample
