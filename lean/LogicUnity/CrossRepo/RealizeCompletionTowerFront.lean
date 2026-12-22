import LogicUnity.CrossRepo.RealizeCompletionTowerChart
import LogicUnity.CrossRepo.RealizeTapePointwiseOrder

/-!
# The explicit tower chart is minimal

No minimization of the extended tape is needed. One triple test
determines the exact old value to use for every sufficiently high
stage, independently of all data of the old tape.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open RealizeTapePointwise
open AppDyadicCritical (Leveled)

namespace Force

variable {P : Pat} {xs ys : List ℕ} {p x y k n : ℕ}

open RoadmapFront (MinimalChart front exact_front)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

theorem exact_entry (a : Admitted (doubled P (2^k)) ys)
    (v : Valid P) (z : read ys 0 = 0)
    (d : read ys (P.length+1) ≤ start k)
    (t : last ys < y) (h : Triple (read ys (P.length+1)) (last ys) y)
    (b : y ≤ tower (k+2)) (l : 0 < k) :
    read ys (P.length+1) = start k ∧ y = tower (k+2) := by
  have w := gain v (2^k) _ a
  rw [z,Nat.sub_zero,Nat.sub_zero] at w
  have i := read_lt a.sorted (show 1 < P.length+1 by have := v.base_len;omega)
    (by rw [a.length,doubled_length];have := Nat.two_pow_pos k;omega)
  have j := first_lt a
  have u : 2 ≤ read ys (P.length+1) := by omega
  refine ⟨le_antisymm d (start_le h t u w b),?_⟩
  rcases two_starts h t u w b (d.trans (start_bounds k).2) with e|e
  · rw [e] at h w
    exact (large h t l w b).2
  exact e.2.2

theorem chart_minimal (a : Admitted P xs) (z : read xs 0 = 0)
    (e : last xs = start k) (u : Fixed P xs) (l : 0 < k) :
    MinimalChart (suffix P k) (chart xs k) := by
  refine ⟨chart_ok a z e,?_⟩
  intro ys b w
  obtain ⟨vs,y,rfl,g,t,h⟩ := attach_cases (doubled_valid a.valid _) (fits P k) b
  obtain ⟨r,d⟩ := snoc_down (xs:=powers xs (exponent k) (2^k)) w
  have le (i) (m : i ≤ P.length+1) : read vs i ≤ read xs i :=
    ((pointwise_iff r.length_eq).mp r i (by rw [g.length,doubled_length];have := Nat.two_pow_pos k;omega)).trans_eq
      (read_prefix (powers_prefix xs _ _) (by rw [a.length];omega)).symm
  have j := Nat.eq_zero_of_le_zero ((le 0 (Nat.zero_le _)).trans_eq z)
  obtain ⟨c,rfl⟩ := exact_entry g a.valid j
    ((le _ le_rfl).trans_eq ((read_last a).trans e)) t h d l
  rw [powers_eq a z (e.trans (start_eq k)) u g r (c.trans e.symm)]
  rfl

/-- The prefix in the forced minimal chart is literally the supplied
list with its last value replaced. -/
def input (xs : List ℕ) (k : ℕ) := xs.dropLast ++ [start k]

theorem prior (a : Admitted P xs) (k : ℕ) (i : ℕ) (l : i ≤ P.length) :
    read (input xs k) i = read xs i := Binary.read_prior a l _

theorem input_ok (a : Admitted P xs) (w : last xs ≤ start k) :
    Admitted P (input xs k) := Binary.raise_to a w

theorem explicit_front (H : Leveled) (a : Admitted P xs) (z : read xs 0 = 0)
    (u : Fixed P xs) (l : 0 < k) (w : last xs ≤ start k) :
    chart (input xs k) k ∈ front H (suffix P k) := by
  have j := prior a k
  exact (exact_front H).mpr (chart_minimal (input_ok a w)
    ((j _ (Nat.zero_le _)).trans z) (last_attach ..) (fixed_transfer u j) l)

end Force
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.exact_entry
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.chart_minimal
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.explicit_front
