import LogicUnity.CrossRepo.RealizeCompletionTowers
import LogicUnity.CrossRepo.RealizeCompletionFrontForce

/-!
# An explicit chart for the suffix

The starting tower is determined by one triple test. The remaining
entries are ordinary doublings, followed by the fourth power of D.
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

def exponent (k : ℕ) := if short k then 2^k else 2^(k+1)

theorem start_eq (k : ℕ) : start k = 2^exponent k := by
  unfold start exponent
  split <;> rfl

def chart (xs : List ℕ) (k : ℕ) :=
  powers xs (exponent k) (2^k) ++ [tower (k+2)]

theorem ends (k : ℕ) :
    2^(exponent k+2^k) < tower (k+2) ∧
    Triple (start k) (2^(exponent k+2^k)) (tower (k+2)) := by
  unfold exponent
  split
  · rename_i h
    have e : 2^k+2^k = 2^(k+1) := (Nat.mul_two _).symm.trans (pow_succ _ _).symm
    rw [e,start,if_pos h]
    exact ⟨tower_lt _,h⟩
  · rename_i h
    rw [start,if_neg h]
    exact ⟨pow_lt (by rw [pow_succ _ (k+1)];have := pow_lt (Nat.lt_succ_self k);omega),
      upper k⟩

theorem chart_prefix (xs : List ℕ) (k : ℕ) : xs <+: chart xs k :=
  (powers_prefix xs _ _).trans (List.prefix_append ..)

theorem chart_ok (a : Admitted P xs) (z : read xs 0 = 0) (e : last xs = start k) :
    Admitted (suffix P k) (chart xs k) := by
  have h := e.trans (start_eq k)
  have r := powers_prefix xs (exponent k) (2^k)
  have i := (read_prefix r (by rw [a.length];omega : P.length+1 < xs.length)).symm
  have b := admitted_powers a z h (2^k)
  refine (attach_iff b.valid (fits P k)).mpr ⟨b,?_⟩
  rw [i,read_last a,e,powers_last h]
  exact ends k

theorem snoc_down {a b : ℕ} (d : ys ++ [b] ⊑ xs ++ [a]) : ys ⊑ xs ∧ b ≤ a := by
  have j := d.length_eq
  simp only [List.length_append,List.length_singleton,Nat.add_left_inj] at j
  have w := (pointwise_iff d.length_eq).mp d
  constructor
  · refine (pointwise_iff j).mpr fun i t => ?_
    have l := w i (by simp;omega)
    rwa [read_attach t,read_attach (t.trans_eq j)] at l
  have e := w ys.length (by simp)
  rw [read_end,j,read_end] at e
  exact e

theorem powers_eq (a : Admitted P xs) (z : read xs 0 = 0) (e : last xs = 2^p)
    (u : Fixed P xs) (b : Admitted (doubled P n) ys) (l : ys ⊑ powers xs p n)
    (g : read ys (P.length+1) = last xs) :
    ys = powers xs p n := by
  induction n generalizing ys with
  | zero =>
    change Admitted P ys at b
    change ys ⊑ xs at l
    change ys = xs
    have r := u ys b (fun i h => (pointwise_iff l.length_eq).mp l i (by rw [b.length];omega))
    apply List.ext_getElem l.length_eq
    intro i v w
    rw [←read_pos v,←read_pos w]
    rw [b.length] at v
    rcases (show i ≤ P.length+1 by omega).eq_or_lt with rfl|t
    · exact g.trans (read_last a).symm
    exact r _ (by omega)
  | succ n ih =>
    obtain ⟨zs,y,rfl,c,t,j⟩ := attach_cases (doubled_valid a.valid n) (Nat.zero_le _) b
    rw [powers] at l ⊢
    obtain ⟨d,v⟩ := snoc_down l
    rw [read_attach (by rw [c.length,doubled_length];omega : P.length+1 < zs.length)] at g
    obtain rfl := ih c d g
    have m := first_multiplier _ _ _ c t j
    have i := read_prefix (powers_prefix xs p n) (by rw [a.length];omega : 0 < xs.length)
    rw [←i,z,powers_last e,Nat.sub_zero,Nat.sub_zero,Nat.mul_comm,←pow_succ] at m
    rw [le_antisymm v m]

end Force
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.chart_ok
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.powers_eq
