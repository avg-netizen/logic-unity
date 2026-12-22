import LogicUnity.CrossRepo.RealizeCompletionPrice
import LogicUnity.CrossRepo.RealizeTapePointwiseSharp

/-!
# Forcing a lower bound on an existing chart entry by a Qi suffix

Append 2^k triples anchored at the first position and a final triple
anchored at the old last position.  Under the displayed cap any
zero-based chart has old last position at least tower k.  The cap
is attained starting at tower (k+1).
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open RealizeTapePointwise
open AppDyadicCritical (Leveled)

namespace Force

variable {P : Pat} {xs ys : List ℕ} {p x y k n : ℕ}

def suffix (P : Pat) (k : ℕ) :=
  attach (doubled P (2^k)) (P.length+1)

theorem fits (P : Pat) (k : ℕ) : P.length+1 ≤ (doubled P (2^k)).length := by
  rw [doubled_length]
  exact Nat.add_le_add_left (Nat.two_pow_pos _) _

theorem valid (v : Valid P) (k : ℕ) : Valid (suffix P k) :=
  attach_valid (doubled_valid v _) (fits P k)

theorem doubled_prefix (P : Pat) (n : ℕ) : P <+: doubled P n := by
  induction n with
  | zero => exact List.prefix_rfl
  | succ n ih => exact ih.trans (List.prefix_append ..)

theorem original (P : Pat) (k : ℕ) : P <+: suffix P k :=
  (doubled_prefix P _).trans (List.prefix_append ..)

theorem gain (v : Valid P) (n : ℕ) : Gain (doubled P n) (P.length+1) (2^n) := by
  induction n with
  | zero =>
    intro xs a
    rw [read_last (P:=P) a,pow_zero,one_mul]
  | succ n ih =>
    rw [pow_succ,Nat.mul_comm]
    exact (first_multiplier _).gain (doubled_valid v _) (Nat.zero_le _) ih
      (by rw [doubled_length];omega)

theorem budget (v : Valid P) (a : Admitted (suffix P k) ys)
    (z : read ys 0 = 0) (b : last ys ≤ tower (k+2)) :
    tower k ≤ read ys (P.length+1) := by
  obtain ⟨xs,y,rfl,g,t,h⟩ := attach_cases (doubled_valid v _) (fits P k) a
  have len := g.length
  have d := fits P k
  rw [last_attach] at b
  rw [read_attach (by omega : 0 < xs.length)] at z
  rw [read_attach (by omega : P.length+1 < xs.length)]
  have w := gain v (2^k) _ g
  rw [z,Nat.sub_zero,Nat.sub_zero] at w
  have i := read_lt g.sorted (show 1 < P.length+1 by have := v.base_len;omega)
    (by omega)
  have j := first_lt g
  exact lower h t (by omega) w b

theorem powers_prefix (xs : List ℕ) (p n : ℕ) : xs <+: powers xs p n := by
  induction n with
  | zero => exact List.prefix_rfl
  | succ n ih => exact ih.trans (List.prefix_append ..)

theorem admitted_powers (a : Admitted P xs) (z : read xs 0 = 0)
    (e : last xs = 2^p) (n : ℕ) : Admitted (doubled P n) (powers xs p n) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    apply (attach_iff ih.valid (Nat.zero_le _)).mpr
    have i := read_prefix (powers_prefix xs p n) (by rw [a.length];omega : 0 < xs.length)
    rw [←i,z,powers_last e n]
    exact ⟨ih,pow_lt (Nat.lt_succ_self _),jump_pow _⟩

theorem extend (a : Admitted P xs) (z : read xs 0 = 0) (e : last xs = tower (k+1)) :
    ∃ ys, Admitted (suffix P k) ys ∧ xs <+: ys ∧ last ys = tower (k+2) := by
  let u := powers xs (2^(k+1)) (2^k)
  have r : xs <+: u := powers_prefix .. 
  have i := (read_prefix r (by rw [a.length];omega : P.length+1 < xs.length)).symm
  have b : Admitted (doubled P (2^k)) u := admitted_powers a z e _
  have h : last u = 2^(2^(k+1)+2^k) := powers_last e _
  refine ⟨u ++ [tower (k+2)],(attach_iff b.valid (fits P k)).mpr ?_,
    r.trans (List.prefix_append ..),last_attach ..⟩
  rw [i,read_last a,e,h]
  exact ⟨b,pow_lt (by rw [pow_succ _ (k+1)];have := pow_lt (Nat.lt_succ_self k);omega),upper k⟩

end Force
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.valid
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.budget
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.extend
