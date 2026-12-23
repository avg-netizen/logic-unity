import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LogicUnity.CrossRepo.DotRecoverFullInterpolation
variable {n : ℕ}

def apart (a b : Fin n→ℚ) : Prop :=
  ∀ i j,i<j → max (a i) (b i)<min (a j) (b j)

def signs (a b c d : Fin n→ℚ) : Prop :=
  ∀ i,(a i<b i↔c i<d i) ∧ (b i<a i↔d i<c i)

def mix (a b : Fin n→ℚ) (s : ℚ) : Fin n→ℚ :=
  fun i=>(1-s)*a i+s*b i

theorem mix_zero (a b : Fin n→ℚ) : mix a b 0=a := by ext i; simp [mix]
theorem mix_one (a b : Fin n→ℚ) : mix a b 1=b := by ext i; simp [mix]

theorem mix_mono {a b : Fin n→ℚ} (A : StrictMono a) (B : StrictMono b)
    {s : ℚ} (L : 0≤s) (U : s≤1) : StrictMono (mix a b s) := by
  intro i j H
  have P := A H
  have Q := B H
  unfold mix
  have T : 0≤1-s := by linarith
  by_cases Z : s=0
  · subst s;simp [mix,P]
  · have U' : 0<s := lt_of_le_of_ne L (Ne.symm Z)
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left P.le T) (mul_lt_mul_of_pos_left Q U')

theorem gap_lower {a b : Fin n→ℚ} {s : ℚ} (L : 0≤s) (U : s≤1)
    (i j : Fin n) :
    min (a j-a i) (b j-b i)≤mix a b s j-mix a b s i := by
  have A := min_le_left (a j-a i) (b j-b i)
  have B := min_le_right (a j-a i) (b j-b i)
  have S : 0≤1-s := by linarith
  have H := add_le_add (mul_le_mul_of_nonneg_left A S) (mul_le_mul_of_nonneg_left B L)
  unfold mix
  nlinarith

theorem mix_sign (a b : Fin n→ℚ) {s t : ℚ} (H : s<t) :
    signs a b (mix a b s) (mix a b t) := by
  intro i
  have E : mix a b t i-mix a b s i=(t-s)*(b i-a i) := by unfold mix;ring
  have Pos : 0<t-s := by linarith
  constructor
  · constructor
    · intro L
      have T : 0<(t-s)*(b i-a i) := mul_pos Pos (by linarith)
      linarith
    · intro L
      have T : 0<(t-s)*(b i-a i) := by linarith
      exact sub_pos.mp ((mul_pos_iff_of_pos_left Pos).mp T)
  · constructor
    · intro L
      have T : (t-s)*(b i-a i)<0 := mul_neg_of_pos_of_neg Pos (by linarith)
      linarith
    · intro L
      have T : (t-s)*(b i-a i)<0 := by linarith
      by_contra! E
      exact T.not_ge (mul_nonneg Pos.le (sub_nonneg.mpr E))

theorem safe_step {a b : Fin n→ℚ} {s t : ℚ} (L : 0≤s) (U : s≤1)
    (H : s<t)
    (Bound : ∀ i j,i<j →
      (t-s)*|b i-a i|<min (a j-a i) (b j-b i) ∧
      (t-s)*|b j-a j|<min (a j-a i) (b j-b i))
    (A : StrictMono a) (B : StrictMono b) (Ut : t≤1) :
    apart (mix a b s) (mix a b t) := by
  intro i j J
  have E (k : Fin n) : mix a b t k-mix a b s k=(t-s)*(b k-a k) := by unfold mix;ring
  have G := gap_lower (a:=a) (b:=b) L U i j
  obtain ⟨Hi,Hj⟩ := Bound i j J
  have N : 0≤t-s := sub_nonneg.mpr H.le
  have I₁ := mul_le_mul_of_nonneg_left (le_abs_self (b i-a i)) N
  have J₁ := mul_le_mul_of_nonneg_left (neg_le_abs (b j-a j)) N
  apply max_lt
  · apply lt_min
    · exact mix_mono A B L U J
    · linarith [E j]
  · apply lt_min
    · linarith [E i]
    · exact mix_mono A B (L.trans H.le) Ut J

/-- Every pair of strictly increasing finite rational tuples can be
connected by a finite sign-preserving chain of separated comparisons.
Thus a comparison invariant on independent coordinate windows extends
to arbitrary interleaving tuples by transitivity. -/
theorem interpolation_chain {a b : Fin n→ℚ} (A : StrictMono a) (B : StrictMono b) :
    ∃ N : ℕ,0<N ∧ ∃ u : ℕ→Fin n→ℚ,u 0=a ∧ u N=b ∧
      ∀ k<N,apart (u k) (u (k+1)) ∧ signs a b (u k) (u (k+1)) := by
  classical
  have Bound (i j : Fin n) : ∃ N:ℕ,∀ m:ℕ,N≤m→i<j→
      |b i-a i|<(m:ℚ)*min (a j-a i) (b j-b i) ∧
      |b j-a j|<(m:ℚ)*min (a j-a i) (b j-b i) := by
    by_cases K : i<j
    · let d := min (a j-a i) (b j-b i)
      have D : 0<d := lt_min (sub_pos.mpr (A K)) (sub_pos.mpr (B K))
      obtain ⟨M,H⟩ := exists_nat_gt (max |b i-a i| |b j-a j| / d)
      refine ⟨M,fun m L _=>?_⟩
      have Q : max |b i-a i| |b j-a j| < (m:ℚ)*d :=
        (div_lt_iff₀ D).mp (H.trans_le (by exact_mod_cast L))
      exact ⟨(le_max_left ..).trans_lt Q,(le_max_right ..).trans_lt Q⟩
    · exact ⟨0,fun _ _ L=>(K L).elim⟩
  choose M HM using fun p : Fin n×Fin n=>Bound p.1 p.2
  let N := 1+Finset.univ.sup M
  have Npos : 0<N := by unfold N;omega
  have Pos : 0<(N:ℚ) := by exact_mod_cast Npos
  let u (k : ℕ) := mix a b ((k:ℚ)/N)
  refine ⟨N,Npos,u,by simp [u,mix_zero],by simp [u,Pos.ne',mix_one],?_⟩
  intro k K
  have L : 0≤(k:ℚ)/N := div_nonneg (by positivity) Pos.le
  have T : (k:ℚ)/N<((k+1:ℕ):ℚ)/N := (div_lt_div_iff_of_pos_right Pos).mpr (by exact_mod_cast Nat.lt_succ_self k)
  have U : ((k+1:ℕ):ℚ)/N≤1 := (div_le_iff₀ Pos).mpr (by simpa using (show ((k+1:ℕ):ℚ)≤(N:ℚ) by exact_mod_cast Nat.succ_le_of_lt K))
  refine ⟨safe_step L (T.le.trans U) T (fun i j J=>?_) A B U,mix_sign a b T⟩
  have Mle : M (i,j)≤N :=
    (Finset.le_sup (f:=M) (Finset.mem_univ (i,j))).trans (by unfold N;omega)
  have H := HM (i,j) N Mle J
  have D : ((k+1:ℕ):ℚ)/N-(k:ℚ)/N=1/N := by rw [Nat.cast_succ,add_div];ring
  rw [D]
  constructor
  · rw [one_div_mul_eq_div,(div_lt_iff₀ Pos)]
    simpa [mul_comm] using H.1
  · rw [one_div_mul_eq_div,(div_lt_iff₀ Pos)]
    simpa [mul_comm] using H.2

#print axioms gap_lower
#print axioms mix_sign
#print axioms interpolation_chain
end LogicUnity.CrossRepo.DotRecoverFullInterpolation
