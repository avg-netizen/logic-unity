import LogicUnity.CrossRepo.LineagesForks

/-!
# All signed positions through each finite-order fork
-/

namespace LogicUnity.CrossRepo.Lineages

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open RnSerialCalibration (rows_le rows_refl hardWall_zero)
open RnAnFamily (rows1_between)
open RnBeyondCore RnBeyondCoreOmegaPowOmega
open scoped Ordinal Classical

noncomputable section

variable {x y z u v w a b t d : Ord} {F G : Finset Ord} {g : Ord → Ord} {R : Rows}
open RnBeyondCoreOmegaPowOmegaSq
variable {n k : ℕ}

/-- Consecutive second-row targets at distance C apart carry their open intervals. -/
theorem fill_row {r : ℕ → Ord} (X : Pin d x) (P : ∀ y, y ≤ r 0 → Pin d y)
    (step : ∀ i < n, r (i+1) = r i + coreBound)
    (S : ∀ i < n, Band (r i)) (B : ∀ i ≤ n, r i ≤ d)
    (F : ∀ i < n, Q 2 x (r (i+1)))
    (N : ∀ i < n, ∀ z, r i < z → Q 2 x z → r (i+1) ≤ z) :
    ∀ y ≤ r n, Pin d y := by
  have E (m : ℕ) (l : m ≤ n) : ∀ y ≤ r m, Pin d y := by
    induction m with
    | zero => exact P
    | succ i ih =>
      have v := ih (Nat.le_of_succ_le l)
      have e : r i < r (i+1) := by
        rw [step i l]
        simpa using (add_lt_add_iff_left (r i)).mpr coreBound_pos
      intro y h
      rcases h.eq_or_lt with s|s
      · subst y
        exact X.next (v _ le_rfl) e (B _ l) (F _ l) (N _ l)
      rcases le_total y (r i) with u|u
      · exact v y u
      rw [step _ l] at s
      exact (v _ le_rfl).interval (S _ l) (by rw [← step _ l];exact B _ l) u s
  exact E n le_rfl

open private stage_all Stage.block_shift Stage.bound_targets from
  LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega
open private no_p3ChainFork_lt_mul_omega from
  LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmegaSq

theorem finite_limit (n : ℕ) (s : x < L (n+1)) (a : Far x) :
    ¬ P3ChainFork Q 0 (n+1) x := by
  rw [← T_mul_omega_eq_L_succ n] at s
  refine no_p3ChainFork_lt_mul_omega hQ (T_shiftWall hQ n) ?_ s (fun {_} => a _)
  intro u b f
  rintro ⟨_,_,_,_,t,M,F⟩
  exact Stage.bound_targets (stage_all hQ n) b (f (b.trans le_self_add)) t M (F 0).1
    (fun i => (F i).2.2)

def tooth (n i : ℕ) : Ord := L n + coreBound * (i:Ord)

theorem tooth_zero (n : ℕ) : tooth n 0 = L n := by simp [tooth]

theorem tooth_end (n : ℕ) : tooth n n = T n := (T_eq_L_add n).symm

theorem tooth_mono (n : ℕ) : StrictMono (tooth n) := by
  intro i j l
  exact (add_lt_add_iff_left _).mpr
    ((mul_lt_mul_iff_of_pos_left coreBound_pos).mpr (by exact_mod_cast l))

theorem tooth_hit (n : ℕ) (j : Fin n) : Q 2 (L n) (tooth n (j.val+1)) := by
  simpa [tooth,L,mul_add] using L_rowTwo_branch hQ n j

theorem finite_pin (n : ℕ) : Pin (T n) (L n) := by
  cases n with
  | zero => simpa [T_zero,L_zero] using pin_core
  | succ n =>
    have W : Walls (L (n+1)) := by
      rw [← T_mul_omega_eq_L_succ n]
      exact walls_mul (T_pos n) (T_shiftWall hQ n)
    have h (i : ℕ) (a : i ≤ n+1) : tooth (n+1) i ≤ T (n+1) :=
      ((tooth_mono _).monotone a).trans_eq (tooth_end _)
    have B := h 0 (Nat.zero_le _)
    rw [tooth_zero] at B
    refine pin_fork W B (fun _ v => L_rowOne_all hQ _ v) (fun _ l => finite_limit n l)
      Fin.elim0 Fin.elim0 (fun j : Fin (n+1) => tooth (n+1) (j.val+1))
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i j l => tooth_mono _ (Nat.succ_lt_succ l)) ?_
      (fun i => Fin.elim0 i) (fun j => h _ j.isLt)
    intro j
    exact ⟨(tooth_zero _).symm.trans_lt (tooth_mono _ (Nat.succ_pos _)),
      fun i => Fin.elim0 i,tooth_hit _ j⟩

theorem finite_filled (n : ℕ) : Filled (T n) := by
  induction n with
  | zero =>
    rw [T_zero]
    intro x l
    rcases l.eq_or_lt with rfl|r
    · exact pin_core
    obtain ⟨d,u,P⟩ := compact_pin r
    exact P.weaken u.le
  | succ n ih =>
    have H := ih.omega (T_pos n) (T_shiftWall hQ n)
    rw [T_mul_omega_eq_L_succ n] at H
    have U := finite_pin (n+1)
    have J : ∀ y ≤ tooth (n+1) 0, Pin (T (n+1)) y := by
      rw [tooth_zero]
      intro y s
      rcases s.eq_or_lt with rfl|r
      · exact U
      obtain ⟨d,l,D⟩ := H _ r
      exact D.weaken (l.le.trans U.le)
    unfold Filled
    nth_rw 1 [← tooth_end (n+1)]
    refine fill_row (n := n+1) U J ?_ ?_ ?_ (fun i l => tooth_hit _ ⟨i,l⟩) ?_
    · intro i _
      simp only [tooth,Nat.cast_succ,mul_add_one,add_assoc]
    · intro i l
      exact fun a b h => Stage.block_shift (stage_all hQ (n+1)) ⟨i,l⟩ a b h
    · exact fun i l => ((tooth_mono _).monotone l).trans_eq (tooth_end _)
    · intro i _ z l t
      have p : L (n+1) < z := ((tooth_zero _).symm.trans_le
        ((tooth_mono _).monotone (Nat.zero_le i))).trans_lt l
      obtain ⟨j,e⟩ := (L_rowTwo_targets_iff hQ (n+1) p).mp t
      have e' : z = tooth (n+1) (j.val+1) := by simpa [tooth,L,mul_add] using e
      exact ((tooth_mono _).monotone
        (Nat.succ_le_of_lt ((tooth_mono _).lt_iff_lt.mp (l.trans_eq e')))).trans_eq e'.symm

theorem finite_before : Before (coreBound * ω ^ ω) := by
  intro x l
  obtain ⟨n,s⟩ := exists_T_gt_of_lt_omega_pow_omega l
  exact ⟨_,T_lt_mul_omega_pow_omega n,finite_filled n _ s.le⟩

#print axioms finite_pin
#print axioms finite_filled
#print axioms finite_before

end
end LogicUnity.CrossRepo.Lineages
