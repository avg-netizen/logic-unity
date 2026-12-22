import LogicUnity.CrossRepo.PointerCoverTypeLower

/-!
# A compact seed and the closure supplied by the quaternary section
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
open Script
variable {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}
variable {u v a b c e : Expr} {s t : Cnf} {f g : NONote}
open TransfiniteVeblenCodeSem (Diag FixAll sec_fix sec_zero_coef base_fix_of_sec)
open Alexander313.Carlson (coreBound)
variable {a' b' : Expr} {m : ℕ}
open TransfiniteVeblenCodeSem (Sec mem_range_sec)
variable {t' δ α β γ : K}
variable {A B C D H : QiCode}
variable {xs ys : List QiCode}
open TransfiniteVeblenCodeSem (sec_normal sec_pos diag_normal range_sec_base)
open TransfiniteVeblenCodeFinite (fin_sec_eq)
noncomputable section

def basePoint : K := Sec 0 root 1 0

def Eps (x : K) := (ω:K)^x = x

theorem basePoint_eps : Eps basePoint := by
  have h := (sec_fix 0 root_normal root_pos (zero_lt_one (α := K))
    (z := basePoint) ⟨0,rfl⟩).1
  rw [sec_zero_coef] at h
  exact h

theorem Eps.limit (v : Eps x) : Order.IsSuccLimit x := eps_limit v

theorem Eps.high (v : Eps x) : 1 < x := one_lt_omega0.trans_le (epsilon_ge v)

theorem Eps.add (v : Eps x) (a : α < x) (b : β < x) : α + β < x := by
  exact ((isPrincipal_add_omega0_opow x) (a.trans_eq v.symm) (b.trans_eq v.symm)).trans_eq v

theorem Eps.pow (v : Eps x) (a : α < x) : (ω:K)^α < x :=
  (root_normal.strictMono a).trans_eq v

theorem Eps.mul (v : Eps x) (a : α < x) (b : β < x) : α * β < x := by
  have y := isPrincipal_mul_omega0_opow_opow x
  unfold Eps at v
  rw [v,v] at y
  exact y a b

theorem Eps.small (v : Eps x) (f : NONote) : f.repr < x := by
  suffices t : ∀ o : ONote, o.repr < x from t f.val
  intro o
  induction o with
  | zero => exact zero_lt_one.trans v.high
  | oadd a k s p q =>
    exact v.add (v.mul (v.pow p) ((natCast_lt_omega0 k.val).trans_le (epsilon_ge v))) q

theorem gate_data (w : x ∈ Set.range gate) : FixAll 2 root x :=
  (first_mem root_normal root_pos).mp w

theorem gate_eps (w : x ∈ Set.range gate) : Eps x := (gate_data w).1

theorem gate_high (w : x ∈ Set.range gate) : basePoint < x := by
  have e := (gate_data w).2 0 (by norm_num)
  exact ((diag_normal 0 root_normal root_pos).strictMono (gate_eps w).high).trans_eq e

theorem tier_fixes (u : FixAll 1 (tier α) x) (v : β < x) : tri α β x = x := by
  have w : x ∈ Set.range (Sec 0 (tier α) x) := ⟨0,u.2 0 zero_lt_one⟩
  exact (sec_fix 0 (tier_normal α) (tier_pos α) v w).1

theorem gate_fixes (w : x ∈ Set.range gate) (a : α < x) (b : β < x) :
    tri α β x = x := by
  have t : x ∈ Set.range (Sec 1 root x) := ⟨0,(gate_data w).2 1 (by norm_num)⟩
  exact tier_fixes (sec_fix 1 root_normal root_pos a t) b

theorem target_mem : target ∈ Set.range gate := ⟨_,target_fixed⟩
theorem target_eps : Eps target := gate_eps target_mem

#print axioms basePoint_eps
#print axioms Eps.small
#print axioms gate_high
#print axioms gate_fixes
#print axioms target_eps

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
