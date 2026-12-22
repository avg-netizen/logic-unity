import LogicUnity.CrossRepo.PointerCoverTypeFrame

/-!
# Sharp depth cuts in the actual standard-tape order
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
variable {X Y Z x' y' z z' : K}
variable {f' : NONote}
noncomputable section

def depthType (n : ℕ) : K := gate^[n+1] 0

theorem depth_zero : depthType 0 = gate 0 := rfl

theorem depth_succ (n : ℕ) : depthType (n+1) = gate (depthType n) :=
  Function.iterate_succ_apply' gate (n+1) 0

theorem depth_mem (n : ℕ) : depthType n ∈ Set.range gate := by
  cases n with
  | zero => exact ⟨0,rfl⟩
  | succ n => exact ⟨_,(depth_succ n).symm⟩

theorem depth_strict : StrictMono depthType := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero =>
    rw [depth_succ]
    exact gate_normal.strictMono (zero_lt_one.trans (gate_eps (depth_mem 0)).high)
  | succ n ih =>
    exact (depth_succ n).trans_lt ((gate_normal.strictMono ih).trans_eq
      (depth_succ (n+1)).symm)

theorem idx_fence (n : ℕ) : idx (fence n) = depthType n := by
  induction n with
  | zero =>
    rw [fence,depth_zero]
    exact promote_at (idx_second.trans (add_zero _).symm)
  | succ n ih =>
    rw [fence,depth_succ]
    exact promote_at (ih.trans (one_add_of_omega0_le (epsilon_ge (gate_eps (depth_mem n)))).symm)

theorem cap_cost (g : Jumps T F) (a : Code (T 5)) (n : ℕ) :
    value F a < ceilingAt (stage F n) ↔ (unpack a).depth ≤ n := by
  obtain ⟨l,_,e⟩ := unpack_data g a
  have t := canonical_depth l
  rw [e] at t
  rw [value,Parse.first_bound g,t]
  omega

theorem within_depth (g : Jumps T F) (a : Code (T 5)) (n : ℕ) :
    Parse.within (T 5) a.val n = true ↔ (unpack a).depth ≤ n := by
  obtain ⟨l,v,e⟩ := unpack_data g a
  rw [Parse.within_spec g]
  constructor
  · rintro ⟨q,t,u,b⟩
    have z := (cmp_eq_iff g _ _).mp (Parse.same_tape g g l t (v.trans u.symm))
    have h := (canonical_minimum g l z.le).depth
    rw [e] at h
    exact h.trans b.depth
  intro h
  have y := canonical_optimal (unpack a)
  rw [e] at y
  exact ⟨_,l,v,y.2 n h⟩

theorem idx_depth (A : QiCode) (n : ℕ) :
    idx A < depthType n ↔ (unpack A).depth ≤ n := by
  rw [← idx_fence,fence_cut]
  exact cap_cost epsilon_jump _ n

theorem fence_depth (n : ℕ) : (unpack (fence n)).depth = n+1 := by
  have t := idx_depth (fence n) n
  have u := idx_depth (fence n) (n+1)
  rw [idx_fence] at t u
  have m := u.mp (depth_strict (Nat.lt_succ_self _))
  have l := mt t.mpr (lt_irrefl _)
  omega

theorem fence_before (A : QiCode) (n : ℕ) :
    before A (fence n) ↔ Parse.within (epsStep 5) A.val n = true := by
  rw [← Ordinal.typein_lt_typein before,within_depth epsilon_jump]
  exact (show idx A < idx (fence n) ↔ _ by rw [idx_fence,idx_depth])

theorem depth_sup : (⨆ n, depthType n) = size := by
  apply le_antisymm (Ordinal.iSup_le (fun n => (idx_fence n).ge.trans (idx_lt _).le))
  apply le_of_forall_lt
  intro x h
  obtain ⟨A,rfl⟩ := exists_at h
  exact ((idx_depth A _).mpr le_rfl).trans_le (Ordinal.le_iSup _ _)

#print axioms depth_strict
#print axioms idx_fence
#print axioms within_depth
#print axioms idx_depth
#print axioms fence_depth
#print axioms fence_before
#print axioms depth_sup

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
