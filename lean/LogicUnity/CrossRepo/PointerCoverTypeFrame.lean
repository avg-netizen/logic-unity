import LogicUnity.CrossRepo.PointerCoverTypeSecond

/-!
# Sufficiency of bounding the promoted heads below a raw cut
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

def Under (n : ℕ) (x : K) :=
  ∀ A, 0 < idx A → raw (promote A) < x → raw (promote A) < cap n

/-- If a value below the given cut could escape the depth barrier,
some nontrivial promoted value below the same cut would already escape. -/
theorem propagate (h : Under n x) (k : ℕ) :
    (∀ u : Expr, u.wt < k → Ready 0 u → u.val E < x → u.val E < cap n) ∧
    (∀ s : Cnf, cnfWt s < k → GoodSum 0 s → cnfVal E s < x → cnfVal E s < cap n) := by
  induction k with
  | zero => exact ⟨fun _ l => (Nat.not_lt_zero _ l).elim,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ k ih =>
    obtain ⟨p,q⟩ := ih
    constructor
    · intro u l w v
      cases u with
      | seed => exact cap_high n
      | move i a b s =>
        cases i with
        | zero =>
          rw [Expr.wt] at l
          obtain ⟨_,a',b',d,g⟩ := w.parts
          exact cap_section (p _ (by omega) a' ((head_data epsilon_jump 0 a b s).1.trans v))
            (p _ (by omega) b' (g.coeff.trans v)) (q _ (by omega) d (g.last.trans v))
        | succ j =>
          obtain ⟨A,r,y⟩ := positive_source (u := .move (j+1) a b s)
            ⟨Nat.succ_pos j,w.1.2⟩ (seed_lt epsilon_jump ..)
          exact y.symm.trans_lt (h A r (y.trans_lt v))
    intro s l w v
    cases s with
    | nil => exact zero_lt_one.trans (cap_eps n).high
    | cons hd s =>
      obtain ⟨z,f⟩ := hd
      cases z with
      | none => exact w.1.elim
      | some u =>
        rw [cnfWt] at l
        rw [cnfVal] at v ⊢
        have b : u.val E ≤ (ω:K)^(u.val E + f.repr) :=
          (val_eps u).symm.trans_le (root_normal.monotone le_self_add)
        exact ((val_eps u).cons (cap_eps n) _ _).mpr
          ⟨p _ (by omega) w.left ((b.trans le_self_add).trans_lt v),
            q _ (by omega) w.right (le_add_self.trans_lt v)⟩

theorem Under.limit (h : Under n x) (v : raw A < x) : raw A < cap n := by
  rw [← desc_eq] at v ⊢
  exact (propagate h _).1 _ (Nat.lt_succ_self _) ⟨desc_print _,desc_clean _⟩ v

theorem fence_high (n : ℕ) : cap n ≤ raw (fence n) := by
  induction n with
  | zero => exact cap_first (idx_step_pos ..)
  | succ n ih =>
    rw [fence]
    exact le_of_not_gt (fun v => ih.not_gt (cap_promote.mp v))

theorem Under.next (h : Under n (raw B)) : Under (n+1) (raw (promote B)) := by
  intro A _ l
  have u : raw A < raw B := idx_iff.mp (raise_order.mp l)
  exact (cap_promote (A := A) (n := n)).mpr (h.limit u)

theorem fence_below (n : ℕ) : Under n (raw (fence n)) := by
  induction n with
  | zero =>
    intro A h l
    rw [fence,raise_order] at l
    exact ((second_le h).not_gt l).elim
  | succ n ih =>
    rw [fence]
    exact Under.next ih

theorem fence_cut : idx A < idx (fence n) ↔ raw A < cap n :=
  idx_iff.trans ⟨(fence_below n).limit,fun l => l.trans_le (fence_high n)⟩

#print axioms propagate
#print axioms Under.limit
#print axioms fence_high
#print axioms fence_below
#print axioms fence_cut

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
