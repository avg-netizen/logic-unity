import LogicUnity.CrossRepo.PointerCoverTypeCross

/-!
# Strict comparison of two sorted sums transfers to the compact values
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

namespace Score

variable {R : Score}

theorem sum_lt (h : R.preserves i n) (l : GoodSum i s) (r : GoodSum i t)
    (b : cnfWt s + cnfWt t < n) (e : cnfVal E s < cnfVal E t) :
    R.addUp s < R.addUp t := by
  induction s generalizing t with
  | nil =>
    rw [R.nil]
    cases t with
    | nil => exact (lt_irrefl _ e).elim
    | cons hd t =>
      obtain ⟨p,f⟩ := hd
      cases p
      · exact r.1.elim
      rw [R.cons]
      exact (opow_pos _ omega0_pos).trans_le le_self_add
  | cons hd s ih =>
    obtain ⟨p,f⟩ := hd
    cases p with
    | none => exact l.1.elim
    | some u =>
      cases t with
      | nil => exact (not_lt_of_ge zero_le e).elim
      | cons hd' t =>
        obtain ⟨q,g⟩ := hd'
        cases q with
        | none => exact r.1.elim
        | some v =>
          rw [cnfWt,cnfWt] at b
          rcases lt_trichotomy (optExp E (some u) f) (optExp E (some v) g) with m|m|m
          · have j := cnfVal_lt_opow_succ E (α := optExp E (some u) f) l.2.2 le_rfl
            have y : cnfVal E ((some u,f)::s) < (ω:K)^(v.val E + g.repr) :=
              j.trans_le (root_normal.monotone (Order.succ_le_iff.mpr m))
            have z := sum_power h l r.left (by rw [cnfWt];omega) y
            rw [R.cons v g t]
            exact z.trans_le le_self_add
          · obtain ⟨p,q⟩ := some_inj epsilon_jump m
            have d := unique epsilon_jump l.left.2 r.left.2 p
            subst v g
            rw [cnfVal,cnfVal,add_lt_add_iff_left] at e
            rw [R.cons,R.cons,add_lt_add_iff_left]
            exact ih l.right r.right (by omega) e
          exact (lt_asymm e (digit_lt r.2.2 m)).elim

end Score

theorem sum_lt (h : Preserves n) (l : GoodSum i s) (r : GoodSum i t)
    (b : cnfWt s + cnfWt t < n) (e : cnfVal E s < cnfVal E t) :
    total i s < total i t :=
  Score.sum_lt (scaleScore_ok h i) l r b e

theorem small_seed_lt (k i : ℕ) (a b : Expr) (s : Cnf) :
    basePoint < small k (.move i a b s) :=
  ((small_bounds i a).1.trans_lt (node_parts _ _ _).1).trans_le (lift_ge ..)

#print axioms sum_lt
#print axioms small_seed_lt

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
