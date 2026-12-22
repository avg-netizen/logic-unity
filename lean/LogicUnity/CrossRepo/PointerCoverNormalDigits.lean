import LogicUnity.CrossRepo.PointerCoverNormalHead

/-!
# Uniqueness of the ordered sum and of its epsilon coefficients
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal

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
variable {z z' : Option Expr}

theorem note_inj (h : f.repr = g.repr) : f = g := le_antisymm h.le h.ge

theorem some_inj (h : Jumps T F)
    (l : optExp F (some a) f = optExp F (some b) g) :
    a.val F = b.val F ∧ f = g := by
  have ab := optExp_lt_iff_of_eps h a b f g
  have ba := optExp_lt_iff_of_eps h b a g f
  have w : a.val F = b.val F := le_antisymm
    (le_of_not_gt fun v => (ba.1 v).ne l.symm) (le_of_not_gt fun v => (ab.1 v).ne l)
  exact ⟨w,note_inj ((ab.2 w).2.mp l)⟩

theorem small_lt (h : Jumps T F) (f g : NONote) (a : Expr) :
    optExp F none f < optExp F (some a) g :=
  (nonote_repr_lt_coreBound f).trans_le ((a.val_ge_coreBound h).trans le_self_add)

theorem lower_digit (F : K → K) (z : Option Expr) (f : NONote) (s : Cnf) :
    (ω : K) ^ optExp F z f ≤ cnfVal F ((z,f)::s) := by
  rw [cnfVal_cons]
  exact le_self_add

theorem digit_lt (l : cnfSorted F ((z,f)::s)) (w : optExp F z f < optExp F z' g) :
    cnfVal F ((z,f)::s) < cnfVal F ((z',g)::t) := by
  have v : optExp F z f + 1 ≤ optExp F z' g := Order.succ_le_iff.mpr w
  exact (cnfVal_lt_opow_succ F (α := optExp F z f) l le_rfl).trans_le
    ((opow_le_opow_right omega0_pos v).trans (lower_digit F z' g t))

theorem digit_inj (l : cnfSorted F ((z,f)::s)) (r : cnfSorted F ((z',g)::t))
    (w : cnfVal F ((z,f)::s) = cnfVal F ((z',g)::t)) :
    optExp F z f = optExp F z' g ∧ cnfVal F s = cnfVal F t := by
  have eq := le_antisymm (le_of_not_gt fun x => (digit_lt r x).ne w.symm)
    (le_of_not_gt fun x => (digit_lt l x).ne w)
  rw [cnfVal_cons,cnfVal_cons,eq] at w
  exact ⟨eq,add_left_cancel w⟩

theorem nil_zero (w : cnfVal F s = 0) : s = [] := by
  cases s with
  | nil => rfl
  | cons hd t =>
    obtain ⟨z,f⟩ := hd
    exact ((cnfVal_pos_cons F z f t).ne w.symm).elim

theorem singleton (h : Jumps T F) (a : Expr) :
    cnfVal F [(some a,0)] = a.val F := by
  change (ω:K)^(a.val F + 0) + 0 = a.val F
  rw [add_zero,add_zero,a.val_eps h]

theorem singleton_only (h : Jumps T F) (l : cnfSorted F s) (r : a.WF F)
    (w : cnfVal F s = a.val F) : ∃ b, s = [(some b,0)] ∧ b.val F = a.val F := by
  cases s with
  | nil => exact ((a.val_pos h).ne w).elim
  | cons hd t =>
    obtain ⟨z,f⟩ := hd
    have m : cnfSorted F [(some a,0)] := ⟨⟨r,trivial⟩,trivial⟩
    obtain ⟨e,d⟩ := digit_inj l m (w.trans (singleton h a).symm)
    cases z with
    | none => exact ((small_lt h f 0 a).ne e).elim
    | some b =>
      obtain ⟨k,rfl⟩ := some_inj h e
      exact ⟨b,by rw [nil_zero d],k⟩

#print axioms some_inj
#print axioms digit_inj
#print axioms singleton_only

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
