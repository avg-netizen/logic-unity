import LogicUnity.CrossRepo.PointerCoverTypeGain

/-!
# A moving section leaves each earlier section closed below its output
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

def Earlier (A B C D : QiCode) := idx A < idx C ∨ A = C ∧ idx B < idx D

theorem earlier_fixed (h : Earlier A B C D) (v : raw B < raw (step C D xs)) :
    sectionAfter E (raw A) (raw B) (raw (step C D xs)) = raw (step C D xs) := by
  have u := step_mem C D xs
  have q := epsilon_jump.normal
  have e := epsilon_jump.eps
  rcases h with l|⟨rfl,l⟩
  · have r := idx_iff.mp l
    have k := sec_fix (raw C) q (e.pos 0) (raw_pos D) u.2
    rw [sec_zero_coef] at k
    have t := sectionAfter_cmp_of_diag q e (r.trans u.1) (k.2 _ r)
      (b := raw B) (c := raw (step C D xs))
    exact (t.2.2 v).2.1 rfl
  exact sectionAfter_eq_self_of_sec_fix q e u.1
    (sec_fix _ q (e.pos 0) (idx_iff.mp l) u.2).1

theorem inside (h : Earlier A B C D) (v : idx B < idx (step C D xs))
    (w : weight ys < raw (step C D xs)) :
    idx (step A B ys) < idx (step C D xs) := by
  rw [idx_iff,step_val A B]
  exact ((section_normal epsilon_jump.normal epsilon_jump.eps _ _).strictMono w).trans_eq
    (earlier_fixed h (idx_iff.mp v))

theorem inside_one (h : Earlier A B C D) (v : idx B < idx (step C D xs))
    (w : idx H < idx (step C D xs)) :
    idx (step A B [H]) < idx (step C D xs) :=
  inside h v (by rw [weight_one];exact idx_iff.mp w)

theorem idx_step_pos (A B : QiCode) (xs : List QiCode) : 0 < idx (step A B xs) :=
  zero_le.trans_lt (idx_iff.mpr (step_mem A B xs).1)

theorem more (C : QiCode) : idx C < idx (step firstCode firstCode [C,C]) := by
  apply idx_iff.mpr
  exact lt_of_lt_of_le (by rw [weight_cons,weight_one];exact lt_add_of_pos_right _ (raw_pos C))
    (weight_le ..)

def Room (x : K) := ∀ C, idx C < x → idx (step firstCode firstCode [C,C]) < x

theorem Room.limit (l : Room x) (v : 0 < x) (u : x ≤ size) : Order.IsSuccLimit x := by
  rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
  refine ⟨v.ne',?_⟩
  intro y r
  obtain ⟨C,e⟩ := exists_at (r.trans_le u)
  exact (Order.succ_le_iff.mpr (e.symm.trans_lt (more C))).trans_lt (l C (e.trans_lt r))

theorem cut_limit (h : Earlier firstCode firstCode A B) (xs : List QiCode) :
    Order.IsSuccLimit (idx (step A B xs)) := by
  refine Room.limit ?_ (idx_step_pos ..) (idx_lt _).le
  intro C l
  apply inside h (by rw [idx_first];exact idx_step_pos ..)
  rw [weight_cons,weight_one]
  exact raw_add (idx_iff.mp l) (idx_iff.mp l)

theorem size_limit : Order.IsSuccLimit size :=
  Room.limit (fun _ _ => idx_lt _) (zero_le.trans_lt (idx_lt firstCode)) le_rfl

#print axioms earlier_fixed
#print axioms inside_one
#print axioms cut_limit
#print axioms size_limit

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
