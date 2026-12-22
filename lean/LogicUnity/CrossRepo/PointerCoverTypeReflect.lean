import LogicUnity.CrossRepo.PointerCoverTypePriority

/-!
# Compression preserves and reflects strict comparison on normal descriptions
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

theorem key_cases (l : Ready k (.move i a b s)) (r : Ready k (.move j a' b' t)) :
    Prior i a b j a' b' ∨ Prior j a' b' i a b ∨ i = j ∧ a = a' ∧ b = b' := by
  rcases lt_trichotomy i j with z|z|z
  · exact .inl (.inl z)
  · subst j
    rcases lt_trichotomy (a.val E) (a'.val E) with u|u|u
    · exact .inl (.inr ⟨rfl,.inl u⟩)
    · rcases lt_trichotomy (b.val E) (b'.val E) with v|v|v
      · exact .inl (.inr ⟨rfl,.inr ⟨u,v⟩⟩)
      · exact .inr (.inr ⟨rfl,
          unique epsilon_jump l.parts.2.1.2 r.parts.2.1.2 u,
          unique epsilon_jump l.parts.2.2.1.2 r.parts.2.2.1.2 v⟩)
      exact .inr (.inl (.inr ⟨rfl,.inr ⟨u.symm,v⟩⟩))
    exact .inr (.inl (.inr ⟨rfl,.inl u⟩))
  exact .inr (.inl (.inl z))

theorem forward (h : Preserves n) (l : Ready k u) (r : Ready k v)
    (w : u.wt + v.wt < n+1) (q : u.val E < v.val E) : small k u < small k v := by
  cases u <;> cases v
  · exact (lt_irrefl _ q).elim
  · exact small_seed_lt ..
  · exact (lt_asymm q (seed_lt epsilon_jump ..)).elim
  rename_i i a b s j a' b' t
  rcases key_cases l r with x|x|⟨rfl,rfl,rfl⟩
  · exact prior_forward h x l r w q
  · exact prior_backward h x r l (by omega) q
  have g := support epsilon_jump i
  have d : cnfVal E s < cnfVal E t :=
    (section_normal g.normal g.eps (a.val E) (b.val E)).strictMono.lt_iff_lt.mp q
  rw [Expr.wt,Expr.wt] at w
  have f := sum_lt h l.parts.2.2.2.1 r.parts.2.2.2.1 (by omega) d
  rw [small,small]
  exact lift_strict _ (node_last f)

theorem preserves (n : ℕ) : Preserves n := by
  induction n with
  | zero => exact fun _ _ _ w => (Nat.not_lt_zero _ w).elim
  | succ n ih =>
    intro i u v w l r
    refine ⟨forward ih l r w,fun q => ?_⟩
    rcases lt_trichotomy (u.val E) (v.val E) with y|y|y
    · exact y
    · have e := unique epsilon_jump l.2 r.2 y
      subst v
      exact (lt_irrefl _ q).elim
    exact (lt_asymm q (forward ih r l (by omega) y)).elim

theorem reflects (l : Ready i u) (r : Ready i v) :
    u.val E < v.val E ↔ small i u < small i v :=
  preserves (u.wt+v.wt+1) i u v (Nat.lt_succ_self _) l r

#print axioms key_cases
#print axioms forward
#print axioms reflects

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
