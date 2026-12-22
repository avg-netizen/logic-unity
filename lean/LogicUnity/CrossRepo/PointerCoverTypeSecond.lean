import LogicUnity.CrossRepo.PointerCoverTypePromotion

/-!
# The first section and an executable family of depth witnesses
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


def second : QiCode := step firstCode firstCode []

def fence : ℕ → QiCode
  | 0 => promote second
  | n+1 => promote (fence n)

noncomputable section

def cap (n : ℕ) := ceilingAt (stage E n)

theorem cap_high (n : ℕ) : coreBound < cap n := (ceiling_spec (support epsilon_jump n)).1.1

theorem cap_eps (n : ℕ) : Eps (cap n) := ceiling_eps (support epsilon_jump n)

theorem cap_fix (n : ℕ) : FixAll (cap n) E (cap n) := by
  have h : cap n ∈ Set.range (stage E (n+1)) := by
    rw [stage_succ]
    exact (ceiling_spec (support epsilon_jump n)).1.2
  exact stage_large_mem epsilon_jump (n₁ := 0) (Nat.succ_pos n) h

theorem cap_section (l : x < cap n) (r : y < cap n) (u : z < cap n) :
    sectionAfter E x y z < cap n :=
  ((sectionAfter_cmp_of_diag epsilon_jump.normal epsilon_jump.eps l
    ((cap_fix n).2 _ l)).2.2 r).1 u

theorem cap_promote : raw (promote A) < cap (n+1) ↔ raw A < cap n := by
  unfold cap
  rw [raw_promote,show stage E (n+1) = stage (largeOn E) n from Function.iterate_succ_apply _ _ _,
    Parse.first_bound epsilon_jump.large,← Parse.first_bound epsilon_jump]
  rfl

theorem cap_first (v : 0 < idx A) : cap 0 ≤ raw (promote A) :=
  (ceiling_spec epsilon_jump).2 ⟨promote_high v,
    (large_mem epsilon_jump.normal epsilon_jump.eps).mpr (promote_fixed v)⟩

theorem second_val : raw second = sectionAfter E coreBound coreBound 0 := by
  rw [second,step_val,raw_first];rfl

theorem second_low : raw second < cap 0 := by
  rw [second_val]
  exact cap_section (cap_high 0) (cap_high 0) (zero_lt_one.trans (cap_eps 0).high)

theorem second_le (v : 0 < idx A) : idx second ≤ idx A := by
  have t := idx_iff.mp (idx_first.trans_lt v)
  rw [raw_first,← desc_eq] at t
  rw [idx_le,← desc_eq A]
  have h := desc_print A
  generalize desc A = a at h t ⊢
  cases a with
  | seed => exact (lt_irrefl _ t).elim
  | move i a b s =>
    cases i with
    | zero =>
      rw [second_val]
      exact section_mono epsilon_jump.normal epsilon_jump.eps (a.val_ge_coreBound epsilon_jump)
        (b.val_ge_coreBound epsilon_jump) (b.val_pos epsilon_jump) zero_le
    | succ i =>
      obtain ⟨B,l,m⟩ := positive_source (u := .move (i+1) a b s) ⟨Nat.succ_pos i,h.2⟩ t
      exact second_low.le.trans ((cap_first l).trans_eq m)

theorem idx_second : idx second = 1 := by
  have l : 0 < idx second := idx_step_pos ..
  have w := Order.succ_le_iff.mpr l
  change (0:K) + 1 ≤ idx second at w
  rw [zero_add] at w
  obtain ⟨C,c⟩ := exists_at (w.trans_lt (idx_lt _))
  exact le_antisymm ((second_le (zero_lt_one.trans_eq c.symm)).trans_eq c) w

end

#print axioms cap_section
#print axioms cap_promote
#print axioms second_low
#print axioms second_le
#print axioms idx_second

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
