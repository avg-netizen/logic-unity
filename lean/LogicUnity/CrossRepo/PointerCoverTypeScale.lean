import LogicUnity.CrossRepo.PointerCoverTypeNode

/-!
# An ordinal assignment below the first fixed point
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
noncomputable section

def upOne (x : K) := gate (x+1)
def liftBy (n : ℕ) (x : K) := upOne^[n] x

theorem up_strict : StrictMono upOne :=
  fun _ _ h => gate_normal.strictMono (Order.succ_lt_succ_iff.mpr h)

theorem lift_strict (n : ℕ) : StrictMono (liftBy n) := up_strict.iterate n

theorem lift_one (x : K) (n : ℕ) : liftBy (n+1) x = gate (liftBy n x + 1) :=
  Function.iterate_succ_apply' upOne n x

theorem lift_mem (l : 0 < n) (x : K) : liftBy n x ∈ Set.range gate := by
  cases n with
  | zero => contradiction
  | succ n => exact ⟨_,(lift_one x n).symm⟩

theorem lift_bound (l : x < target) (n : ℕ) : liftBy n x < target := by
  induction n with
  | zero => exact l
  | succ n ih =>
    rw [lift_one]
    exact (gate_normal.strictMono (target_eps.limit.add_one_lt ih)).trans_eq target_fixed

theorem lift_eps (l : Eps x) (n : ℕ) : Eps (liftBy n x) := by
  cases n with
  | zero => exact l
  | succ n => exact gate_eps (lift_mem (Nat.succ_pos _) _)

theorem lift_ge (n : ℕ) (x : K) : x ≤ liftBy n x := (lift_strict n).le_apply

mutual
  def small (i : ℕ) : Expr → K
    | .seed => basePoint
    | .move j a b s =>
      liftBy (j-i) (node (small j a) (small j b) (total j s))

  def total (i : ℕ) : Cnf → K
    | [] => 0
    | (none,f)::s => (ω:K)^f.repr + total i s
    | (some u,f)::s => (ω:K)^(small i u + f.repr) + total i s
end

theorem small_eps (i : ℕ) (u : Expr) : Eps (small i u) := by
  cases u with
  | seed => exact basePoint_eps
  | move => exact lift_eps (node_eps ..) _

theorem bounds (n : ℕ) :
    (∀ u : Expr, u.wt < n → ∀ i, basePoint ≤ small i u ∧ small i u < target) ∧
    (∀ s : Cnf, cnfWt s < n → ∀ i, total i s < target) := by
  induction n with
  | zero => exact ⟨fun _ l => (Nat.not_lt_zero _ l).elim,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    obtain ⟨p,q⟩ := ih
    constructor
    · intro u l i
      cases u with
      | seed => exact ⟨le_rfl,gate_high target_mem⟩
      | move j a b s =>
        rw [Expr.wt] at l
        obtain ⟨u,v⟩ := p a (by omega) j
        exact ⟨(u.trans (node_parts _ _ _).1.le).trans (lift_ge ..),
          lift_bound (node_gate target_mem v (p b (by omega) j).2 (q s (by omega) j)) _⟩
    intro s l i
    cases s with
    | nil => exact zero_lt_one.trans target_eps.high
    | cons hd s =>
      obtain ⟨z,f⟩ := hd
      cases z with
      | none =>
        rw [cnfWt] at l
        exact target_eps.add (target_eps.pow (target_eps.small f)) (q s (by omega) i)
      | some u =>
        rw [cnfWt] at l
        exact target_eps.add (target_eps.pow
          (target_eps.add (p u (by omega) i).2 (target_eps.small f))) (q s (by omega) i)

theorem small_bounds (i : ℕ) (u : Expr) : basePoint ≤ small i u ∧ small i u < target :=
  (bounds (u.wt+1)).1 _ (Nat.lt_succ_self _) i

#print axioms lift_bound
#print axioms small_eps
#print axioms small_bounds

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
