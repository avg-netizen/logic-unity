import LogicUnity.CrossRepo.PointerCoverTypeSmall

/-!
# Replacing a moving section by a strict ternary term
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

/-- The successor offsets make every argument strictly smaller than the
new output. They are invisible at a larger section's limit points. -/
def node (x y z : K) := tri (x+1) (y+1) (z+1)

theorem tri_tier (x y z : K) : tri x y z ∈ Set.range (tier x) :=
  range_sec_base 0 (tier_normal x) (tier_pos x) (a := y) ⟨z,rfl⟩

theorem node_parts (x y z : K) :
    x < node x y z ∧ y < node x y z ∧ z < node x y z := by
  have m := tri_tier (x+1) (y+1) (z+1)
  constructor
  · obtain ⟨w,e⟩ := m
    exact (lt_add_one x).trans_le ((TransfiniteVeblenCodeSem.le_diag 1 root_normal root_pos _).trans
      (((tier_normal _).monotone zero_le).trans_eq e))
  exact ⟨(lt_add_one y).trans_le
    ((TransfiniteVeblenCodeSem.le_diag 0 (tier_normal _) (tier_pos _) _).trans
      ((tri_normal _ _).monotone zero_le)),(lt_add_one z).trans_le
      (tri_normal _ _).strictMono.le_apply⟩

theorem node_eps (x y z : K) : Eps (node x y z) := by
  have m := tri_tier (x+1) (y+1) (z+1)
  have t := (sec_fix 1 root_normal root_pos (zero_le.trans_lt (lt_add_one x)) m).1
  rw [sec_zero_coef] at t
  exact t

theorem node_below (v : Eps X) (f : tri (x+1) (y+1) X = X) (l : z < X) :
    node x y z < X :=
  ((tri_normal _ _).strictMono (v.limit.add_one_lt l)).trans_eq f

theorem node_gate (v : X ∈ Set.range gate) (r : x < X) (s : y < X) (l : z < X) :
    node x y z < X :=
  node_below (gate_eps v) (gate_fixes v ((gate_eps v).limit.add_one_lt r)
    ((gate_eps v).limit.add_one_lt s)) l

theorem node_axis (r : x < x') (s : y < node x' y' z') (l : z < node x' y' z') :
    node x y z < node x' y' z' := by
  have e := node_eps x' y' z'
  have k : x+1 < x'+1 := (Order.succ_lt_succ_iff.mpr r)
  have t := sec_fix 1 root_normal root_pos k (tri_tier (x'+1) (y'+1) (z'+1))
  exact node_below e (tier_fixes t (e.limit.add_one_lt s)) l

theorem node_coeff (s : y < y') (l : z < node x y' z') :
    node x y z < node x y' z' := by
  have e := node_eps x y' z'
  have k : y+1 < y'+1 := Order.succ_lt_succ_iff.mpr s
  have t := sec_fix 0 (tier_normal (x+1)) (tier_pos _) k (z := node x y' z') ⟨z'+1,rfl⟩
  exact node_below e t.1 l

theorem node_last (l : z < z') : node x y z < node x y z' :=
  (tri_normal _ _).strictMono (Order.succ_lt_succ_iff.mpr l)

#print axioms node_parts
#print axioms node_eps
#print axioms node_gate
#print axioms node_axis
#print axioms node_coeff
#print axioms node_last

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
