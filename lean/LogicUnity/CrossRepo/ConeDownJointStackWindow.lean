import LogicUnity.CrossRepo.ConeDownJointStack

/-!
# Reserving one ordinal interval for each lower collapse

Every principal term with subscript below N has value below Ω_N. Give a
collapse of subscript j the argument Ω_N·(N−1−j) + x. Higher subscripts
then occupy earlier intervals even for unrelated inner terms. Simultaneous
membership in the remaining hulls proves the required strict inequalities.
-/

namespace LogicUnity.CrossRepo.ConeDownJointStack
open Ordinal
open O6Gain2 (E ep plus pow big)
open ConeBuchholzNCardinal
open ConeDownUniformLower (mem_fsN_exists psiN_mono)
open scoped Ordinal Cardinal
private abbrev O := Ordinal.{0}
variable {N i j k : ℕ} {a b u v x y : O}

noncomputable def block (N k : ℕ) (x : O) := baseN N * ((N-1-k : ℕ) : O) + x
noncomputable def lower (N k : ℕ) (x : O) := nestN N k (block N k x)

theorem bound (hk : k < N) (x : O) :
    baseN k < lower N k x ∧ lower N k x < baseN (k+1) ∧ E (lower N k x) :=
  nestN_bounds hk _

theorem separate (e : i < j) (hj : j < N) (x y : O) : lower N i x < lower N j y :=
  ((bound (e.trans hj) x).2.1.trans_le (baseN_mono e)).trans (bound hj y).1

theorem early (e : k < j) (hj : j < N) (l : x < baseN N) (y : O) :
    block N j x < block N k y := by
  have d : ((N-1-j+1 : ℕ) : O) ≤ ((N-1-k : ℕ) : O) := by exact_mod_cast (by omega : N-1-j+1 ≤ N-1-k)
  have u := mul_le_mul_right d (baseN N)
  rw [Nat.cast_succ,mul_add_one] at u
  exact ((add_lt_add_iff_left _).mpr l).trans_le (u.trans le_self_add)

def Visible (N k : ℕ) (v x : O) : Prop :=
  ∀ m, k ≤ m → m < N → GenHull [baseN N] (fsN N m) (nestN N m (block N k v)) x

theorem Visible.old (hk : k < N) (h : x < lower N k v) : Visible N k v x := by
  intro m km hm
  apply GenHull.old
  rcases km.eq_or_lt with rfl|km
  · exact h
  exact ((h.trans (bound hk _).2.1).trans_le (baseN_mono km)).trans (nestN_bounds hm _).1

theorem Visible.zero (hk : k < N) (v : O) : Visible N k v 0 :=
  .old hk (ep (bound hk v).2.2)

theorem Visible.add (p : Visible N k v x) (q : Visible N k v y) : Visible N k v (x+y) :=
  fun m l h => .add (p m l h) (q m l h)

theorem Visible.block_mem (p : Visible N k v x) (j : ℕ) : Visible N k v (block N j x) :=
  fun m l h => .add (genHull_natMul_baseN (ep (nestN_bounds h _).2.2) _) (p m l h)

theorem Visible.strict (p : Visible N k v x) (e : x < v) : lower N k x < lower N k v :=
  nestN_lt_of_hull ((add_lt_add_iff_left _).mpr e) (p.block_mem k)

theorem Visible.higher (p : Visible N k v x)
    (e : k < j) (hj : j < N) (l : x < baseN N) : Visible N k v (lower N j x) := by
  have f := p.block_mem j
  intro m km hm
  rcases lt_trichotomy j m with g|rfl|g
  · exact .old (((bound hj x).2.1.trans_le (baseN_mono g)).trans (nestN_bounds hm _).1)
  · exact .old (nestN_lt_of_hull (early e hj l v) (fun r u => f r (km.trans u)))
  · exact genHull_nestN (f m km hm) j g

theorem top_eq (h : 0 < N) :
    lower N 0 (baseN N) = nestN N 0 (baseN N * (N : O)) := by
  have d : ((N-1-0 : ℕ) : O) + 1 = (N : O) := by
    rw [← Nat.cast_succ]
    exact congrArg _ (by omega : (N-1-0 : ℕ)+1 = N)
  rw [lower,block,← mul_add_one,d]

theorem bound_cap (N m : ℕ) : baseN N * (m : O) < capN N := by
  induction m with
  | zero => simpa using ep (capN_E N)
  | succ m ih =>
    rw [Nat.cast_succ,mul_add_one]
    exact plus (capN_E N) ih (baseN_lt_capN N)


end LogicUnity.CrossRepo.ConeDownJointStack

#print axioms LogicUnity.CrossRepo.ConeDownJointStack.bound
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.separate
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.early
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.Visible.old
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.Visible.zero
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.Visible.add
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.Visible.block_mem
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.Visible.strict
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.Visible.higher
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.top_eq
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.bound_cap

