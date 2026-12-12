import LogicUnity.CrossRepo.DepthOperation

/-! Finite forcing at both endpoints of an adjacent-depth fundamental child. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows} {n : ℕ}

/-- The endpoint for an incoming prefix followed by `k+1` lower markers. -/
noncomputable def depthChildTarget (d : ℕ) (es : List ℕ) (k : ℕ) (a : O) : O :=
  nestedPower a (d+1)*shapeOrd es+nestedPower a d*(k:O)+a^((d+1:ℕ):O)*ω

/-- The rank and the recomputed endpoint are forced on one finite sample
at every finite additive order at least one. -/
theorem depth_child_forced_minimum (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (d : ℕ) (es : List ℕ) (k : ℕ) :
    ForcedMinimum R n (depthChildTarget d es k) (depthChildValue d es (k+1)) := by
  by_cases empty : es=[]
  · subst es
    have shape (j : ℕ) : shapeOrd (List.replicate j 0)=(j:O) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [List.replicate_succ',shapeOrd_append,ih,Nat.cast_zero,opow_zero,Nat.cast_succ]
    have finite (j : ℕ) : it (B (d+1)) (j:O) (action 0)=(B (d+1))^[j] (action 0) := by
      induction j with
      | zero => exact iter_zero _ _
      | succ j ih => rw [Nat.cast_succ,iter_succ,ih,Function.iterate_succ_apply']
    have force := (mixed_open_forced hR hn d (List.replicate (k+1) 0) (by simp)).2
    rw [shape,mixedOpenValue,finite] at force
    have target : mixedTarget d ((k+1:ℕ):O) = depthChildTarget d [] k := by
      funext a
      simp only [Nat.cast_succ,mixedTarget_succ,depthChildTarget,shapeOrd,mul_zero,zero_add]
    rw [target] at force
    simpa only [depthChildValue,shapeOrd,iter_zero] using force
  have hi := (PowerTarget.power (le_refl (d+1))).shape es
  have lower := (PowerTarget.power (Nat.le_succ d)).finite k
  have last : PowerTarget (d+1) (fun a : O => a^((d+1:ℕ):O)) := by
    cases d with
    | zero => simp only [Nat.zero_add,Nat.cast_one,opow_one]; exact .base
    | succ j => exact .power (Nat.le_succ j |>.trans (Nat.le_succ (j+1)))
  have gen : PowerTarget (d+1) (depthChildTarget d es k) := (hi.add lower).add last.limit
  have wide : PowerTarget.Wide (d+1) (depthChildTarget d es k) := by
    intro a ea
    have cp := LogicUnity.Lanes.OpusA.shapeOrd_pos es empty
    have high := mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (nestedPower a (d+1))
    rw [mul_one] at high
    have exp : (1:O)≤((d+1:ℕ):O) := by exact_mod_cast (show 1≤d+1 by omega)
    have low : a ≤ a^((d+1:ℕ):O) := by
      simpa only [opow_one] using opow_le_opow_right (epsilon_pos ea) exp
    exact add_le_add (high.trans le_self_add) (low.trans (Ordinal.le_mul_left _ omega0_pos))
  exact gen.forcedMinimum wide hR hn (original_depth_child_minimum (presents_canon (· ≤ 1) true) d es k)

/-- Each literal child from the M image carries the simultaneous
finite certificate for its exact original-reflection minimum. -/
theorem mixed_depth_fundamental_forced (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (d : ℕ) (es : List ℕ) (m : ℕ) :
    let k := 2^m
    let l := highMarkersD (d+1) es .nil
    let q := (atUnit .nil .nil (.mark l (.node (bare (d+1)) .nil))).rows
    let child := (atUnit .nil .nil (markerSeq (d+1) k l)).rows
    Raw.M (openRowsD (d+1) (es ++ [0])) = some q ∧ Raw.E q m = some child ∧
      HasRankRaw child (depthChildValue d es k) ∧
      ForcedMinimum R n (depthChildTarget d es (k-1)) (depthChildValue d es k) := by
  dsimp only
  have count : 2^m-1+1=2^m := Nat.sub_add_cancel Nat.one_le_two_pow
  have raw := original_mixed_depth_fundamental (presents_canon (· ≤ 1) true) d es m
  refine ⟨(mixed_transient_forced hR hn (d+1) es).2.1,raw.1,raw.2.1,?_⟩
  simpa only [count] using depth_child_forced_minimum hR hn d es (2^m-1)

/-- The rank and its endpoint are actual coordinates of the signed II-6 core. -/
theorem ii6_mixed_depth_fundamental_core (d : ℕ) (es : List ℕ) (m : ℕ) :
    let k := 2^m
    let b := depthChildValue d es k
    b ∈ canonicalCore 2 true ∧ depthChildTarget d es (k-1) b ∈ canonicalCore 2 true := by
  exact (mixed_depth_fundamental_forced (presents_canon (· ≤ 2) true) (by decide) d es m).2.2.2.core

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.depth_child_forced_minimum
#print axioms LogicUnity.CrossRepo.mixed_depth_fundamental_forced
#print axioms LogicUnity.CrossRepo.ii6_mixed_depth_fundamental_core
