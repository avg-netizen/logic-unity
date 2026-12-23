import LogicUnity.CrossRepo.RoadCrossRootWqoEname
/-!
# CROSS-ROOT: between the fixed points `z_m` there are other fixed points of ε

`fs_eps_up` and `walk_cover` speak of the indices above `z_m = zr εF m` (`z_0 = C`) and below the next fixed point of `a ↦ ε_a`.
* **`fix_between`**: this next fixed point is not `z_(m+1)`: there is a fixed point strictly between `z_m` and `z_(m+1)`.
So the indices from there up to `z_(m+1)` are not covered by these theorems.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open TransfiniteVeblenCodeSem (Diag FixAll)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-- **There is a fixed point of `a ↦ ε_a` strictly between `z_m` and `z_(m+1)`.** -/
theorem fix_between (m : ℕ) : ∃ y : O, Calc.zr εF m < y ∧ y < Calc.zr εF (m+1) ∧ ε_ y = y := by
  have v : IsNormal εF := epsilon_jump.normal
  have e : EpsilonRange εF := epsilon_jump.eps
  have w := (next_spec (TransfiniteVeblenCodeSem.sec_normal (Calc.zr εF m) v (e.pos 0) 1) (Calc.zr εF m)).1
  have z : Calc.zr εF (m+1) = nextOf (level (Calc.zr εF m) εF 1) (Calc.zr εF m) := Calc.zr_succ εF m
  rw [z]
  have lt := w.1
  have pos : 0 < Calc.zr εF m := (show (0:O) < Calc.zr εF 0 from by have h := Calc.zr_eps epsilon_jump 0; rw [← h]; exact opow_pos _ omega0_pos).trans_le (Calc.zr_mono epsilon_jump (Nat.zero_le m))
  have n1 : IsNormal (level 0 εF 1) := TransfiniteVeblenCodeSem.sec_normal 0 v (e.pos 0) 1
  have one : (1:O) < nextOf (level (Calc.zr εF m) εF 1) (Calc.zr εF m) := (Order.one_le_iff_pos.mpr pos).trans_lt lt
  have fx : level 0 εF 1 (nextOf (level (Calc.zr εF m) εF 1) (Calc.zr εF m)) = _ := prior_fixed v e pos w.2 one
  have lim : Order.IsSuccLimit (nextOf (level (Calc.zr εF m) εF 1) (Calc.zr εF m)) := by
    rw [← z,← Calc.zr_eps epsilon_jump (m+1)]
    exact isSuccLimit_opow_left isSuccLimit_omega0 (by rw [z]; exact (pos.trans lt).ne')
  refine ⟨level 0 εF 1 (Calc.zr εF m+1),(lt_add_one _).trans_le n1.strictMono.le_apply,?_,((first_mem v (e.pos 0)).mp ⟨_,rfl⟩).1⟩
  calc _ < level 0 εF 1 (nextOf (level (Calc.zr εF m) εF 1) (Calc.zr εF m)) := n1.strictMono (lim.succ_lt lt)
    _ = _ := fx
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fix_between
