-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadPatOrdTrans; 6 of 154 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Transfer of copies to the target

Let `R h a d`, `a < d`, `h ≥ 2`, and `R k a c`, `a < c`, `k ≥ 1`. A finite set `y` in `[a, c)` has copies below `a`, as high
as one likes (`reflect`). `transfer_up`: it has copies below `d`, as high as one likes, that keep the order, the
relations from points `x < a` and those among the `y j`; `R m (y j) c` gives `R m (y'' j) d` for `m < k`, `m ≤ h - 2`;
and **every `z < d` with `R μ z d`, `μ ≤ h - 1`, is related to the copy `y'' j` in each row `m ≤ μ` in which `a` is related to `y j`**.
The last clause applies to `z = a`, which reflection below `a` cannot say.

The proof is one sentence with `h` blocks and the parameters `x`: for all `z` with the property `CP` in the rows `μ` there is a copy above them.
-/

namespace LogicUnity.CrossRepo.PatMat

open Classical OriginalProblems.Patterns Ordinal

variable {R : Rows} {A : ℕ → Prop} {b : Bool}

theorem row_trans' (hR : presents A b R) {k : ℕ} (hk : 1 ≤ k) (hA : A k) {x y z : Ord} (h : R k x y) (h' : R k y z) :
    R k x z := by
  have H := (hR.2 k hk hA x y).1 h
  have H' := (hR.2 k hk hA y z).1 h'
  exact (hR.2 k hk hA x z).2 ⟨H.1.trans H'.1, fun bs hbs n p hp v hv =>
    (H.2 bs hbs n p hp v hv).trans (H'.2 bs hbs n p hp v fun i hi => (hv i hi).trans_le H.1)⟩

end LogicUnity.CrossRepo.PatMat
