import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinNeed
import LogicUnity.CrossRepo.RoadCrossRootMainMeasNfEx

/-!
# Examples for the patterns with finitely many relations

`prog_right`: the direct program of `MainMeasNf*`, applied to the translation, computes the least copy along ω. The examples are checked by evaluation at each
build (`#guard`; a computation, not a proof in the kernel). `good` is the condition `Good`, with the faster test for decomposed patterns.
-/

namespace LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasCalc (Nm)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasNf
open Cardinal

set_option autoImplicit false

universe u

/-- **The least copy along ω by a program without search.** -/
theorem prog_right {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {D : Dat} (G : Good D) :
    (∃ x : Fin D.1 → (plus r h).Iter ℕ, CopY r h D x) ↔ ∃ v, direct (tr D) = some v ∧ CopY r h D (pts r h D.1 v) ∧
      ∀ y : Fin D.1 → (plus r h).Iter ℕ, CopY r h D y → pts r h D.1 v ≤ y := by
  obtain ⟨a, b⟩ := least_tr r h (I := ℕ) G
  constructor
  · intro ex
    obtain ⟨v, e, l1, l2⟩ := (direct_iff r h (tr_full G.1)).mp (a.mp ex)
    exact ⟨v, e, (b _).mpr ⟨l1, l2⟩⟩
  · rintro ⟨v, -, c, -⟩; exact ⟨_, c⟩

namespace Ex
open LogicUnity.CrossRepo.MainMeasNf.Ex (Fc chain sum one sh)

/-- a is a mark; x a·x m = x b; b is the next mark after a. -/
def mk (a : ℕ) (s : Bool := true) : Fc := ((6, a, a, a), s)
def tm (a m b : ℕ) (s : Bool := true) : Fc := ((5, a, m, b), s)
def nx (a b : ℕ) (s : Bool := true) : Fc := ((7, a, b, b), s)

/-- The test, as `Good`, with `fullB`. -/
def good (D : Dat) : Bool := fullB D && decide (((3, 0, 0, 0), true) ∈ D.2) && D.2.all (fun f => decide (Ok D f)) &&
  (List.range D.1).all fun a => (List.range D.1).all fun b => decide (Qs D a → Mk D b → a ≠ b → Dn D a b)

theorem good_iff (D : Dat) : good D = true ↔ Good D := by
  simp only [good, Bool.and_eq_true, fullB_iff, List.all_eq_true, decide_eq_true_eq, List.mem_range, Good, and_assoc]

/-- The least copy as text. -/
def sf (D : Dat) : String := sh (tr D)

/-- 1 and the next mark. -/
def a1 : Dat := (2, one 0 :: chain [0, 1] ++ [mk 1, nx 0 1])
#guard good a1 && sf a1 == "1, ω"

/-- 1 and a mark that is not the next one. -/
def a2 : Dat := (2, one 0 :: chain [0, 1] ++ [mk 1, nx 0 1 false])
#guard good a2 && sf a2 == "1, ω^(ω)"

/-- Three marks, each time not the next one: with 4 points the last mark is ω^(ω^5). -/
def a3 : Dat := (4, one 0 :: chain [0, 1, 2, 3] ++ [mk 1, mk 2, mk 3, nx 0 1 false, nx 0 2 false, nx 0 3 false, nx 1 2 false, nx 1 3 false, nx 2 3 false,
  nx 2 1 false, nx 3 1 false, nx 3 2 false])
#guard good a3 && sf a3 == "1, ω^(ω), ω^(ω^3), ω^(ω^5)"

/-- A mark after 1 and a mark after that, and the product of the second with the first. -/
def a4 : Dat := (4, one 0 :: chain [0, 1, 2, 3] ++ [mk 1, mk 2, nx 0 1, nx 1 2, nx 0 2 false, nx 2 1 false, tm 2 1 3])
#guard good a4 && sf a4 == "1, ω, ω^(ω), ω^(ω+1)"

/-- The first product in the other order: ω·ω^ω = ω^ω, so this has no copy. -/
def a5 : Dat := (4, one 0 :: chain [0, 1, 2, 3] ++ [mk 1, mk 2, nx 0 1, nx 1 2, nx 0 2 false, nx 2 1 false, tm 1 2 3])
#guard good a5 && sf a5 == "no copy"

/-- An indecomposable point that is no mark and not closed. -/
def a6 : Dat := (2, one 0 :: chain [0, 1] ++ [mk 1 false, MainMeasNf.Ex.cl 1 false])
#guard good a6 && sf a6 == "1, ω^(2)"

/-- A point strictly between 1 and the next mark: no copy. If the mark is not the next one, there is a copy. -/
def a7 (s : Bool) : Dat := (3, one 0 :: chain [0, 1, 2] ++ [mk 2, nx 0 2 s])
#guard good (a7 true) && sf (a7 true) == "no copy"
#guard good (a7 false) && sf (a7 false) == "1, ω, ω^(ω)"

/-- The pattern of `open_next`, with the question decided in both ways. Neither copy lies below the other one. -/
def a8 (s : Bool) : Dat := shut s
#guard good (a8 true) && sf (a8 true) == "1, ω, κ0, κ0·ω^(2)"
#guard good (a8 false) && sf (a8 false) == "1, ω^(ω), κ0, κ0·ω"
#guard !good opn

/-- The two marks said to be consecutive in both directions: no copy. -/
def a9 : Dat := (3, one 0 :: chain [0, 1, 2] ++ [mk 1, mk 2, nx 0 1, nx 0 2 false, nx 1 2, nx 2 1])
#guard good a9 && sf a9 == "no copy"

end Ex

end LogicUnity.CrossRepo.MainMeasFin
