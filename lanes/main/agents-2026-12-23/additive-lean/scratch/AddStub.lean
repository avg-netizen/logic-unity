import LogicUnity.CrossRepo.RoadPatMatVal
import LogicUnity.CrossRepo.LevelCore
namespace LogicUnity.CrossRepo.PatMat.Add
open Classical OriginalProblems.Patterns Ordinal
noncomputable def last (y : Ord) : Ord := sInf {s | s ≠ 0 ∧ ∃ d, d + s = y}
def T (R : Rows) : ℕ → Ord → Ord → Prop
  | 0, x, y => x < y
  | 1, x, y => x < y ∧ R 1 (last x) (last x + (y - x))
  | 2, x, y => (x < y ∧ R 1 (last x) (last x + (y - x))) ∧ last x < last y
  | k + 3, x, y => ((x < y ∧ R 1 (last x) (last x + (y - x))) ∧ last x < last y) ∧ R (k + 2) (last x) (last y)
variable {R : Rows} {A : ℕ → Prop} {a b c d u u' x y z η : Ord} {k : ℕ}
theorem last_split (h : y ≠ 0) : ∃ d, d + last y = y := sorry
theorem last_ne (h : y ≠ 0) : last y ≠ 0 := sorry
theorem last_principal (h : y ≠ 0) : Ordinal.IsPrincipal (· + ·) (last y) := sorry
theorem last_add (h : u ≠ 0) : last (d + u) = last u := sorry
theorem last_of_principal (h : a ≠ 0) (p : IsPrincipal (· + ·) a) : last a = a := sorry
theorem T_shift (h : u ≠ 0) : T R k (d + u) (d + u') ↔ T R k u u' := sorry
theorem T_between (hR : presents A true R) (h1 : A 1) (h : T R 1 x z) (l : x < y) (m : y ≤ z) : T R 1 x y := sorry
theorem row_principal (hR : presents A true R) (h1 : A 1) (h : a < b) (e : R 1 a b) : IsPrincipal (· + ·) a := sorry
theorem copy_one (hR : presents A true R) {N : ℕ} (h1 : A 1) (hA : ∀ k, 1 ≤ k → k < N → A k)
    (hab : a < b) (h : R 1 a b) {s t : ℕ} (g : Fin s → Ord) (u : Fin t → Ord) (hg : ∀ i, g i < a)
    (hu : ∀ j, a ≤ u j) (hub : ∀ j, u j < b) (hη : η < a) :
    ∃ u' : Fin t → Ord, (∀ j, η < u' j ∧ u' j < a) ∧ (∀ i j, u i < u j → u' i < u' j) ∧
      (∀ k ≤ N, ∀ i j, T R k (u i) (u j) → T R k (u' i) (u' j)) ∧
      (∀ j, last (u j) < a → last (u' j) = last (u j)) ∧ (∀ j, a ≤ last (u j) → η < last (u' j)) ∧
      (∀ i j, g i < last (u j) → g i < last (u' j)) ∧
      (∀ q, 2 ≤ q → q < N → ∀ i j, R q (g i) (last (u j)) → R q (g i) (last (u' j))) := sorry
theorem copy_top (hR : presents A true R) {N : ℕ} (h1 : A 1) (hA : ∀ k, 1 ≤ k → k < N → A k)
    (hab : a < b) (h : R 1 a b) {k : ℕ} (k2 : 2 ≤ k) (kN : k < N) (hac : a < c) (h' : R k a c) {s t v : ℕ}
    (g : Fin s → Ord) (u : Fin t → Ord) (p : Fin v → Ord) (hg : ∀ i, g i < a)
    (hu : ∀ j, a ≤ u j) (hub : ∀ j, u j < b) (hp : ∀ l, p l < c) (hη : η < c) :
    ∃ u' : Fin t → Ord, (∀ j, η < u' j ∧ u' j < c) ∧ (∀ i j, u i < u j → u' i < u' j) ∧
      (∀ q ≤ N, ∀ i j, T R q (u i) (u j) → T R q (u' i) (u' j)) ∧
      (∀ j, last (u j) < a → last (u' j) = last (u j)) ∧ (∀ j, a ≤ last (u j) → η < last (u' j)) ∧
      (∀ i j, g i < last (u j) → g i < last (u' j)) ∧
      (∀ q, 2 ≤ q → q < N → ∀ i j, R q (g i) (last (u j)) → R q (g i) (last (u' j))) ∧
      (∀ q, 1 ≤ q → q < k → ∀ l j, R q (p l) c → R q a (last (u j)) → R q (p l) (last (u' j))) := sorry
end LogicUnity.CrossRepo.PatMat.Add
