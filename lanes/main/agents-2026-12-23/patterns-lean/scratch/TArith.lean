import RoadWeakBasePatMap
namespace LogicUnity.CrossRepo.WeakBase
open RCA0
section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
theorem ltE (a b : 𝔐.N) : (a < b) = (a + 1 ≤ b) := propext (succ_le a b).symm
theorem neE (a b : 𝔐.N) : (¬ a = b) = (a + 1 ≤ b ∨ b + 1 ≤ a) := propext (by rw [succ_le, succ_le]; exact ne_iff_lt_or_gt)
theorem nlE (a b : 𝔐.N) : (¬ a < b) = (b ≤ a) := propext not_lt
theorem neE' (a b : 𝔐.N) : (¬ a ≤ b) = (b + 1 ≤ a) := propext (by rw [succ_le]; exact not_le)
end
set_option hygiene false in
macro "om" : tactic => `(tactic| ((try simp only [nlE, neE', ltE, ne_eq, neE] at *); have z01 : (0 : 𝔐.N) < 1 := Ktc.zero_lt_one'; grind))
variable {𝔐 : Model.{0}} [RCA0 𝔐] (a b c d x y e p p' q q' s s' : 𝔐.N) (h : 𝔐.N → 𝔐.N)
example (h : a < b) (k : b < c) : a + 1 < c := by om
example (h : a < b + 1 + 1) (k : ¬ a = b + 1) (q : b < a): False := by om
example (g : h (d + (p + 1)) = e + (p' + 1) ∨ h (d + (p + 1)) = e + (p' + q' + 1 + 1)) (g' : h (d + (p + q + 1 + 1)) = e + (p' + 1) ∨ h (d + (p + q + 1 + 1)) = e + (p' + q' + 1 + 1))
  (m : h (d + (p + 1)) < h (d + (p + q + 1 + 1))) : h (d + (p + 1)) = e + (p' + 1) ∧ h (d + (p + q + 1 + 1)) = e + (p' + q' + 1 + 1) := by om
example (h1 : ¬ a = 0) (h2 : ¬ a = p + 1) (h3 : ¬ a < p + 1) (h4 : a < p + q + 1 + 1) : p + 1 + 1 ≤ a ∧ a < p + 1 + 1 + q := by om
example (h1 : 0 < p) (h2 : d + (p + q + 1 + 1) ≤ x) (H : ∀ i j, i < j → j < x → h i < h j) : h d < h (d + 1) := by
  have := H d (d + 1); om
example (l : p + 1 + 1 ≤ a) : ∃ k, a = p + 1 + 1 + k := exists_add_of_le l
end LogicUnity.CrossRepo.WeakBase
