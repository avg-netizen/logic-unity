import LogicUnity.CrossRepo.RoadWeakBaseRcoCov
namespace LogicUnity.CrossRepo.WeakBase.Rcm
variable {𝔐 : Model.{0}} [RCA0 𝔐]
open RCA0
theorem lt_s {a b : 𝔐.N} : a < b ↔ a + 1 ≤ b := (succ_le _ _).symm
theorem ad_l (a b : 𝔐.N) : (0:𝔐.N) ≤ a ∧ (0:𝔐.N) ≤ b := ⟨_root_.zero_le, _root_.zero_le⟩
grind_pattern ad_l => a + b
theorem o_pos : (0 : 𝔐.N) + 1 ≤ 1 := by rw [_root_.zero_add]
theorem o_ps : (0 : 𝔐.N) < 1 := lt_of_le_of_ne _root_.zero_le (fun h => succ_ne_zero (0 : 𝔐.N) (by rw [_root_.zero_add]; exact h.symm))
open Lean.Parser.Tactic in
macro "mo" : tactic => `(tactic| (by_contra hxx; (try simp only [nu, ne_eq, not_lt, not_le, lt_s, _root_.zero_add, mul_add, mul_one] at *); have hoo := o_ps (𝔐 := ‹Model›); generalize (1 : Model.N _) = uu at *; grind))
example (a b c : 𝔐.N) (h : a < b) (h2 : b ≤ c) : a < c + nu 5 := by mo
example (a b c : 𝔐.N) (h : a < b) (h2 : b ≤ c) : a + 1 ≤ c := by mo
example (a b c d : 𝔐.N) (h : a ≤ b) (h' : ¬ c ≤ d + a) : d + a < c + b := by mo
example (a b c : 𝔐.N) (h : a < b) (h' : b < a + 1) : False := by mo
example (a b c : 𝔐.N) (h : a < b + nu 4) (h' : ¬ a < b + nu 3) : a = b + nu 3 := by mo
example (a b c : 𝔐.N) (h : a < b + nu 4) (h' : ¬ a < b + nu 3) (h2 : a ≠ b + nu 3) : False := by mo
example (a b c d e : 𝔐.N) (h : a + d = b + e) (h' : a < b) (h2 : d ≤ c) : e < c := by mo
example (a b c d e : 𝔐.N) (h : a + d = b + e) (h' : a < b ∨ a = b ∧ d = e → c = 0) (h2 : a ≤ b) (h3 : 0 < c): False := by mo
example (a b : 𝔐.N) (h : a + nu 3 = nu 4) : a = 1 := by mo
example (a b : 𝔐.N) (h : a + nu 3 < nu 4) : a = 0 := by mo
example (a b k : 𝔐.N) (h : a + k * nu 6 + nu 3 < k * nu 6 + nu 4) : a = 0 := by mo
example (x y k m p : 𝔐.N) (h : x = m + k * nu 6 + nu 4) (h1 : y = m + (k + 1) * nu 6 + nu 4) (h2 : p < x) : p + nu 6 < y := by mo
example (x y k m p : 𝔐.N) (h : m + p ≤ x) (h' : x < m + p + k) (h2 : x = y + p) : m ≤ y ∧ y < m + k := by constructor <;> mo
end LogicUnity.CrossRepo.WeakBase.Rcm
