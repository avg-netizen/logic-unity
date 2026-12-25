import LogicUnity.CrossRepo.RoadWalls3LawBelow

/-! The law for the walls of pure order 3, part 5: between two strongly critical numbers.
`kappa_between`: let `g < i`, `i` an epsilon number, and no `j` with `φ_j 0 = j` in `(g, i)`. Then `k i = w (ω^g) · i`.
`law_between`: so the law gives `w i` for `i = φ_ζ x` in this gap from `w (ω^g)` and the walls with the smaller numbers `lastE ζ`, `lastE x`.
For `g` an epsilon number `ω^g = g`; for `g = 0` the factor is `w 1 = 1`; for `g = canonicalAnswer 2` it is the first third-row target. -/
namespace LogicUnity.CrossRepo.RoadWalls3Law
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCoreHierarchy RnGeneralKappaRecursion RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open DotWalls3EpsilonRoof RoadWalls3Levels RoadWalls3Values
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open scoped Ordinal
open Classical

local notation "R₃" => canon (· ≤ 3) false
local notation "C" => coreBoundN 3
local notation "w" => lhB R₃ C
local notation "k" => kappaB R₃ C
variable {ζ i g : O}

theorem eps_mul (e : ω ^ i = i) {a b : O} (ha : a < i) (hb : b < i) : a * b < i := by
  have := isPrincipal_mul_omega0_opow_opow i
  rw [e, e] at this; exact this ha hb

theorem eps_add (e : ω ^ i = i) {a b : O} (ha : a < i) (hb : b < i) : a + b < i := by
  have := isPrincipal_add_omega0_opow i
  rw [e] at this; exact this ha hb

theorem eps_absorb (e : ω ^ i = i) {a : O} (a0 : 0 < a) (ha : a < i) : a * i = i := by
  have := mul_omega0_opow_opow a0 (b := i) (by rwa [e, e])
  rwa [e, e] at this

theorem opow_lt_eps (e : ω ^ i = i) {a : O} (ha : a < i) : ω ^ a < i := by
  conv_rhs => rw [← e]
  exact (opow_lt_opow_iff_right one_lt_omega0).2 ha

/-- Below an epsilon number: epsilon numbers are cofinal, or there is a last one above `g`, or none above `g`. -/
theorem eps_cases (gi : g < i) : (∀ j < i, ∃ e, j < e ∧ e < i ∧ ω ^ e = e) ∨
    ∃ β < i, (∀ j, β < j → j < i → ω ^ j ≠ j) ∧ (β = g ∨ (g < β ∧ ω ^ β = β)) := by
  by_cases h : ∀ j < i, ∃ e, j < e ∧ e < i ∧ ω ^ e = e
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨j₀, j₀i, h₀⟩ := h
  let B : Set O := {j | g ≤ j ∧ j < i ∧ ∀ e, j < e → e < i → ω ^ e ≠ e}
  have ne : B.Nonempty := ⟨max g j₀, le_max_left _ _, max_lt gi j₀i, fun e l l' => h₀ e ((le_max_right _ _).trans_lt l) l'⟩
  obtain ⟨gb, bi, hb⟩ := csInf_mem ne
  set β := sInf B with hβ
  refine ⟨β, bi, hb, ?_⟩
  rcases gb.lt_or_eq with l | l
  swap
  · exact Or.inl l.symm
  refine Or.inr ⟨l, ?_⟩
  have near : ∀ j < β, ∃ e, j < e ∧ e ≤ β ∧ ω ^ e = e := by
    intro j hj
    have hm : max g j < β := max_lt l hj
    have := notMem_of_lt_csInf' hm
    have : ∃ e, max g j < e ∧ e < i ∧ ω ^ e = e := by
      by_contra! no
      exact this ⟨le_max_left _ _, hm.trans bi, no⟩
    obtain ⟨e, a, b, c⟩ := this
    refine ⟨e, (le_max_right _ _).trans_lt a, ?_, c⟩
    by_contra! c'
    exact hb e c' b c
  by_contra ne
  have lim : Order.IsSuccLimit β := by
    refine Ordinal.isSuccLimit_iff.2 ⟨(zero_le.trans_lt l).ne', fun j cov => ?_⟩
    obtain ⟨e, a, b, c⟩ := near j cov.1
    rcases b.lt_or_eq with b | rfl
    · exact cov.2 a b
    · exact ne c
  refine ne (le_antisymm ((opow_le_of_isSuccLimit omega0_ne_zero lim).2 fun j hj => ?_) (right_le_opow _ one_lt_omega0))
  obtain ⟨e, a, b, c⟩ := near j hj
  exact ((opow_le_opow_right omega0_pos a.le).trans c.le).trans b

/-- **Between strongly critical numbers the first point of the wall `i` is `w (ω^g) · i`.** -/
theorem kappa_between (i : O) : i < canonicalAnswer 3 → ω ^ i = i → g < i → (∀ j, g < j → j < i → veblen j 0 ≠ j) →
    k i = w (ω ^ g) * i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi e gi no
    have ll := eps_limit e
    have hg : ω ^ g < canonicalAnswer 3 := (opow_lt_eps e gi).trans hi
    have A0 : 0 < w (ω ^ g) := zero_le.trans_lt (w_mono (i := 0) (opos g) hg)
    have IH : ∀ e' < i, ω ^ e' = e' → g < e' → k e' = w (ω ^ g) * e' := fun e' l h1 h2 =>
      ih e' l (l.trans hi) h1 h2 fun j a b => no j a (b.trans l)
    rcases eps_cases gi with cof | ⟨β, βi, none, h⟩
    · refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
      · obtain ⟨j, ji, hj⟩ := w_sup hi ll h
        obtain ⟨e', a, b, c⟩ := cof _ (max_lt gi ji)
        have := hj.trans (wk ((le_max_right _ _).trans_lt a) (b.trans hi))
        rw [IH e' b c ((le_max_left _ _).trans_lt a)] at this
        exact this.not_ge (mul_le_mul_right b.le _)
      · obtain ⟨c, hc, lt⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit ll).1 h
        obtain ⟨e', a, b, h'⟩ := cof _ (max_lt gi hc)
        have := lt.trans_le (mul_le_mul_right ((le_max_right _ _).trans a.le) (w (ω ^ g)))
        rw [← IH e' b h' ((le_max_left _ _).trans_lt a)] at this
        exact ((this.trans_le (kappaB_le_lhB h3 (by decide))).trans (wk b hi)).false
    · have hk := epsilon_kappa hi e βi none
      rcases h with rfl | ⟨gβ, eβ⟩
      · exact hk
      rw [hk, eβ]
      have hβ := βi.trans hi
      have kβ := IH β βi eβ gβ
      have β0 : 0 < β := zero_le.trans_lt gβ
      refine le_antisymm ?_ ?_
      · obtain ⟨ζ, x, p, ζβ, xβ, hx⟩ : ∃ ζ x, 0 < ζ ∧ ζ < β ∧ x < β ∧ veblen ζ x = β := by
          rcases cases_all β with h | ⟨γ, α, eq, αβ⟩ | h | h
          · exact (β0.ne' h).elim
          · refine (αβ.ne ?_).elim
            have := lastE_add γ α
            rw [← eq] at this
            rw [← this]
            have h2 := lastE_add 0 β
            rwa [zero_add, eβ] at h2
          · exact h
          · exact (no β gβ βi h).elim
        have l := law_phi p (hx ▸ ζβ) (hx ▸ xβ) (hx ▸ hβ)
        rw [hx, kβ] at l
        have t : ∀ y < β, w (lastE y) ≤ w (ω ^ g) * β := fun y hy => kβ ▸ (wk (lastE_lt hy) hβ).le
        have M : w β ≤ w (ω ^ g) * (β * ω ^ ζ + β * ζ + β + β) := by
          rw [l]
          simp only [mul_add, ← mul_assoc]
          exact add_le_add (add_le_add le_rfl (t ζ ζβ)) (t x xβ)
        have small : β * ω ^ ζ + β * ζ + β + β < i :=
          eps_add e (eps_add e (eps_add e (eps_mul e βi (opow_lt_eps e (ζβ.trans βi))) (eps_mul e βi (ζβ.trans βi))) βi) βi
        calc w β * i ≤ w (ω ^ g) * (β * ω ^ ζ + β * ζ + β + β) * i := mul_le_mul_left M i
          _ = w (ω ^ g) * i := by rw [mul_assoc, eps_absorb e (β0.trans_le le_add_self) small]
      · refine mul_le_mul_left ?_ i
        have : ω ^ g < β := opow_lt_eps eβ gβ
        exact (w_mono this hβ).le

/-- **The law between strongly critical numbers.** -/
theorem law_between {x : O} (p : 0 < ζ) (hζ : ζ < veblen ζ x) (hx : x < veblen ζ x) (hi : veblen ζ x < canonicalAnswer 3)
    (hg : g < veblen ζ x) (no : ∀ j, g < j → j < veblen ζ x → veblen j 0 ≠ j) :
    w (veblen ζ x) = w (ω ^ g) * (veblen ζ x * (ω ^ ζ + ζ)) + w (lastE ζ) + w (lastE x) := by
  have V : Lev ζ (veblen ζ x) := (lev_range p _).2 ⟨x, rfl⟩
  have l := law_phi p hζ hx hi
  rw [kappa_between _ hi (V.eps p) hg no] at l
  rw [l, mul_add, mul_add, mul_assoc, mul_assoc]

/-- The wall number `canonicalAnswer 2` is the target of the first pair with the third relation. -/
theorem first_target : ∃ T a, RowTargetsAbove R₃ 3 T ∧ a < T ∧ R₃ 3 a T ∧ canonicalAnswer 2 < canonicalAnswer 3 ∧
    w (canonicalAnswer 2) = T := by
  obtain ⟨T, a, F, aT, e, TC⟩ := first_pair
  obtain ⟨h, eq⟩ := DotWalls3Transfinite.first_target_index h3 F aT e TC
  rw [thetaB_eq (exact_three h3) h3 (by decide)] at h
  exact ⟨T, a, F, aT, e, h, eq⟩

#print axioms eps_cases
#print axioms kappa_between
#print axioms law_between
#print axioms first_target
end LogicUnity.CrossRepo.RoadWalls3Law
