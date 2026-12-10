import LogicUnity.TrackA.UnitForest

/-!
# LogicUnity.TrackA.UnitBound

Upper half of the range statement in Theorem J (notes A-R09 §3): every unit forest has
valuation — hence rank — below `φ(2,0) = veblen 2 0`.

`J_le_eps` bounds the iteration hierarchy by the epsilon function:
`a < ε_ c → J l a ≤ ε_ (c + ω ^ (1 + l))`.  The lower half (every ordinal below `φ(2,0)`
is the rank of a unit forest) is proved by hand in A-R09 and is not formalized.
-/

namespace LogicUnity.TrackA

open Ordinal Order U

theorem eps_mono {a b : Ordinal.{0}} (h : a ≤ b) : ε_ a ≤ ε_ b :=
  veblen_le_veblen_iff_right.2 h

theorem add_opow_lt_eps {c a : Ordinal.{0}} (h : a < ε_ c) : a + ω ^ a < ε_ c := by
  have hp : IsPrincipal (· + ·) (ω ^ (ε_ c : Ordinal.{0})) := isPrincipal_add_omega0_opow _
  rw [omega0_opow_epsilon] at hp
  have h2 : ω ^ a < ε_ c := by
    have := (opow_lt_opow_iff_right one_lt_omega0).2 h
    rwa [omega0_opow_epsilon] at this
  exact hp h h2

theorem omega_le_opow_one_add (l : Ordinal.{0}) : ω ≤ ω ^ (1 + l) := by
  have := opow_le_opow_right omega0_pos (le_self_add : (1 : Ordinal.{0}) ≤ 1 + l)
  simpa using this

/-- The iteration hierarchy is bounded by the epsilon function. -/
theorem J_le_eps (l : Ordinal.{0}) : ∀ c a : Ordinal.{0}, a < ε_ c → J l a ≤ ε_ (c + ω ^ (1 + l)) := by
  induction l using Ordinal.limitRecOn with
  | zero =>
    intro c a h
    rw [J_zero]
    exact (add_opow_lt_eps h).le.trans (eps_mono le_self_add)
  | add_one l ih =>
    intro c a h
    rw [J_add_one]
    have iter : ∀ n : ℕ, (J l)^[n] a ≤ ε_ (c + ω ^ (1 + l) * (n : Ordinal)) := by
      intro n
      induction n with
      | zero => simpa using h.le
      | succ n ihn =>
        rw [Function.iterate_succ_apply']
        have hb : (J l)^[n] a < ε_ (c + ω ^ (1 + l) * (n : Ordinal) + 1) :=
          lt_of_le_of_lt ihn (veblen_lt_veblen_iff_right.2 (lt_add_one _))
        have := ih _ _ hb
        rwa [add_assoc (c + ω ^ (1 + l) * (n : Ordinal)), one_add_of_omega0_le (omega_le_opow_one_add l),
          add_assoc, ← mul_add_one, ← Nat.cast_succ] at this
    apply Ordinal.iSup_le
    intro n
    refine (iter n).trans (eps_mono ((add_le_add_iff_left _).2 ?_))
    rw [← add_assoc, ← Order.succ_eq_add_one (1 + l), opow_succ]
    exact mul_le_mul_right (natCast_lt_omega0 n).le _
  | limit l hl ih =>
    intro c a h
    rw [J_limit hl]
    apply Ordinal.iSup_le
    intro μ
    exact (ih μ.1 μ.2 c a h).trans (eps_mono ((add_le_add_iff_left _).2
      (opow_le_opow_right omega0_pos ((add_le_add_iff_left _).2 (le_of_lt μ.2)))))

/-- `φ(2,0)`. -/
noncomputable abbrev phi20 : Ordinal.{0} := veblen 2 0

theorem eps_phi20 : ε_ phi20 = phi20 := veblen_veblen_of_lt (by norm_num) 0

theorem opow_phi20 : ω ^ phi20 = phi20 := by
  have := veblen_veblen_of_lt (o₁ := 0) (o₂ := 2) (by norm_num) (0 : Ordinal.{0})
  rwa [veblen_zero_apply] at this

theorem eps_lt_phi20 {a : Ordinal.{0}} (h : a < phi20) : ε_ a < phi20 := by
  exact lt_of_lt_of_eq (veblen_lt_veblen_iff_right.2 h) eps_phi20

theorem opow_lt_phi20 {a : Ordinal.{0}} (h : a < phi20) : ω ^ a < phi20 := by
  have := (opow_lt_opow_iff_right one_lt_omega0).2 h
  rwa [opow_phi20] at this

theorem add_lt_phi20 {a b : Ordinal.{0}} (ha : a < phi20) (hb : b < phi20) : a + b < phi20 := by
  have hp : IsPrincipal (· + ·) (ω ^ phi20) := isPrincipal_add_omega0_opow _
  rw [opow_phi20] at hp
  exact hp ha hb

theorem one_lt_phi20 : (1 : Ordinal.{0}) < phi20 := by
  have h0 : (0 : Ordinal.{0}) < phi20 := veblen_pos
  have := opow_lt_phi20 h0
  simpa using this

/-- **Theorem J, upper bound**: every unit forest has valuation below `φ(2,0)`. -/
theorem t_lt_phi20 (x : U) : t x < phi20 := by
  induction x with
  | nil => exact veblen_pos
  | child i k ihi ihk => exact add_lt_phi20 ihi (opow_lt_phi20 ihk)
  | unit i l ihi ihl =>
    show J (t l) (t i) < phi20
    have ha : t i < ε_ (t i + 1) :=
      lt_of_le_of_lt (right_le_veblen 1 (t i)) (veblen_lt_veblen_iff_right.2 (lt_add_one _))
    refine lt_of_le_of_lt (J_le_eps (t l) _ _ ha) (eps_lt_phi20 ?_)
    exact add_lt_phi20 (add_lt_phi20 ihi one_lt_phi20) (opow_lt_phi20 (add_lt_phi20 one_lt_phi20 ihl))

/-- Every rank of a unit forest is below `φ(2,0)`. -/
theorem rank_lt_phi20 {x : U} {α : Ordinal.{0}} (h : HasRankU x α) : α < phi20 := by
  rw [(hasRankU_iff x α).1 h]; exact t_lt_phi20 x

/-- **Open Lean target** (proved by hand in A-R09 §3): every ordinal below `φ(2,0)` is the
valuation of a unit forest. With `rank_lt_phi20` this says the ranks of unit forests are
exactly the ordinals below `φ(2,0)`.

STATUS (A-R13): proved — `UnitRange.target_J_surjective`; `UnitRange.rank_range`. -/
def Target_J_surjective : Prop := ∀ α : Ordinal.{0}, α < phi20 → ∃ x : U, t x = α

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.rank_lt_phi20
