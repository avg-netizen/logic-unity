import LogicUnity.Lanes.OpusA.ReachOmega
import LogicUnity.Lanes.OpusA.ReachEps

/-!
# LogicUnity.Lanes.OpusA8.ReachEpsBelow

The obstruction above the `reach_multi` ceiling, quantified (rows `0, 1`, any `allowed`):
a point `r` that `≤₁`-reaches far enough beyond a principal `b > r` is `≥ φ(ω+m, 0)`, and one
reaching `b + r·m` for every `m` (e.g. any `r < Q ≤ c` with `ω^Q = Q`, `Q` the reach target) is
`≥ φ(ω·2, 0)`.  So below `φ(ω·2, 0)` no small point reaches an ε-number above it.
-/

namespace LogicUnity.Lanes.OpusA8

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA

variable {allowed : ℕ → Prop} {R : Rows}

/-- Downward-closed form of lane OpusA's lower bound. -/
theorem veblen_omega_add_le_of_reach_le (hR : presents allowed true R) (h1 : allowed 1)
    (m : ℕ) {r b c : Ordinal.{0}} (hr : 0 < r) (hrb : r < b) (hb : IsPrincipal (· + ·) b)
    (h : R 1 r c) (hc : b + r * (m : Ordinal) ≤ c) : veblen (ω + (m : Ordinal)) 0 ≤ r :=
  veblen_omega_add_le_of_reach hR h1 m hr hrb hb
    (row1_mono hR h1 h (hrb.le.trans le_self_add) hc)

/-- If `r` reaches past `b_m + r·m` (some principal `b_m > r`) for every `m`, then
`φ(ω·2, 0) ≤ r`. -/
theorem veblen_omega_two_le_of_reach (hR : presents allowed true R) (h1 : allowed 1)
    {r c : Ordinal.{0}} (hr : 0 < r) (h : R 1 r c)
    (hc : ∀ m : ℕ, ∃ b, r < b ∧ IsPrincipal (· + ·) b ∧ b + r * (m : Ordinal) ≤ c) :
    veblen (ω * 2) 0 ≤ r := by
  have h2 : (ω * 2 : Ordinal.{0}) = ω + ω := by rw [← one_add_one_eq_two, mul_add, mul_one]
  have hall : ∀ m : ℕ, veblen (ω + (m : Ordinal)) 0 ≤ r := fun m => by
    obtain ⟨b, hrb, hb, hbc⟩ := hc m
    exact veblen_omega_add_le_of_reach_le hR h1 m hr hrb hb h hbc
  have hlim : IsSuccLimit (ω * 2 : Ordinal.{0}) := by
    rw [h2]; exact isSuccLimit_add _ isSuccLimit_omega0
  rw [isNormal_veblen_zero.le_iff_forall_le hlim]
  intro o ho
  rw [h2] at ho
  rcases lt_or_ge o ω with h' | h'
  · have hmono := isNormal_veblen_zero.strictMono.monotone
      (show o ≤ ω + ((0 : ℕ) : Ordinal) by simpa using h'.le)
    exact hmono.trans (hall 0)
  · have e := Ordinal.add_sub_cancel_of_le h'
    rw [← e] at ho
    have hd : o - ω < ω := (add_lt_add_iff_left _).1 ho
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hd
    rw [← e, hn]; exact hall n

/-- **No small point reaches an ε-number from below `φ(ω·2,0)`**: if `0 < r < Q`, `ω^Q = Q`
and `r ≤₁ Q`, then `φ(ω·2, 0) ≤ r`. -/
theorem veblen_omega_two_le_of_reach_eps (hR : presents allowed true R) (h1 : allowed 1)
    {r Q : Ordinal.{0}} (hr : 0 < r) (hrQ : r < Q) (hQ : ω ^ Q = Q) (h : R 1 r Q) :
    veblen (ω * 2) 0 ≤ r := by
  have hQP : IsPrincipal (· + ·) Q := by rw [← hQ]; exact isPrincipal_add_omega0_opow _
  have hQlim : IsSuccLimit Q := by
    rw [← hQ]
    exact isSuccLimit_opow_left isSuccLimit_omega0 (hr.trans hrQ).ne'
  refine veblen_omega_two_le_of_reach hR h1 hr h fun m => ⟨ω ^ (r + 1), ?_,
    isPrincipal_add_omega0_opow _, ?_⟩
  · exact (right_le_opow r one_lt_omega0).trans_lt
      ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one r))
  · have hb : ω ^ (r + 1) < Q := by
      rw [← hQ]; exact (opow_lt_opow_iff_right one_lt_omega0).2 (hQlim.add_one_lt hrQ)
    have hrm : r * (m : Ordinal) < Q := by
      induction m with
      | zero => simpa using hr.trans hrQ
      | succ k ih => rw [Nat.cast_succ, mul_add_one]; exact hQP ih hrQ
    exact (hQP hb hrm).le

end LogicUnity.Lanes.OpusA8

#print axioms LogicUnity.Lanes.OpusA8.veblen_omega_add_le_of_reach_le
#print axioms LogicUnity.Lanes.OpusA8.veblen_omega_two_le_of_reach
#print axioms LogicUnity.Lanes.OpusA8.veblen_omega_two_le_of_reach_eps
