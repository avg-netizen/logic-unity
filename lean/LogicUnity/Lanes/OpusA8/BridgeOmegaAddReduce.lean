import LogicUnity.Lanes.OpusA.BridgeReflect
import LogicUnity.Lanes.OpusA5.ReachPrincipalTop

/-!
# LogicUnity.Lanes.OpusA8.BridgeOmegaAddReduce

The single-arc shape `a ≤₁ b + a·(m+1)` (`b` additively principal, `b > a`).  Lane OpusA's
`bridge_arc_omega_add` gives the application side `φ(ω+m+1, 0)` and the lower half of the
reflection side.  Here: the realization witness `b = a·ω` (the least principal above
`a = φ(ω+m+1,0)`) is principal and above `a`, so the **exact two-sided theorem reduces to the
single reach `R 1 a (a·ω + a·(m+1))`** (`bridge_omega_add_exact_of_reach`).  That reach lies
above the `reach_multi` ceiling `a ≤ φ(ω,0)` and is left open (see the lane report).
-/

namespace LogicUnity.Lanes.OpusA8

open OriginalProblems.Patterns Ordinal LogicUnity.TrackA.Raw LogicUnity.Lanes.OpusA

/-- `ω^φ(o,0) = φ(o,0)` for `o > 0`. -/
theorem omega_opow_veblen_pos {o : Ordinal.{0}} (ho : 0 < o) :
    ω ^ veblen o 0 = veblen o 0 := by
  rw [← veblen_zero_apply]; exact veblen_veblen_of_lt ho 0

/-- For `o > 0`, `φ(o,0)·ω = ω^(φ(o,0)+1)` is additively principal and above `φ(o,0)`;
it is the least additively principal ordinal above `φ(o,0)`. -/
theorem principal_above_veblen {o : Ordinal.{0}} (ho : 0 < o) :
    veblen o 0 < veblen o 0 * ω ∧ IsPrincipal (· + ·) (veblen o 0 * ω) ∧
      ∀ b, veblen o 0 < b → IsPrincipal (· + ·) b → veblen o 0 * ω ≤ b := by
  have hfix := omega_opow_veblen_pos ho
  have hpos : (0 : Ordinal) < veblen o 0 := veblen_pos
  have heq : veblen o 0 * ω = ω ^ (veblen o 0 + 1) := by
    rw [opow_add, opow_one, hfix]
  refine ⟨by simpa using (mul_lt_mul_iff_right₀ hpos).2 one_lt_omega0,
    by rw [heq]; exact isPrincipal_add_omega0_opow _, fun b hb hP => ?_⟩
  -- a principal `b > φ` is `ω^e` with `e > φ`, so `e ≥ φ+1`
  obtain ⟨e, rfl⟩ := isPrincipal_add_iff_zero_or_omega0_opow.1 hP |>.resolve_left
    (by rintro rfl; exact not_lt_zero hb)
  rw [heq]
  refine opow_le_opow_right omega0_pos (Order.add_one_le_of_lt ?_)
  rw [← hfix] at hb
  exact (opow_lt_opow_iff_right one_lt_omega0).1 hb

/-- **Reduction of the exact `b + a·(m+1)` theorem to one reach.**  If
`φ(ω+m+1,0) ≤₁ φ(ω+m+1,0)·ω + φ(ω+m+1,0)·(m+1)` then `φ(ω+m+1,0)` is the least `a > 0` that
`≤₁`-reaches `b + a·(m+1)` for some additively principal `b > a` — the same ordinal as the
application side of `bridge_arc_omega_add`.  (Lower half: lane OpusA, any `allowed`.) -/
theorem bridge_omega_add_exact_of_reach (m : ℕ) :
    HasRankRaw (pat4 (LogicUnity.TrackA.place4 (arcTermSucc ([1] ++ List.replicate (m + 1) 0))))
        (veblen (ω + ((m + 1 : ℕ) : Ordinal.{0})) 0) ∧
    ∀ (allowed : ℕ → Prop) (R : Rows), presents allowed true R → allowed 1 →
      R 1 (veblen (ω + ((m + 1 : ℕ) : Ordinal.{0})) 0)
        (veblen (ω + ((m + 1 : ℕ) : Ordinal.{0})) 0 * ω +
          veblen (ω + ((m + 1 : ℕ) : Ordinal.{0})) 0 * ((m + 1 : ℕ) : Ordinal)) →
      IsLeast {a : Ordinal.{0} | 0 < a ∧ ∃ b, a < b ∧ IsPrincipal (· + ·) b ∧
          R 1 a (b + a * ((m + 1 : ℕ) : Ordinal))}
        (veblen (ω + ((m + 1 : ℕ) : Ordinal.{0})) 0) := by
  refine ⟨(bridge_arc_omega_add m).1, fun allowed R hR h1 hup => ⟨?_, ?_⟩⟩
  · have ho : (0 : Ordinal.{0}) < ω + ((m + 1 : ℕ) : Ordinal) :=
      omega0_pos.trans_le le_self_add
    obtain ⟨hlt, hP, -⟩ := principal_above_veblen ho
    exact ⟨veblen_pos, _, hlt, hP, hup⟩
  · rintro a ⟨ha, b, hab, hb, h⟩
    exact (bridge_arc_omega_add m).2 allowed R hR h1 a b ha hab hb h

/-- Every additively principal `b > φ(o,0)` is `≥ φ(o,0)·ω`: the witness `b = a·ω` used in
`bridge_omega_add_exact_of_reach` is the least admissible one, so the hypothesised reach is the
weakest of its form. -/
theorem least_principal_le {o : Ordinal.{0}} (ho : 0 < o) {b : Ordinal.{0}}
    (hb : veblen o 0 < b) (hP : IsPrincipal (· + ·) b) : veblen o 0 * ω ≤ b :=
  (principal_above_veblen ho).2.2 b hb hP

end LogicUnity.Lanes.OpusA8

#print axioms LogicUnity.Lanes.OpusA8.omega_opow_veblen_pos
#print axioms LogicUnity.Lanes.OpusA8.principal_above_veblen
#print axioms LogicUnity.Lanes.OpusA8.bridge_omega_add_exact_of_reach
#print axioms LogicUnity.Lanes.OpusA8.least_principal_le
