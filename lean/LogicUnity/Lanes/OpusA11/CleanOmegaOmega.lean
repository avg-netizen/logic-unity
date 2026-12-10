import LogicUnity.Lanes.OpusA11.ReachOmegaOmega
import LogicUnity.Lanes.OpusA9.CleanReach

/-!
# LogicUnity.Lanes.OpusA11.CleanOmegaOmega

Conjecture C-A9-1 ("`Γ₀` is clean: no `x < Γ₀` reaches `Γ₀`") **proved one level down, at
`P = φ(ω^ω, 0)`** (rows `0, 1`, any `allowed`):

* `eps_not_reached` — no `x < Q` reaches an ε-number `Q ≤ φ(ω^ω,0)`;
* `clean_veblen_omega_opow_omega` — `OpusA9.Clean R (φ(ω^ω,0))`, i.e. `φ(ω^ω,0)` is not
  `≤₁`-reached from below;
* `clean_of_eps_le` — `OpusA9.Clean R β` whenever `ω^β` is an ε-number `≤ φ(ω^ω,0)`;
* `reach_bounded_below` — every `x < φ(ω^ω,0)` has all its `≤₁`-targets below `φ(ω^ω,0)`
  (`x ≤₁ c ⇒ c < φ(ω^ω,0)`): the "bounded reach" form of C-A9-1 at this level.
-/

namespace LogicUnity.Lanes.OpusA11

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA LogicUnity.Lanes.OpusA3

variable {allowed : ℕ → Prop} {R : Rows}

/-- `φ(ω^ω, 0)` is an ε-number. -/
theorem omega_opow_veblen_omega_opow_omega :
    ω ^ veblen (ω ^ ω : Ordinal.{0}) 0 = veblen (ω ^ ω) 0 := by
  rw [← veblen_zero_apply]; exact veblen_veblen_of_lt (opow_pos _ omega0_pos) 0

/-- No `x < Q` reaches an ε-number `Q ≤ φ(ω^ω, 0)`. -/
theorem eps_not_reached (hR : presents allowed true R) (h1 : allowed 1) {Q x : Ordinal.{0}}
    (hQ : ω ^ Q = Q) (hQP : Q ≤ veblen (ω ^ ω) 0) (hx : x < Q) : ¬ R 1 x Q := by
  intro h
  rcases eq_or_ne x 0 with rfl | hx0
  · exact not_reach_zero hR h1 hx h
  · have := veblen_omega_opow_omega_le_of_reach_eps hR h1 (pos_iff_ne_zero.2 hx0) hx hQ h
    exact absurd (this.trans_lt (hx.trans_le hQP)) (lt_irrefl _)

/-- **`φ(ω^ω,0)` is clean**: no point below it reaches it (C-A9-1's shape, one level down). -/
theorem clean_veblen_omega_opow_omega (hR : presents allowed true R) (h1 : allowed 1) :
    OpusA9.Clean R (veblen (ω ^ ω) 0) := by
  intro x hx
  rw [omega_opow_veblen_omega_opow_omega] at hx ⊢
  exact eps_not_reached hR h1 omega_opow_veblen_omega_opow_omega le_rfl hx

/-- Every exponent `β` with `ω^β` an ε-number `≤ φ(ω^ω,0)` is clean. -/
theorem clean_of_eps_le (hR : presents allowed true R) (h1 : allowed 1) {β : Ordinal.{0}}
    (hβ : ω ^ (ω ^ β) = ω ^ β) (hβP : ω ^ β ≤ veblen (ω ^ ω) 0) : OpusA9.Clean R β :=
  fun _ hx => eps_not_reached hR h1 hβ hβP hx

/-- **Bounded reach below `φ(ω^ω,0)`**: `x < φ(ω^ω,0)`, `x ≤₁ c` ⇒ `c < φ(ω^ω,0)`. -/
theorem reach_bounded_below (hR : presents allowed true R) (h1 : allowed 1) {x c : Ordinal.{0}}
    (hx : x < veblen (ω ^ ω) 0) (h : R 1 x c) : c < veblen (ω ^ ω) 0 := by
  by_contra hc
  rw [not_lt] at hc
  exact eps_not_reached hR h1 omega_opow_veblen_omega_opow_omega le_rfl hx
    (row1_mono hR h1 h hx.le hc)

end LogicUnity.Lanes.OpusA11

#print axioms LogicUnity.Lanes.OpusA11.omega_opow_veblen_omega_opow_omega
#print axioms LogicUnity.Lanes.OpusA11.eps_not_reached
#print axioms LogicUnity.Lanes.OpusA11.clean_veblen_omega_opow_omega
#print axioms LogicUnity.Lanes.OpusA11.clean_of_eps_le
#print axioms LogicUnity.Lanes.OpusA11.reach_bounded_below
