import LogicUnity.Lanes.OpusA12.TwoLevel

/-!
# OpusA12 / A-n1: the `+` atom of the two-level map

`val a c + val a d = val a e ↔ val Q c + val Q d = val Q e` on `Valid` codes.
Arithmetic only: `b·ω` is additively principal and absorbs everything below it.
-/

namespace LogicUnity.Lanes.OpusA12

open Ordinal Order

theorem base_ge {Q b : Ordinal.{0}} (hQb : Q ≤ b) : Q ≤ b * ω :=
  hQb.trans (Ordinal.le_mul_left b omega0_pos)

/-- small + moved = moved. -/
theorem add_small_moved {Q b x δ : Ordinal.{0}} {p : ℕ} (hb : ω ^ b = b) (hQb : Q ≤ b)
    (hx : x < Q) : x + (b * ω + (b * p + δ)) = b * ω + (b * p + δ) := by
  rw [← add_assoc, (principal_eps_mul_omega hb).add_eq_right (hx.trans_le (base_ge hQb))]

/-- moved + moved lies above every domain point (on either level). -/
theorem moved_add_moved_gt {Q D b δ ε : Ordinal.{0}} {p q : ℕ} (hb : ω ^ b = b)
    (hQb : Q ≤ b) (hDQ : D ≤ Q) (hδ : δ < b)
    {e : Ordinal.{0} ⊕ (ℕ × Ordinal.{0})} {p₀ : ℕ} (he : Valid Q D p₀ e) :
    val b e < (b * ω + (b * p + δ)) + (b * ω + (b * q + ε)) := by
  have hP := principal_eps_mul_omega hb
  have hsum : (b * ω + (b * p + δ)) + (b * ω + (b * q + ε)) = b * ω + b * ω + (b * q + ε) := by
    rw [add_assoc (b * ω) (b * p + δ), ← add_assoc (b * p + δ), hP.add_eq_right (inner_lt hδ),
      ← add_assoc]
  rw [hsum]
  rcases e with z | ⟨r, ζ⟩
  · have hz : z < Q := he
    exact (hz.trans_le (base_ge hQb)).trans_le ((le_self_add).trans le_self_add)
  · have hζ : ζ < b := (he.2.trans_le hDQ).trans_le hQb
    exact ((add_lt_add_iff_left _).2 (inner_lt hζ)).trans_le le_self_add

/-- **N1, `+` atom.** -/
theorem tmap_add_iff {a Q D : Ordinal.{0}} {p₀ : ℕ} (hQ : ω ^ Q = Q) (ha : ω ^ a = a)
    (hQa : Q < a) (hDQ : D ≤ Q)
    {c d e : Ordinal.{0} ⊕ (ℕ × Ordinal.{0})} (hc : Valid Q D p₀ c) (hd : Valid Q D p₀ d)
    (he : Valid Q D p₀ e) :
    val a c + val a d = val a e ↔ val Q c + val Q d = val Q e := by
  have hQP : IsPrincipal (· + ·) Q := by rw [← hQ]; exact isPrincipal_add_omega0_opow _
  rcases c with x | ⟨p, δ⟩ <;> rcases d with y | ⟨q, ε⟩
  · -- small + small
    have hx : x < Q := hc
    have hy : y < Q := hd
    rcases e with z | ⟨r, ζ⟩
    · exact Iff.rfl
    · have hs := hQP hx hy
      constructor
      · intro h
        exact absurd h (ne_of_lt (hs.trans_le ((base_ge hQa.le).trans le_self_add)))
      · intro h
        exact absurd h (ne_of_lt (hs.trans_le ((base_ge le_rfl).trans le_self_add)))
  · -- small + moved
    have hx : x < Q := hc
    change x + (a * ω + (a * q + ε)) = val a e ↔ x + (Q * ω + (Q * q + ε)) = val Q e
    rw [add_small_moved ha hQa.le hx, add_small_moved hQ le_rfl hx]
    exact tmap_eq_iff (d := e) (c := .inr (q, ε)) hQa hDQ hd he
  · -- moved + small
    have hy : y < Q := hd
    have hδ : δ < Q := hc.2.trans_le hDQ
    change a * ω + (a * p + δ) + y = val a e ↔ Q * ω + (Q * p + δ) + y = val Q e
    rw [add_assoc, add_assoc, add_assoc, add_assoc]
    rcases e with z | ⟨r, ζ⟩
    · have hz : z < Q := he
      constructor
      · intro h
        exact absurd h (ne_of_gt ((hz.trans_le (base_ge hQa.le)).trans_le le_self_add))
      · intro h
        exact absurd h (ne_of_gt ((hz.trans_le (base_ge le_rfl)).trans_le le_self_add))
    · have hζ : ζ < Q := he.2.trans_le hDQ
      have hs : δ + y < Q := hQP hδ hy
      change a * ω + (a * p + (δ + y)) = a * ω + (a * r + ζ) ↔
        Q * ω + (Q * p + (δ + y)) = Q * ω + (Q * r + ζ)
      exact moved_eq_iff (hs.trans hQa) (hζ.trans hQa) hs hζ
  · -- moved + moved
    have hδ : δ < Q := hc.2.trans_le hDQ
    have hε : ε < Q := hd.2.trans_le hDQ
    have h1 := moved_add_moved_gt (p := p) (q := q) (ε := ε) ha hQa.le hDQ (hδ.trans hQa) he
    have h2 := moved_add_moved_gt (p := p) (q := q) (ε := ε) hQ le_rfl hDQ hδ he
    exact ⟨fun h => absurd h (ne_of_gt h1), fun h => absurd h (ne_of_gt h2)⟩

end LogicUnity.Lanes.OpusA12

#print axioms LogicUnity.Lanes.OpusA12.base_ge
#print axioms LogicUnity.Lanes.OpusA12.add_small_moved
#print axioms LogicUnity.Lanes.OpusA12.moved_add_moved_gt
#print axioms LogicUnity.Lanes.OpusA12.tmap_add_iff
