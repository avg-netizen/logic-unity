import LogicUnity.Lanes.OpusA10.SmallClean

/-!
# OpusA12 / A-n1: two-level atom preservation (step N1 toward C5)

Points `a·ω + (a·p + δ)` (`p ≤ p₀`, `δ < D`) are moved to `Q·ω + (Q·p + δ)`, points `< Q` fixed.
`c = a·ω` is additively principal (`a` an ε-number), and `η = a·p + δ < c`, so every moved
point with `η > 0` is `c + η` with `0 < η < c`: `OpusA3.not_reach_block` applies at the block
base `c = a·ω` (this is the "not_reach_block-type fact at a·ω + a·p" of N1).
-/

namespace LogicUnity.Lanes.OpusA12

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA LogicUnity.Lanes.OpusA3

variable {allowed : ℕ → Prop} {R : Rows}

/-- Lexicographic comparison of `b·p + δ` for `δ < b`. -/
theorem lex_lt_iff {b δ ε : Ordinal.{0}} {p q : ℕ} (hδ : δ < b) (hε : ε < b) :
    b * p + δ < b * q + ε ↔ p < q ∨ (p = q ∧ δ < ε) := by
  have key : ∀ {p q : ℕ} {δ ε : Ordinal.{0}}, δ < b → p < q → b * p + δ < b * q + ε := by
    intro p q δ ε hδ hpq
    calc b * p + δ < b * p + b := (add_lt_add_iff_left _).2 hδ
      _ = b * ((p + 1 : ℕ) : Ordinal) := by push_cast; rw [mul_add, mul_one]
      _ ≤ b * q := mul_le_mul_right (by exact_mod_cast hpq) _
      _ ≤ b * q + ε := le_self_add
  constructor
  · intro h
    rcases lt_trichotomy p q with hpq | rfl | hpq
    · exact Or.inl hpq
    · exact Or.inr ⟨rfl, (add_lt_add_iff_left _).1 h⟩
    · exact absurd h (not_lt.2 (key hε hpq).le)
  · rintro (hpq | ⟨rfl, h⟩)
    · exact key hδ hpq
    · exact (add_lt_add_iff_left _).2 h

theorem lex_eq_iff {b δ ε : Ordinal.{0}} {p q : ℕ} (hδ : δ < b) (hε : ε < b) :
    b * p + δ = b * q + ε ↔ p = q ∧ δ = ε := by
  constructor
  · intro h
    have h1 : ¬ (p < q ∨ (p = q ∧ δ < ε)) := fun hh =>
      lt_irrefl (b * q + ε) (h ▸ (lex_lt_iff hδ hε).2 hh)
    have h2 : ¬ (q < p ∨ (q = p ∧ ε < δ)) := fun hh =>
      lt_irrefl (b * p + δ) (h ▸ (lex_lt_iff hε hδ).2 hh)
    push Not at h1 h2
    have hpq : p = q := le_antisymm h2.1 h1.1
    subst hpq
    exact ⟨rfl, le_antisymm (h2.2 rfl) (h1.2 rfl)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- The moved points' `<` (hence `≤`, `=`) agree on both levels. -/
theorem moved_lt_iff {a Q δ ε : Ordinal.{0}} {p q : ℕ} (hδa : δ < a) (hεa : ε < a)
    (hδQ : δ < Q) (hεQ : ε < Q) :
    a * ω + (a * p + δ) < a * ω + (a * q + ε) ↔ Q * ω + (Q * p + δ) < Q * ω + (Q * q + ε) := by
  rw [add_lt_add_iff_left, add_lt_add_iff_left, lex_lt_iff hδa hεa, lex_lt_iff hδQ hεQ]

theorem moved_eq_iff {a Q δ ε : Ordinal.{0}} {p q : ℕ} (hδa : δ < a) (hεa : ε < a)
    (hδQ : δ < Q) (hεQ : ε < Q) :
    a * ω + (a * p + δ) = a * ω + (a * q + ε) ↔ Q * ω + (Q * p + δ) = Q * ω + (Q * q + ε) := by
  rw [add_right_inj, add_right_inj, lex_eq_iff hδa hεa, lex_eq_iff hδQ hεQ]

/-- `b·p + δ < b·ω` for `δ < b`. -/
theorem inner_lt {b δ : Ordinal.{0}} {p : ℕ} (hδ : δ < b) : b * p + δ < b * ω := by
  calc b * p + δ < b * p + b := (add_lt_add_iff_left _).2 hδ
    _ = b * ((p + 1 : ℕ) : Ordinal) := by push_cast; rw [mul_add, mul_one]
    _ < b * ω := mul_lt_mul_of_pos_left (natCast_lt_omega0 _) ((show (0:Ordinal.{0}) ≤ δ from zero_le).trans_lt hδ)

theorem eps_mul_omega {a : Ordinal.{0}} (ha : ω ^ a = a) : a * ω = ω ^ (a + 1) := by
  rw [opow_add, opow_one, ha]

theorem principal_eps_mul_omega {a : Ordinal.{0}} (ha : ω ^ a = a) :
    IsPrincipal (· + ·) (a * ω) := by
  rw [eps_mul_omega ha]; exact isPrincipal_add_omega0_opow _

/-- `φ(ω·2,0)` is an ε-number. -/
theorem veblen_omega_two_fix : ω ^ veblen (ω * 2) (0 : Ordinal.{0}) = veblen (ω * 2) 0 := by
  have h := veblen_veblen_of_lt (o₁ := (0 : Ordinal.{0})) (o₂ := ω * 2) (a := 0)
    (mul_pos omega0_pos zero_lt_two)
  rwa [veblen_zero] at h

/-- Moved points stay below `φ(ω·2,0)`. -/
theorem moved_lt_V {a δ : Ordinal.{0}} {p : ℕ} (ha : ω ^ a = a) (hV : a < veblen (ω * 2) 0)
    (hδ : δ < a) : a * ω + (a * p + δ) < veblen (ω * 2) 0 := by
  have hVP : IsPrincipal (· + ·) (veblen (ω * 2) (0 : Ordinal.{0})) := by
    rw [← veblen_omega_two_fix]; exact isPrincipal_add_omega0_opow _
  have h1 : (1 : Ordinal.{0}) < veblen (ω * 2) 0 :=
    lt_of_le_of_lt (one_le_iff_pos.2 ((show (0:Ordinal.{0}) ≤ δ from zero_le).trans_lt hδ)) hV
  have hc : a * ω < veblen (ω * 2) 0 := by
    rw [eps_mul_omega ha, ← veblen_omega_two_fix]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 (hVP hV h1)
  exact hVP hc ((inner_lt hδ).trans hc)

/-- **Small vs moved** (both levels): no `x < Q` reaches a moved point or its image. -/
theorem small_not_reach_moved (hR : presents allowed true R) (h1 : allowed 1)
    {a Q x δ : Ordinal.{0}} {p : ℕ} (hQ : ω ^ Q = Q) (ha : ω ^ a = a) (hQa : Q < a)
    (hV : a < veblen (ω * 2) 0) (hδQ : δ < Q) (hx : x < Q) :
    ¬ R 1 x (a * ω + (a * p + δ)) ∧ ¬ R 1 x (Q * ω + (Q * p + δ)) := by
  have hQpos : 0 < Q := (show (0:Ordinal.{0}) ≤ δ from zero_le).trans_lt hδQ
  have hQω : Q ≤ Q * ω := Ordinal.le_mul_left Q omega0_pos
  refine ⟨small_not_reach_ge' hR h1 hQ ?_ (moved_lt_V ha hV (hδQ.trans hQa)) hx,
    small_not_reach_ge' hR h1 hQ ?_ (moved_lt_V hQ (hQa.trans hV) hδQ) hx⟩
  · exact (hQa.le.trans (Ordinal.le_mul_left a omega0_pos)).trans le_self_add
  · exact hQω.trans le_self_add
where
  small_not_reach_ge' (hR : presents allowed true R) (h1 : allowed 1) {Q a x : Ordinal.{0}}
      (hQ : ω ^ Q = Q) (hQa : Q ≤ a) (ha : a < veblen (ω * 2) 0) (hx : x < Q) : ¬ R 1 x a :=
    OpusA10.small_not_reach_ge hR h1 hQ hQa ha hx

/-- **Moved vs small** (both levels): a moved point reaches nothing below `Q`. -/
theorem moved_not_reach_small (hR : presents allowed true R) (h1 : allowed 1)
    {a Q y δ : Ordinal.{0}} {p : ℕ} (hQa : Q < a) (hy : y < Q) :
    ¬ R 1 (a * ω + (a * p + δ)) y ∧ ¬ R 1 (Q * ω + (Q * p + δ)) y := by
  have hQpos : 0 < Q := (show (0:Ordinal.{0}) ≤ y from zero_le).trans_lt hy
  constructor
  · intro h
    have := (row_le hR one_pos h1 h).trans_lt (hy.trans hQa)
    exact absurd ((Ordinal.le_mul_left a omega0_pos).trans le_self_add) (not_le.2 this)
  · intro h
    have := (row_le hR one_pos h1 h).trans_lt hy
    exact absurd ((Ordinal.le_mul_left Q omega0_pos).trans le_self_add) (not_le.2 this)

/-- **Moved vs moved**: the row-1 content. With base reaches `hA`, `hB` at the two block
bases `a·ω`, `Q·ω`, row 1 between moved points is preserved. All cases with `(p,δ) ≠ (0,0)`
are refuted on both sides by `not_reach_block` at the principal base `a·ω` / `Q·ω`. -/
theorem moved_row_iff (hR : presents allowed true R) (h1 : allowed 1)
    {a Q D δ ε : Ordinal.{0}} {p q p₀ : ℕ} (hQ : ω ^ Q = Q) (ha : ω ^ a = a) (hQa : Q < a)
    (hDQ : D ≤ Q) (hp : p ≤ p₀) (hq : q ≤ p₀) (hδ : δ < D) (hε : ε < D)
    (hA : ∀ q ≤ p₀, ∀ ε < D, R 1 (a * ω) (a * ω + (a * q + ε)))
    (hB : ∀ q ≤ p₀, ∀ ε < D, R 1 (Q * ω) (Q * ω + (Q * q + ε))) :
    R 1 (a * ω + (a * p + δ)) (a * ω + (a * q + ε)) ↔
      R 1 (Q * ω + (Q * p + δ)) (Q * ω + (Q * q + ε)) := by
  have hδQ : δ < Q := hδ.trans_le hDQ
  have hεQ : ε < Q := hε.trans_le hDQ
  have hδa : δ < a := hδQ.trans hQa
  have hεa : ε < a := hεQ.trans hQa
  by_cases h0 : p = 0 ∧ δ = 0
  · obtain ⟨rfl, rfl⟩ := h0
    simp only [Nat.cast_zero, mul_zero, add_zero]
    exact ⟨fun _ => hB q hq ε hε, fun _ => hA q hq ε hε⟩
  · have hpos : ∀ {b : Ordinal.{0}}, δ < b → 0 < b * p + δ := by
      intro b hb
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · have : δ ≠ 0 := fun h => h0 ⟨rfl, h⟩
        simpa using pos_iff_ne_zero.2 this
      · have hb0 : 0 < b := (show (0:Ordinal.{0}) ≤ δ from zero_le).trans_lt hb
        exact (mul_pos hb0 (by exact_mod_cast hp0)).trans_le le_self_add
    rcases lt_trichotomy (a * p + δ) (a * q + ε) with hlt | heq | hgt
    · have hlt' : Q * p + δ < Q * q + ε :=
        (lex_lt_iff hδQ hεQ).2 ((lex_lt_iff hδa hεa).1 hlt)
      constructor
      · intro h
        exact (not_reach_block hR h1 (principal_eps_mul_omega ha) (hpos hδa) (inner_lt hδa)
          ((add_lt_add_iff_left _).2 hlt) h).elim
      · intro h
        exact (not_reach_block hR h1 (principal_eps_mul_omega hQ) (hpos hδQ) (inner_lt hδQ)
          ((add_lt_add_iff_left _).2 hlt') h).elim
    · obtain ⟨rfl, rfl⟩ := (lex_eq_iff hδa hεa).1 heq
      exact ⟨fun _ => row_refl hR one_pos h1 _, fun _ => row_refl hR one_pos h1 _⟩
    · have hgt' : Q * q + ε < Q * p + δ :=
        (lex_lt_iff hεQ hδQ).2 ((lex_lt_iff hεa hδa).1 hgt)
      constructor
      · intro h
        exact absurd (row_le hR one_pos h1 h) (not_le.2 ((add_lt_add_iff_left _).2 hgt))
      · intro h
        exact absurd (row_le hR one_pos h1 h) (not_le.2 ((add_lt_add_iff_left _).2 hgt'))

/-- Code of a domain point: small `x`, or moved `(p, δ)` standing for `b·ω + (b·p + δ)`. -/
def val (b : Ordinal.{0}) : Ordinal.{0} ⊕ (ℕ × Ordinal.{0}) → Ordinal.{0}
  | .inl x => x
  | .inr (p, δ) => b * ω + (b * p + δ)

/-- `TDom a Q p₀ D` of A-c5/N1, on codes. -/
def Valid (Q D : Ordinal.{0}) (p₀ : ℕ) : Ordinal.{0} ⊕ (ℕ × Ordinal.{0}) → Prop
  | .inl x => x < Q
  | .inr (p, δ) => p ≤ p₀ ∧ δ < D

/-- **N1, row 1**: the two-level map `a·ω + a·p + δ ↦ Q·ω + Q·p + δ` (identity below `Q`)
preserves row-1 atoms on the domain, for ε-numbers `Q < a < φ(ω·2,0)`, `D ≤ Q`, given the
base reaches at the two block bases. -/
theorem tmap_row_iff (hR : presents allowed true R) (h1 : allowed 1)
    {a Q D : Ordinal.{0}} {p₀ : ℕ} (hQ : ω ^ Q = Q) (ha : ω ^ a = a) (hQa : Q < a)
    (hV : a < veblen (ω * 2) 0) (hDQ : D ≤ Q)
    (hA : ∀ q ≤ p₀, ∀ ε < D, R 1 (a * ω) (a * ω + (a * q + ε)))
    (hB : ∀ q ≤ p₀, ∀ ε < D, R 1 (Q * ω) (Q * ω + (Q * q + ε)))
    {c d : Ordinal.{0} ⊕ (ℕ × Ordinal.{0})} (hc : Valid Q D p₀ c) (hd : Valid Q D p₀ d) :
    R 1 (val a c) (val a d) ↔ R 1 (val Q c) (val Q d) := by
  rcases c with x | ⟨p, δ⟩ <;> rcases d with y | ⟨q, ε⟩
  · exact Iff.rfl
  · have h := small_not_reach_moved (p := q) hR h1 hQ ha hQa hV (hd.2.trans_le hDQ) hc
    exact ⟨fun h' => (h.1 h').elim, fun h' => (h.2 h').elim⟩
  · have h := moved_not_reach_small (p := p) (δ := δ) hR h1 hQa hd
    exact ⟨fun h' => (h.1 h').elim, fun h' => (h.2 h').elim⟩
  · exact moved_row_iff hR h1 hQ ha hQa hDQ hc.1 hd.1 hc.2 hd.2 hA hB

/-- The two-level map preserves `<` on the domain. -/
theorem tmap_lt_iff {a Q D : Ordinal.{0}} {p₀ : ℕ} (hQa : Q < a) (hDQ : D ≤ Q)
    {c d : Ordinal.{0} ⊕ (ℕ × Ordinal.{0})} (hc : Valid Q D p₀ c) (hd : Valid Q D p₀ d) :
    val a c < val a d ↔ val Q c < val Q d := by
  rcases c with x | ⟨p, δ⟩ <;> rcases d with y | ⟨q, ε⟩
  · exact Iff.rfl
  · have hc' : x < Q := hc
    exact ⟨fun _ => hc'.trans_le ((Ordinal.le_mul_left Q omega0_pos).trans le_self_add),
      fun _ => (hc'.trans hQa).trans_le ((Ordinal.le_mul_left a omega0_pos).trans le_self_add)⟩
  · have hd' : y < Q := hd
    exact ⟨fun h => absurd ((hd'.trans hQa).trans_le
        ((Ordinal.le_mul_left a omega0_pos).trans le_self_add)) (not_lt.2 h.le),
      fun h => absurd (hd'.trans_le ((Ordinal.le_mul_left Q omega0_pos).trans le_self_add))
        (not_lt.2 h.le)⟩
  · have hδ := hc.2.trans_le hDQ; have hε := hd.2.trans_le hDQ
    exact moved_lt_iff (hδ.trans hQa) (hε.trans hQa) hδ hε

/-- The two-level map preserves `=` and `≤` on the domain. -/
theorem tmap_le_iff {a Q D : Ordinal.{0}} {p₀ : ℕ} (hQa : Q < a) (hDQ : D ≤ Q)
    {c d : Ordinal.{0} ⊕ (ℕ × Ordinal.{0})} (hc : Valid Q D p₀ c) (hd : Valid Q D p₀ d) :
    val a c ≤ val a d ↔ val Q c ≤ val Q d := by
  rw [← not_lt, ← not_lt, tmap_lt_iff hQa hDQ hd hc]

theorem tmap_eq_iff {a Q D : Ordinal.{0}} {p₀ : ℕ} (hQa : Q < a) (hDQ : D ≤ Q)
    {c d : Ordinal.{0} ⊕ (ℕ × Ordinal.{0})} (hc : Valid Q D p₀ c) (hd : Valid Q D p₀ d) :
    val a c = val a d ↔ val Q c = val Q d := by
  rw [le_antisymm_iff, le_antisymm_iff, tmap_le_iff hQa hDQ hc hd, tmap_le_iff hQa hDQ hd hc]

end LogicUnity.Lanes.OpusA12

#print axioms LogicUnity.Lanes.OpusA12.lex_lt_iff
#print axioms LogicUnity.Lanes.OpusA12.lex_eq_iff
#print axioms LogicUnity.Lanes.OpusA12.moved_lt_iff
#print axioms LogicUnity.Lanes.OpusA12.moved_eq_iff
#print axioms LogicUnity.Lanes.OpusA12.veblen_omega_two_fix
#print axioms LogicUnity.Lanes.OpusA12.moved_lt_V
#print axioms LogicUnity.Lanes.OpusA12.small_not_reach_moved
#print axioms LogicUnity.Lanes.OpusA12.moved_not_reach_small
#print axioms LogicUnity.Lanes.OpusA12.moved_row_iff
#print axioms LogicUnity.Lanes.OpusA12.tmap_row_iff
#print axioms LogicUnity.Lanes.OpusA12.tmap_lt_iff
#print axioms LogicUnity.Lanes.OpusA12.tmap_le_iff
#print axioms LogicUnity.Lanes.OpusA12.tmap_eq_iff
