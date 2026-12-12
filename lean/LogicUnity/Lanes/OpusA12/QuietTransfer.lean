import LogicUnity.Lanes.OpusA3.UpperBlock
import Proofs.Dec8.IV6PolynomialBoundary

/-! The two-level order and addition calculation is recovered from
Unity main commit 7393e452. In the exact additive order-one structure
the moved block has no proper row-one edges, including at its base.
Hence the old positive-base premises can be eliminated by rigidity. -/
namespace LogicUnity.Lanes.OpusA12
open OriginalProblems.Patterns Ordinal Order Proofs.N61 Proofs.Dec8
open LogicUnity.Lanes.OpusA LogicUnity.Lanes.OpusA3
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {R : Rows}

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

/-- Code of a domain point: small `x`, or moved `(p, δ)` standing for `b·ω + (b·p + δ)`. -/
def val (b : Ordinal.{0}) : Ordinal.{0} ⊕ (ℕ × Ordinal.{0}) → Ordinal.{0}
  | .inl x => x
  | .inr (p, δ) => b * ω + (b * p + δ)

/-- `TDom a Q p₀ D` of A-c5/N1, on codes. -/
def Valid (Q D : Ordinal.{0}) (p₀ : ℕ) : Ordinal.{0} ⊕ (ℕ × Ordinal.{0}) → Prop
  | .inl x => x < Q
  | .inr (p, δ) => p ≤ p₀ ∧ δ < D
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

/-- No smaller point reaches this cut in the actual first row. -/
def Quiet (R : Rows) (Q : O) : Prop := ∀ x<Q, ¬ R 1 x Q

theorem first_epsilon_quiet (hR : presents (·≤1) true R) : Quiet R (ε_ 0) := by
  intro x hx edge
  by_cases xp : 0<x
  · have e : (ω:O)^(ε_ 0)=ε_ 0 := omega0_opow_epsilon _
    have P : IsPrincipal (·+·) (ε_ 0 : O) := e ▸ isPrincipal_add_omega0_opow _
    exact hx.not_ge (epsilon_zero_le_of_reach_double hR le_rfl xp
      (rowOne_between hR le_rfl le_self_add (P hx hx).le edge))
  · have eq : x=0 := le_antisymm (le_of_not_gt xp) zero_le
    subst x
    exact zero_row_strict_impossible hR Nat.one_pos le_rfl hx edge

private theorem omega_double_le_poly : (ω:O)+ω≤polyBoundary := by
  calc
    (ω:O)+ω = ω*(2:O) := by rw [←one_add_one_eq_two,mul_add_one,mul_one]
    _ ≤ ω*ω := mul_le_mul_right (natCast_lt_omega0 2).le _
    _ = ω^(2:O) := by rw [←one_add_one_eq_two,opow_add_one,opow_one]
    _ ≤ polyBoundary := opow_le_opow_right omega0_pos (natCast_lt_omega0 2).le

/-- The entire moved band is a strict interior of the polynomial
interval, even at its nominal lower endpoint b*omega. -/
theorem moved_rigid (hR : presents (·≤1) true R) {b δ z : O} {p : ℕ}
    (hb : (ω:O)^b=b) (d : δ<b) :
    R 1 (b*ω+(b*p+δ)) z ↔ z=b*ω+(b*p+δ) := by
  let x := b*ω+(b*p+δ)
  have xlo : b<x := by
    have low := (isNormal_mul_right (epsilon_pos hb)).strictMono one_lt_omega0
    exact (by simpa only [mul_one] using low : b<b*ω).trans_le le_self_add
  have xhi : x<b*polyBoundary := by
    calc
      x < b*ω+b*ω := (add_lt_add_iff_left _).2 (inner_lt d)
      _ = b*(ω+ω) := (mul_add _ _ _).symm
      _ ≤ b*polyBoundary := mul_le_mul_right omega_double_le_poly _
  constructor
  · intro arc
    have le := presented_row_le hR le_rfl arc
    rcases le.eq_or_lt with eq | lt
    · exact eq.symm
    exact (rowOne_poly_interior_rigid hR hb xlo xhi
      (rowOne_between hR le_rfl (le_succ _) (Order.succ_le_of_lt lt) arc)).elim
  · rintro rfl
    exact row_reflexive hR Nat.one_pos le_rfl _

theorem tmap_row_rigid (hR : presents (·≤1) true R)
    {a Q D : O} {p₀ : ℕ} (hQ : (ω:O)^Q=Q) (ha : (ω:O)^a=a) (hQa : Q<a)
    (hDQ : D≤Q) (closed : Quiet R Q)
    {c d : O ⊕ (ℕ × O)} (hc : Valid Q D p₀ c) (hd : Valid Q D p₀ d) :
    R 1 (val a c) (val a d) ↔ R 1 (val Q c) (val Q d) := by
  rcases c with x | ⟨p,δ⟩ <;> rcases d with y | ⟨q,ε⟩
  · exact Iff.rfl
  · have no (b : O) (qb : Q≤b) : ¬ R 1 x (val b (.inr (q,ε))) :=
      fun r => closed x hc (rowOne_between hR le_rfl hc.le (base_ge qb |>.trans le_self_add) r)
    exact ⟨fun r => (no a hQa.le r).elim,fun r => (no Q le_rfl r).elim⟩
  · have no (b : O) (qb : Q≤b) : ¬ R 1 (val b (.inr (p,δ))) y :=
      fun r => (hd.trans_le ((base_ge qb).trans le_self_add)).not_ge (presented_row_le hR le_rfl r)
    exact ⟨fun r => (no a hQa.le r).elim,fun r => (no Q le_rfl r).elim⟩
  · have ld := hc.2.trans_le hDQ
    change R 1 (a*ω+(a*p+δ)) (val a (.inr (q,ε))) ↔
      R 1 (Q*ω+(Q*p+δ)) (val Q (.inr (q,ε)))
    rw [moved_rigid hR ha (ld.trans hQa),moved_rigid hR hQ ld]
    exact tmap_eq_iff hQa hDQ hd hc

/-- The recovered transfer works without the old pair of positive
reach assumptions or a Veblen ceiling bound. -/
theorem tmap_eval_quiet (hR : presents (·≤1) true R)
    {a Q D : O} {p₀ : ℕ} (hQ : (ω:O)^Q=Q) (ha : (ω:O)^a=a) (hQa : Q<a)
    (hDQ : D≤Q) (quiet : Quiet R Q)
    {m : ℕ} {κ : ℕ → O ⊕ (ℕ × O)} (ok : ∀ i<m, Valid Q D p₀ (κ i)) :
    ∀ p : Matrix, p.inScope m →
      (p.eval R (·≤1) true (fun i => val a (κ i)) ↔
        p.eval R (·≤1) true (fun i => val Q (κ i))) :=
  eval_transfer
    (fun k i j hi hj => and_congr_right fun hk => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
      · rw [hR.1,hR.1]
        exact tmap_le_iff hQa hDQ (ok i hi) (ok j hj)
      · exact tmap_row_rigid hR hQ ha hQa hDQ quiet (ok i hi) (ok j hj))
    (fun i j hi hj => tmap_eq_iff hQa hDQ (ok i hi) (ok j hj))
    (fun i j hi hj => tmap_le_iff hQa hDQ (ok i hi) (ok j hj))
    (fun i j l hi hj hl => tmap_add_iff hQ ha hQa hDQ (ok i hi) (ok j hj) (ok l hl))

theorem moved_base_no_arc {b δ : O} {p : ℕ} (hR : presents (·≤1) true R)
    (hb : (ω:O)^b=b) (pos : 0 < b*p+δ) :
    ¬ R 1 (b*ω) (b*ω+(b*p+δ)) := by
  intro arc
  have h : R 1 (b*ω+(b*(0:ℕ)+0)) (b*ω+(b*p+δ)) := by simpa using arc
  have eq := (moved_rigid hR hb (p:=0) (epsilon_pos hb)).1 h
  have lt := lt_add_of_pos_right (b*ω) pos
  exact lt.ne' (by simpa using eq)

theorem tmap_eval_first_epsilon (hR : presents (·≤1) true R)
    {a D : O} {p₀ : ℕ} (ha : (ω:O)^a=a) (ha₀ : ε_ 0<a)
    (hD : D≤ε_ 0)
    {m : ℕ} {κ : ℕ → O ⊕ (ℕ × O)} (ok : ∀ i<m, Valid (ε_ 0) D p₀ (κ i)) :
    ∀ p : Matrix, p.inScope m →
      (p.eval R (·≤1) true (fun i => val a (κ i)) ↔
        p.eval R (·≤1) true (fun i => val (ε_ 0) (κ i))) :=
  tmap_eval_quiet hR (omega0_opow_epsilon _) ha ha₀ hD (first_epsilon_quiet hR) ok

end LogicUnity.Lanes.OpusA12
