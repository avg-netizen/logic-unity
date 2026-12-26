import LogicUnity.CrossRepo.RoadFoothillsTower

/-!
# A finite check decides the sentences of depth `n` in `(ε₀, <, ≤₁)`

A foothill (region U, lane F, 26 December 2026). Order 1 only, over the order alone; nothing on orders 2 and 3, on labelled patterns, or
on the systems E and I.

`mt n a` is the type of depth `n` of `M a` (the points strictly between `0` and `ω ^ a`), `at' n x` that of `A x` (the reach of a point `θ + ω ^ x`).
Both lie in the finite monoid `Cl n`. The finite data at `c` are `p = mt n c`, the set `N0` of the `at' n x` with `x < ω ^ c`, and the set `Q0` of those
with `c ≤ x < ω ^ c`. `Q` is the closure of `Q0` under `s ↦ p * rtC s * u` for `u` in `N0` or `Q`. The check `Cert n c` is: `w (p * rtC s) = p` for all `s` in `Q`.

* `cert_iff`: the check succeeds at `c < ε₀` exactly if `mt n a = mt n c` for all `a` with `c ≤ a ≤ ε₀`.
* `Q_eq`: then `Q` is exactly the set of the types of `A x` for `c ≤ x < ε₀`.
* `not_cert_zero`: at `0` the check fails for every depth `≥ 1`, so it is no empty condition.
* `certificate`: the check succeeds at some step of the tower `0, 1, ω, ω ^ ω, …`, and wherever it succeeds, a sentence of depth `≤ n` is true in
  `(ε₀, <, ≤₁)` iff it is true at the next step of the tower.

Not in Lean: that the operations of `Cl n` and the finite data at each step of the tower can be computed.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsCertificate
open Ordinal hiding add
open Set RoadFoothillsRule RoadFoothillsTypes RoadFoothillsTower RoadFoothillBase.Jump

/-- "One new point that reaches all", on types. -/
def rtC (n : ℕ) : Cl.{1} n → Cl.{1} n := Quotient.map (sa := setoid n) (sb := setoid n) rt fun _ _ h => same_rt h

noncomputable def mt (n : ℕ) (a : O) : Cl.{1} n := cl n (M a)
noncomputable def at' (n : ℕ) (x : O) : Cl.{1} n := cl n (A x)

theorem cl_β (n : ℕ) (c : O) : cl n (β c) = mt n c * rtC n (at' n c) := rfl

/-- The closure of `Q0` under `s ↦ p * rtC s * u`, `u` in `N0` or in the closure. -/
inductive Clo {n : ℕ} (p : Cl.{1} n) (N0 Q0 : Set (Cl.{1} n)) : Cl.{1} n → Prop
  | base {s} (h : s ∈ Q0) : Clo p N0 Q0 s
  | old {s u} (h : Clo p N0 Q0 s) (k : u ∈ N0) : Clo p N0 Q0 (p * rtC n s * u)
  | new {s u} (h : Clo p N0 Q0 s) (k : Clo p N0 Q0 u) : Clo p N0 Q0 (p * rtC n s * u)

/-- The check, for any finite data. -/
def Check {n : ℕ} (p : Cl.{1} n) (N0 Q0 : Set (Cl.{1} n)) : Prop := ∀ s, Clo p N0 Q0 s → w n (p * rtC n s) = p

def N0 (n : ℕ) (c : O) : Set (Cl.{1} n) := at' n '' Iio (ω ^ c)
def Q0 (n : ℕ) (c : O) : Set (Cl.{1} n) := at' n '' Ico c (ω ^ c)
def Cert (n : ℕ) (c : O) : Prop := Check (mt n c) (N0 n c) (Q0 n c)

/-! ### The recursion, on types -/

theorem mt_succ (n : ℕ) {c : O} (hc : c < ε₀) : mt n (c + 1) = w n (mt n c * rtC n (at' n c)) := Iso.cl (iso_succ hc).some

theorem at_add (n : ℕ) {l a : O} (h : a < ω ^ (l + 1)) (hε : ω ^ l + a < ε₀) : at' n (ω ^ l + a) = mt n l * rtC n (at' n l) * at' n a :=
  Iso.cl (iso_A h hε).some

theorem mt_lim (n : ℕ) {a d : O} (ha : a ≤ ε₀) (hd : d < a) (hl : ∀ c < a, c + 1 < a) :
    ∃ c, d ≤ c ∧ c < a ∧ mt n a = w n (mt n c * rtC n (at' n c)) := by
  have h0 : 0 < a := bot_le.trans_lt hd
  obtain ⟨f, hf⟩ : ∃ f : Cl.{1} n, ∀ b < a, ∃ c, b ≤ c ∧ c < a ∧ cl n (β c) = f := by
    by_contra k
    push Not at k
    choose b hb1 hb2 using k
    cases nonempty_fintype (Cl.{1} n)
    obtain ⟨g, -, hg⟩ := Finset.univ.exists_max_image b ⟨cl n nil, Finset.mem_univ _⟩
    exact hb2 (cl n (β (b g))) (b g) (hg _ (Finset.mem_univ _)) (hb1 g) rfl
  obtain ⟨g, g1, g2⟩ := seq ha h0
  choose c c1 c2 c3 using fun i => hf (max d (g i)) (max_lt hd (g1 i))
  obtain ⟨i⟩ := iso_lim ha hl h0 c2 fun b hb => by
    obtain ⟨i, hi⟩ := g2 b hb; exact ⟨i, hi.trans ((le_max_right _ _).trans (c1 i))⟩
  refine ⟨c 0, (le_max_left _ _).trans (c1 0), c2 0, (Iso.cl i).trans ?_⟩
  exact cl_eq.2 (same_gsum (fun i => lt_irrefl i) fun j => cl_eq.1 ((c3 j).trans (c3 0).symm))

/-- The first step of the normal form. -/
theorem split {x : O} (hx : x < ε₀) (x0 : x ≠ 0) : ∃ l a, l < x ∧ a < x ∧ x = ω ^ l + a ∧ a < ω ^ (l + 1) ∧ log ω x = l := by
  obtain ⟨l, a, l1, l2, e, -, hl⟩ := dec hx x0
  exact ⟨l, a, l1, l2, e, l2.trans (by rw [← hl]; exact lt_opow_succ_log_self one_lt_omega0 x), hl⟩

theorem succ_eps {c : O} (hc : c < ε₀) : c + 1 < ε₀ := by
  have h1 : (1 : O) < ω ^ (ε₀ : O) := by simpa using pow_lt (epsilon_pos 0)
  have := add_pow (c := ε₀) (a := c) (b := 1) (by rwa [omega0_opow_epsilon]) h1
  rwa [omega0_opow_epsilon] at this

/-! ### Direction one: the check is enough -/

theorem sound {n : ℕ} {c : O} (H : Cert n c) (x : O) (cx : c ≤ x) :
    (x ≤ ε₀ → mt n x = mt n c) ∧ (x < ε₀ → Clo (mt n c) (N0 n c) (Q0 n c) (at' n x)) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases cx.eq_or_lt with rfl | cx'
      · rfl
      have step : ∀ d, c ≤ d → d < x → w n (mt n d * rtC n (at' n d)) = mt n c := fun d h1 h2 => by
        have := ih d h2 h1
        rw [this.1 (h2.le.trans hx)]; exact H _ (this.2 (h2.trans_le hx))
      by_cases hl : ∀ d < x, d + 1 < x
      · obtain ⟨d, d1, d2, d3⟩ := mt_lim n hx cx' hl
        rw [d3]; exact step d d1 d2
      · push Not at hl
        obtain ⟨d, d1, d2⟩ := hl
        have e : x = d + 1 := le_antisymm d2 (Order.add_one_le_of_lt d1)
        subst e
        rw [mt_succ n (d1.trans_le hx)]; exact step d (Order.lt_add_one_iff.1 cx') d1
    · rcases lt_or_ge x (ω ^ c) with h | h
      · exact .base ⟨x, ⟨cx, h⟩, rfl⟩
      have x0 : x ≠ 0 := ((opow_pos c omega0_pos).trans_le h).ne'
      obtain ⟨l, a, l1, l2, e, h1, hl⟩ := split hx x0
      have cl : c ≤ l := by rw [← hl]; exact (opow_le_iff_le_log one_lt_omega0 x0).1 h
      have e1 : at' n x = mt n c * rtC n (at' n l) * at' n a := by
        conv_lhs => rw [e]
        rw [at_add n h1 (by rwa [← e]), (ih l l1 cl).1 (l1.trans hx).le]
      rw [e1]
      rcases lt_or_ge a c with k | k
      · exact .old ((ih l l1 cl).2 (l1.trans hx)) ⟨a, k.trans_le (right_le_opow c one_lt_omega0), rfl⟩
      · exact .new ((ih l l1 cl).2 (l1.trans hx)) ((ih a l2 k).2 (l2.trans hx))

/-! ### Direction two: the check succeeds as soon as the types are constant -/

theorem complete_aux {n : ℕ} {c : O} (hc : c < ε₀) (H : ∀ a, c ≤ a → a ≤ ε₀ → mt n a = mt n c) {s : Cl.{1} n}
    (h : Clo (mt n c) (N0 n c) (Q0 n c) s) : ∃ x, c ≤ x ∧ x < ε₀ ∧ at' n x = s := by
  have key : ∀ δ, c ≤ δ → δ < ε₀ → ∀ ε < (ε₀ : O), ∃ x, c ≤ x ∧ x < ε₀ ∧ at' n x = mt n c * rtC n (at' n δ) * at' n ε := by
    intro δ h1 h2 ε h3
    rcases lt_or_ge ε (ω ^ (δ + 1)) with k | k
    · have lt : ω ^ δ + ε < ε₀ := by
        have := add_pow (c := ε₀) (a := ω ^ δ) (b := ε) (pow_lt h2) (by rwa [omega0_opow_epsilon])
        rwa [omega0_opow_epsilon] at this
      refine ⟨ω ^ δ + ε, h1.trans ((right_le_opow δ one_lt_omega0).trans le_self_add), lt, ?_⟩
      rw [at_add n k lt, H δ h1 h2.le]
    · have x0 : ε ≠ 0 := ((opow_pos _ omega0_pos).trans_le k).ne'
      obtain ⟨l, a, l1, -, e, h4, hl⟩ := split h3 x0
      have dl : δ + 1 ≤ l := by rw [← hl]; exact (opow_le_iff_le_log one_lt_omega0 x0).1 k
      have cl : c ≤ l := h1.trans (le_self_add.trans dl)
      refine ⟨ε, cl.trans l1.le, h3, ?_⟩
      have e1 : at' n ε = mt n c * (rtC n (at' n l) * at' n a) := by
        conv_lhs => rw [e]
        rw [at_add n h4 (by rwa [← e]), H l cl (l1.trans h3).le, mul_assoc]
      have e2 : mt n c = w n (mt n c * rtC n (at' n δ)) := by
        have := mt_succ n h2
        rwa [H (δ + 1) (h1.trans le_self_add) (succ_eps h2).le, H δ h1 h2.le] at this
      have e3 : mt n c * rtC n (at' n δ) * mt n c = mt n c := by
        have := w_mul n (mt n c * rtC n (at' n δ)) 1
        rw [mul_one, one_mul, ← e2] at this
        exact this.symm
      rw [e1, ← mul_assoc (mt n c * rtC n (at' n δ)), e3]
  induction h with
  | base h => obtain ⟨x, hx, rfl⟩ := h; exact ⟨x, hx.1, pow_eps hc |>.trans' hx.2, rfl⟩
  | old _ k ih =>
    obtain ⟨δ, h1, h2, rfl⟩ := ih; obtain ⟨ε, h3, rfl⟩ := k
    exact key δ h1 h2 ε (lt_trans h3 (pow_eps hc))
  | new _ _ ih1 ih2 =>
    obtain ⟨δ, h1, h2, rfl⟩ := ih1; obtain ⟨ε, -, h3, rfl⟩ := ih2
    exact key δ h1 h2 ε h3

/-- **The check succeeds at `c` exactly if nothing changes after `c`.** -/
theorem cert_iff {n : ℕ} {c : O} (hc : c < ε₀) : Cert n c ↔ ∀ a, c ≤ a → a ≤ ε₀ → mt n a = mt n c := by
  refine ⟨fun H a h1 h2 => (sound H a h1).1 h2, fun H s hs => ?_⟩
  obtain ⟨x, h1, h2, rfl⟩ := complete_aux hc H hs
  have := mt_succ n h2
  rwa [H (x + 1) (h1.trans le_self_add) (succ_eps h2).le, H x h1 h2.le, eq_comm] at this

/-- After a successful check the closure is exactly the set of the later types of reaches. -/
theorem Q_eq {n : ℕ} {c : O} (hc : c < ε₀) (H : Cert n c) :
    {s | Clo (mt n c) (N0 n c) (Q0 n c) s} = at' n '' Ico c ε₀ := by
  ext s; constructor
  · intro h; obtain ⟨x, h1, h2, h3⟩ := complete_aux hc ((cert_iff hc).1 H) h; exact ⟨x, ⟨h1, h2⟩, h3⟩
  · rintro ⟨x, h, rfl⟩; exact (sound H x h.1).2 h.2

/-- The check can fail: at `0` it does, for every depth `≥ 1`. -/
theorem not_cert_zero (n : ℕ) : ¬ Cert (n + 1) 0 := fun H => by
  have e : Same (n + 1) (M ε₀) (M 0) := cl_eq.1 ((cert_iff (epsilon_pos 0)).1 H ε₀ bot_le le_rfl)
  have one : (1 : O) < ω ^ (ε₀ : O) := by simpa using pow_lt (epsilon_pos 0)
  obtain ⟨⟨b, b1, b2⟩, -⟩ := e.1 ⟨1, zero_lt_one, one⟩
  rw [opow_zero] at b2
  exact absurd (Order.one_le_iff_pos.2 b1) (not_le.2 b2)

/-! ### The tower, and the sentences -/

/-- `0, 1, ω, ω ^ ω, …` -/
noncomputable def tower (k : ℕ) : O := (fun a : O => ω ^ a)^[k] 0

theorem tower_succ (k : ℕ) : tower (k + 1) = ω ^ tower k := Function.iterate_succ_apply' _ _ _
theorem tower_lt (k : ℕ) : tower k < ε₀ := iterate_omega0_opow_lt_epsilon_zero k
theorem tower_mono : Monotone tower := monotone_nat_of_le_succ fun k => by rw [tower_succ]; exact right_le_opow _ one_lt_omega0

/-- **The check succeeds from some step of the tower on.** -/
theorem exists_cert (n : ℕ) : ∃ k, ∀ j, k ≤ j → Cert n (tower j) := by
  obtain ⟨c, hc, p, hp⟩ := constant_M n
  obtain ⟨k, hk⟩ := lt_epsilon_zero.1 hc
  refine ⟨k, fun j hj => (cert_iff (tower_lt j)).2 fun a h1 h2 => ?_⟩
  have h3 : c < tower j := lt_of_lt_of_le hk (tower_mono hj)
  exact (hp a (h3.trans_le h1) h2).trans (hp _ h3 (tower_lt j).le).symm

/-- `(s, <, R)` for the ordinals below `s`. -/
def upto (R : O → O → Prop) (s : O) : Str.{1} := ⟨Iio s, fun x y => x.1 < y.1, fun x y => R x.1 y.1⟩

variable {R : O → O → Prop}

theorem same_of_cert (h : ResP (fun _ _ _ => False) R) {n : ℕ} {c : O} (hc : c < ε₀) (H : Cert n c) {a : O} (h1 : c ≤ a) (h2 : a ≤ ε₀) :
    Same n (upto R (ω ^ a)) (upto R ε₀) := by
  have k : ∀ b, c ≤ b → b ≤ ε₀ → cl n (upto R (ω ^ b)) = cl n (sub {0}) * mt n c := fun b h3 h4 => by
    rw [← (cert_iff hc).1 H b h3 h4]; exact Iso.cl (iso_full h h4).some
  have e := (k a h1 h2).trans (k ε₀ hc.le le_rfl).symm
  rw [omega0_opow_epsilon] at e
  exact cl_eq.1 e

open FirstOrder in
/-- **A finite check decides the sentences of depth `n` in `(ε₀, <, ≤₁)`.** For each `n` the check succeeds at some step `k` of the tower `0, 1, ω, ω ^ ω, …`;
and wherever it succeeds, each first-order sentence in `<` and `≤₁` of quantifier depth at most `n` is true in `(ε₀, <, ≤₁)` iff it is true in
`(tower (k + 1), <, ≤₁)`, and iff it is true in `(ω ^ a, <, ≤₁)` for any `a` with `tower k ≤ a ≤ ε₀`. -/
theorem certificate (h : ResP (fun _ _ _ => False) R) (n : ℕ) :
    (∃ k, Cert n (tower k)) ∧ ∀ k, Cert n (tower k) → ∀ φ : L2.Sentence, depth φ ≤ n →
      ((upto R ε₀).C ⊨ φ ↔ (upto R (tower (k + 1))).C ⊨ φ) ∧
      ∀ a, tower k ≤ a → a ≤ ε₀ → ((upto R ε₀).C ⊨ φ ↔ (upto R (ω ^ a)).C ⊨ φ) := by
  refine ⟨(exists_cert n).imp fun k hk => hk k le_rfl, fun k H φ hφ => ?_⟩
  have key : ∀ a, tower k ≤ a → a ≤ ε₀ → ((upto R ε₀).C ⊨ φ ↔ (upto R (ω ^ a)).C ⊨ φ) := fun a h1 h2 =>
    (sentence_iff (same_of_cert h (tower_lt k) H h1 h2) φ hφ).symm
  refine ⟨?_, key⟩
  rw [tower_succ]; exact key _ le_rfl (tower_lt k).le

#print axioms certificate
#print axioms cert_iff
#print axioms Q_eq
end LogicUnity.CrossRepo.RoadFoothillsCertificate
