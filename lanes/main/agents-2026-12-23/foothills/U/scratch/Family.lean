import LogicUnity.CrossRepo.RoadFoothillsCertificate

/-!
# The finite check for any family of types

A foothill (region U, lane F, 26 December 2026). Order 1 only, over the order alone; nothing on orders 2 and 3, on labelled patterns, or
on the systems E and I.

`Cong` is an equivalence relation on structures `(C, lt, r)` with finitely many classes that respects isomorphism, sums, `ω`-sums and "one new point that
reaches all" (`rt`). Its classes `K.T` are a finite monoid with `w (x * y) = x * w (y * x)`. For each `Cong` the results of `RoadFoothillsTower` and
`RoadFoothillsCertificate` hold: the class of `M a` is constant from some `c < ε₀` on (`constant_M`), the finite check succeeds at `c` exactly if nothing
changes after `c` (`cert_iff`), and it succeeds from some step of the tower `0, 1, ω, ω ^ ω, …` on (`exists_cert`).

First-order types are one example (`firstOrder`), types with quantifiers over sets another (`RoadFoothillsMonadic`).
-/

namespace LogicUnity.CrossRepo.RoadFoothillsFamily
open Ordinal hiding add
open Set RoadFoothillsRule RoadFoothillsTypes RoadFoothillsTower RoadFoothillBase.Jump
open RoadFoothillsCertificate (split succ_eps tower tower_succ tower_lt tower_mono upto)

/-- An equivalence of structures with finitely many classes that respects the building steps. -/
structure Cong where
  E : Setoid Str.{1}
  fin : Finite (Quotient E)
  iso' : ∀ {A B : Str.{1}}, Iso A B → E.r A B
  add' : ∀ {A A' B B' : Str.{1}}, E.r A A' → E.r B B' → E.r (RoadFoothillsTypes.add A B) (RoadFoothillsTypes.add A' B')
  sum' : ∀ {F G : ℕ → Str.{1}}, (∀ i, E.r (F i) (G i)) → E.r (gsum (· < ·) F) (gsum (· < ·) G)
  rt' : ∀ {A A' : Str.{1}}, E.r A A' → E.r (RoadFoothillsTypes.rt A) (RoadFoothillsTypes.rt A')

namespace Cong
variable (K : Cong)

def T : Type _ := Quotient K.E
instance : Finite K.T := K.fin
def cl (A : Str.{1}) : K.T := Quotient.mk K.E A
variable {K} in
theorem cl_eq {A B : Str.{1}} : K.cl A = K.cl B ↔ K.E.r A B := Quotient.eq (r := K.E)
theorem isoCl {A B : Str.{1}} (i : Iso A B) : K.cl A = K.cl B := cl_eq.2 (K.iso' i)

noncomputable instance : Monoid K.T where
  mul := Quotient.map₂ (sa := K.E) (sb := K.E) (sc := K.E) add fun _ _ h _ _ k => K.add' h k
  one := K.cl nil
  mul_assoc := by rintro ⟨A⟩ ⟨B⟩ ⟨D⟩; exact cl_eq.2 (K.iso' (assoc A B D))
  one_mul := by rintro ⟨A⟩; exact cl_eq.2 (K.iso' (nilAdd A))
  mul_one := by rintro ⟨A⟩; exact cl_eq.2 (K.iso' (addNil A))

/-- `ω` copies. -/
def w : K.T → K.T := Quotient.map (sa := K.E) (sb := K.E) om fun _ _ h => K.sum' fun _ => h
/-- One new point that reaches all. -/
def R : K.T → K.T := Quotient.map (sa := K.E) (sb := K.E) rt fun _ _ h => K.rt' h

theorem w_mul (x y : K.T) : K.w (x * y) = x * K.w (y * x) := by
  obtain ⟨A⟩ := x; obtain ⟨B⟩ := y; exact cl_eq.2 (K.iso' (omShift A B))

/-- The class of `M a`, the points strictly between `0` and `ω ^ a`. -/
noncomputable def m (a : O) : K.T := K.cl (M a)
/-- The class of `A x`, the reach of a point `θ + ω ^ x`. -/
noncomputable def t (x : O) : K.T := K.cl (A x)

/-- The closure of `Q0` under `s ↦ p * R s * u`, `u` in `N0` or in the closure. -/
inductive Clo (p : K.T) (N0 Q0 : Set K.T) : K.T → Prop
  | base {s} (h : s ∈ Q0) : Clo p N0 Q0 s
  | old {s u} (h : Clo p N0 Q0 s) (k : u ∈ N0) : Clo p N0 Q0 (p * K.R s * u)
  | new {s u} (h : Clo p N0 Q0 s) (k : Clo p N0 Q0 u) : Clo p N0 Q0 (p * K.R s * u)

/-- The check, for any finite data. -/
def Check (p : K.T) (N0 Q0 : Set K.T) : Prop := ∀ s, K.Clo p N0 Q0 s → K.w (p * K.R s) = p

def N0 (c : O) : Set K.T := K.t '' Iio (ω ^ c)
def Q0 (c : O) : Set K.T := K.t '' Ico c (ω ^ c)
def Cert (c : O) : Prop := K.Check (K.m c) (K.N0 c) (K.Q0 c)

/-! ### The recursion, on types -/

theorem mt_succ {c : O} (hc : c < ε₀) : K.m (c + 1) = K.w (K.m c * K.R (K.t c)) := K.isoCl (iso_succ hc).some

theorem at_add {l a : O} (h : a < ω ^ (l + 1)) (hε : ω ^ l + a < ε₀) : K.t (ω ^ l + a) = K.m l * K.R (K.t l) * K.t a :=
  K.isoCl (iso_A h hε).some

theorem mt_lim {a d : O} (ha : a ≤ ε₀) (hd : d < a) (hl : ∀ c < a, c + 1 < a) :
    ∃ c, d ≤ c ∧ c < a ∧ K.m a = K.w (K.m c * K.R (K.t c)) := by
  have h0 : 0 < a := bot_le.trans_lt hd
  obtain ⟨f, hf⟩ : ∃ f : K.T, ∀ b < a, ∃ c, b ≤ c ∧ c < a ∧ K.cl (β c) = f := by
    by_contra k
    push Not at k
    choose b hb1 hb2 using k
    cases nonempty_fintype (K.T)
    obtain ⟨g, -, hg⟩ := Finset.univ.exists_max_image b ⟨K.cl nil, Finset.mem_univ _⟩
    exact hb2 (K.cl (β (b g))) (b g) (hg _ (Finset.mem_univ _)) (hb1 g) rfl
  obtain ⟨g, g1, g2⟩ := seq ha h0
  choose c c1 c2 c3 using fun i => hf (max d (g i)) (max_lt hd (g1 i))
  obtain ⟨i⟩ := iso_lim ha hl h0 c2 fun b hb => by
    obtain ⟨i, hi⟩ := g2 b hb; exact ⟨i, hi.trans ((le_max_right _ _).trans (c1 i))⟩
  refine ⟨c 0, (le_max_left _ _).trans (c1 0), c2 0, (K.isoCl i).trans ?_⟩
  exact cl_eq.2 (K.sum' (G := fun _ => β (c 0)) fun j => cl_eq.1 ((c3 j).trans (c3 0).symm))

/-- From some place on the class of `M a` does not change. -/
theorem constant_M : ∃ c < (ε₀ : O), ∃ p, ∀ a, c < a → a ≤ ε₀ → K.m a = p :=
  RoadFoothillsSteady.steady (w := K.w) K.w_mul (epsilon_pos 0) (fun _ => succ_eps) K.m (fun a => K.R (K.t a)) (fun _ hc => K.mt_succ hc)
    (fun _ ha _ hd hl => K.mt_lim ha hd hl) (fun c a h ha => ⟨K.cl (sub (Ico (ω ^ c) (ω ^ a))), K.isoCl (iso_down h ha.le).some⟩)

/-! ### Direction one: the check is enough -/

theorem sound {c : O} (H : K.Cert c) (x : O) (cx : c ≤ x) :
    (x ≤ ε₀ → K.m x = K.m c) ∧ (x < ε₀ → K.Clo (K.m c) (K.N0 c) (K.Q0 c) (K.t x)) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases cx.eq_or_lt with rfl | cx'
      · rfl
      have step : ∀ d, c ≤ d → d < x → K.w (K.m d * K.R (K.t d)) = K.m c := fun d h1 h2 => by
        have := ih d h2 h1
        rw [this.1 (h2.le.trans hx)]; exact H _ (this.2 (h2.trans_le hx))
      by_cases hl : ∀ d < x, d + 1 < x
      · obtain ⟨d, d1, d2, d3⟩ := K.mt_lim hx cx' hl
        rw [d3]; exact step d d1 d2
      · push Not at hl
        obtain ⟨d, d1, d2⟩ := hl
        have e : x = d + 1 := le_antisymm d2 (Order.add_one_le_of_lt d1)
        subst e
        rw [K.mt_succ (d1.trans_le hx)]; exact step d (Order.lt_add_one_iff.1 cx') d1
    · rcases lt_or_ge x (ω ^ c) with h | h
      · exact .base ⟨x, ⟨cx, h⟩, rfl⟩
      have x0 : x ≠ 0 := ((opow_pos c omega0_pos).trans_le h).ne'
      obtain ⟨l, a, l1, l2, e, h1, hl⟩ := split hx x0
      have cl : c ≤ l := by rw [← hl]; exact (opow_le_iff_le_log one_lt_omega0 x0).1 h
      have e1 : K.t x = K.m c * K.R (K.t l) * K.t a := by
        conv_lhs => rw [e]
        rw [K.at_add h1 (by rwa [← e]), (ih l l1 cl).1 (l1.trans hx).le]
      rw [e1]
      rcases lt_or_ge a c with k | k
      · exact .old ((ih l l1 cl).2 (l1.trans hx)) ⟨a, k.trans_le (right_le_opow c one_lt_omega0), rfl⟩
      · exact .new ((ih l l1 cl).2 (l1.trans hx)) ((ih a l2 k).2 (l2.trans hx))

/-! ### Direction two: the check succeeds as soon as the types are constant -/

theorem complete_aux {c : O} (hc : c < ε₀) (H : ∀ a, c ≤ a → a ≤ ε₀ → K.m a = K.m c) {s : K.T}
    (h : K.Clo (K.m c) (K.N0 c) (K.Q0 c) s) : ∃ x, c ≤ x ∧ x < ε₀ ∧ K.t x = s := by
  have key : ∀ δ, c ≤ δ → δ < ε₀ → ∀ ε < (ε₀ : O), ∃ x, c ≤ x ∧ x < ε₀ ∧ K.t x = K.m c * K.R (K.t δ) * K.t ε := by
    intro δ h1 h2 ε h3
    rcases lt_or_ge ε (ω ^ (δ + 1)) with k | k
    · have lt : ω ^ δ + ε < ε₀ := by
        have := add_pow (c := ε₀) (a := ω ^ δ) (b := ε) (pow_lt h2) (by rwa [omega0_opow_epsilon])
        rwa [omega0_opow_epsilon] at this
      refine ⟨ω ^ δ + ε, h1.trans ((right_le_opow δ one_lt_omega0).trans le_self_add), lt, ?_⟩
      rw [K.at_add k lt, H δ h1 h2.le]
    · have x0 : ε ≠ 0 := ((opow_pos _ omega0_pos).trans_le k).ne'
      obtain ⟨l, a, l1, -, e, h4, hl⟩ := split h3 x0
      have dl : δ + 1 ≤ l := by rw [← hl]; exact (opow_le_iff_le_log one_lt_omega0 x0).1 k
      have cl : c ≤ l := h1.trans (le_self_add.trans dl)
      refine ⟨ε, cl.trans l1.le, h3, ?_⟩
      have e1 : K.t ε = K.m c * (K.R (K.t l) * K.t a) := by
        conv_lhs => rw [e]
        rw [K.at_add h4 (by rwa [← e]), H l cl (l1.trans h3).le, mul_assoc]
      have e2 : K.m c = K.w (K.m c * K.R (K.t δ)) := by
        have := K.mt_succ h2
        rwa [H (δ + 1) (h1.trans le_self_add) (succ_eps h2).le, H δ h1 h2.le] at this
      have e3 : K.m c * K.R (K.t δ) * K.m c = K.m c := by
        have := K.w_mul (K.m c * K.R (K.t δ)) 1
        rw [mul_one, one_mul, ← e2] at this
        exact this.symm
      rw [e1, ← mul_assoc (K.m c * K.R (K.t δ)), e3]
  induction h with
  | base h => obtain ⟨x, hx, rfl⟩ := h; exact ⟨x, hx.1, pow_eps hc |>.trans' hx.2, rfl⟩
  | old _ k ih =>
    obtain ⟨δ, h1, h2, rfl⟩ := ih; obtain ⟨ε, h3, rfl⟩ := k
    exact key δ h1 h2 ε (lt_trans h3 (pow_eps hc))
  | new _ _ ih1 ih2 =>
    obtain ⟨δ, h1, h2, rfl⟩ := ih1; obtain ⟨ε, -, h3, rfl⟩ := ih2
    exact key δ h1 h2 ε h3

/-- **The check succeeds at `c` exactly if nothing changes after `c`.** -/
theorem cert_iff {c : O} (hc : c < ε₀) : K.Cert c ↔ ∀ a, c ≤ a → a ≤ ε₀ → K.m a = K.m c := by
  refine ⟨fun H a h1 h2 => (K.sound H a h1).1 h2, fun H s hs => ?_⟩
  obtain ⟨x, h1, h2, rfl⟩ := K.complete_aux hc H hs
  have := K.mt_succ h2
  rwa [H (x + 1) (h1.trans le_self_add) (succ_eps h2).le, H x h1 h2.le, eq_comm] at this

/-- After a successful check the closure is exactly the set of the later types of reaches. -/
theorem Q_eq {c : O} (hc : c < ε₀) (H : K.Cert c) :
    {s | K.Clo (K.m c) (K.N0 c) (K.Q0 c) s} = K.t '' Ico c ε₀ := by
  ext s; constructor
  · intro h; obtain ⟨x, h1, h2, h3⟩ := K.complete_aux hc ((K.cert_iff hc).1 H) h; exact ⟨x, ⟨h1, h2⟩, h3⟩
  · rintro ⟨x, h, rfl⟩; exact (K.sound H x h.1).2 h.2

/-! ### The tower -/

/-- **The check succeeds from some step of the tower on.** -/
theorem exists_cert : ∃ k, ∀ j, k ≤ j → K.Cert (tower j) := by
  obtain ⟨c, hc, p, hp⟩ := K.constant_M
  obtain ⟨k, hk⟩ := lt_epsilon_zero.1 hc
  refine ⟨k, fun j hj => (K.cert_iff (tower_lt j)).2 fun a h1 h2 => ?_⟩
  have h3 : c < tower j := lt_of_lt_of_le hk (tower_mono hj)
  exact (hp a (h3.trans_le h1) h2).trans (hp _ h3 (tower_lt j).le).symm

variable {R : O → O → Prop}

/-- After a successful check at `c` all `(ω ^ a, <, ≤₁)` with `c ≤ a ≤ ε₀` are equivalent to `(ε₀, <, ≤₁)`. -/
theorem same_of_cert (h : ResP (fun _ _ _ => False) R) {c : O} (hc : c < ε₀) (H : K.Cert c) {a : O} (h1 : c ≤ a) (h2 : a ≤ ε₀) :
    K.E.r (upto R (ω ^ a)) (upto R ε₀) := by
  have k : ∀ b, c ≤ b → b ≤ ε₀ → K.cl (upto R (ω ^ b)) = K.cl (sub {0}) * K.m c := fun b h3 h4 => by
    rw [← (K.cert_iff hc).1 H b h3 h4]; exact K.isoCl (iso_full h h4).some
  have e := (k a h1 h2).trans (k ε₀ hc.le le_rfl).symm
  rw [omega0_opow_epsilon] at e
  exact cl_eq.1 e

end Cong

/-- First-order types of depth `n`. -/
def firstOrder (n : ℕ) : Cong where
  E := setoid n
  fin := inferInstanceAs (Finite (Cl.{1} n))
  iso' i := i.same n
  add' := same_add
  sum' := same_gsum fun i => lt_irrefl i
  rt' := same_rt

#print axioms Cong.cert_iff
#print axioms Cong.Q_eq
#print axioms Cong.exists_cert
#print axioms Cong.same_of_cert
end LogicUnity.CrossRepo.RoadFoothillsFamily
