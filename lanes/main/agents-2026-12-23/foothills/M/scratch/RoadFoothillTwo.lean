import RoadFoothillThree

/-!
# Two constructors: φ₂(0)

Two constructors with two arguments x < y. The lower one compares x first (alone it gives ε₀), the upper one compares y first (alone it gives ω). Every term of the upper one is then
an ε-number, and the collapse over two points has type **exactly φ₂(0)** (`Two.type_eq`), the first fixed point of the ε-numbers.

`low` is the step for one constructor that compares the smaller argument first, stated for any part of a well-order, without the bound ε₀.
-/

namespace LogicUnity.FoothillSystems.Two
open Ordinal Set First

section abstract
variable {E : Type} [LinearOrder E] [WellFoundedLT E]
/-- The rank. -/
noncomputable def rk (e : E) : Ordinal.{0} := typein (α := E) (· < ·) e
theorem rk_lt {a b : E} : rk a < rk b ↔ a < b := typein_lt_typein _
theorem rk_le {a b : E} : rk a ≤ rk b ↔ a ≤ b := by rw [← not_lt, rk_lt, not_lt]
theorem rk_surj {o : Ordinal} {e : E} (h : o ≤ rk e) : ∃ e' : E, rk e' = o := typein_surj _ (h.trans_lt (typein_lt_type _ e))
theorem rk_le_of {e : E} {o : Ordinal} (h : ∀ e' < e, rk e' < o) : rk e ≤ o := by
  by_contra c
  obtain ⟨e', rfl⟩ := rk_surj (not_le.1 c).le
  exact lt_irrefl _ (h e' (rk_lt.1 (not_le.1 c)))

theorem one_add_le_M (a : Ordinal.{0}) : 1 + a ≤ M a := by
  rcases lt_or_ge a ω with h | h
  · obtain ⟨n, rfl⟩ := lt_omega0.1 h
    refine le_trans ?_ (Lex3.M_om _)
    exact_mod_cast (natCast_lt_omega0 (1 + n)).le
  · rw [one_add_of_omega0_le h]; exact Lex3.le_M a
theorem one_add_lt_M {a' a : Ordinal.{0}} (h : a' < a) : 1 + a' < M a :=
  (one_add_le a').trans_lt ((isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne').add_one_lt (h.trans_le (Lex3.le_M a)))

variable (t : ∀ x z : E, x < z → E) (lt_t : ∀ x z h, z < t x z h)
  (t_lt : ∀ x z h y w g, (x < y ∨ x = y ∧ z < w) → z < t y w g → t x z h < t y w g) (o : E) (ho : rk o = 0)
include lt_t t_lt ho

theorem low : ∀ a x, rk x = 1 + a → ∀ δ, 1 ≤ δ → ∀ z (h : x < z), 1 + a + δ ≤ rk z → M a * δ ≤ rk (t x z h) := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a iha =>
  intro x hx δ
  induction δ using WellFoundedLT.induction with
  | ind δ ihδ =>
  intro hδ z h hz
  have x0 : o < x := rk_lt.1 (by rw [hx, ho]; exact zero_lt_one.trans_le le_self_add)
  have sub : ∀ δ' < δ, 1 ≤ δ' → ∃ z', ∃ h' : x < z', M a * δ' ≤ rk (t x z' h') ∧ t x z' h' < t x z h := fun δ' l l1 => by
    obtain ⟨z', hz'⟩ := rk_surj (o := 1 + a + δ') (e := z) (le_trans (by gcongr) hz)
    have h' : x < z' := rk_lt.1 (by rw [hx, hz']; exact lt_add_of_pos_right _ (zero_lt_one.trans_le l1))
    have l' : z' < z := rk_lt.1 (lt_of_lt_of_le (by rw [hz']; gcongr) hz)
    exact ⟨z', h', ihδ δ' l l1 z' h' hz'.ge, t_lt _ _ h' _ _ h (.inr ⟨rfl, l'⟩) (l'.trans (lt_t _ _ h))⟩
  rcases zero_or_succ_or_isSuccLimit δ with rfl | ⟨δ0, rfl⟩ | lim
  · exact absurd hδ (by simp)
  · set K := M a * δ0 with hK
    rw [mul_succ]
    have abs : ∀ a' < a, 1 ≤ δ0 → 1 + a' + K = K := fun a' l l1 => absorb (one_add_lt_M l) l1
    have start : ∃ w, x ≤ w ∧ w < t x z h ∧ K ≤ rk w ∧ ∀ a' < a, 1 + a' + (K + 1) ≤ rk w := by
      rcases lt_or_ge δ0 1 with l | l
      · have : δ0 = 0 := by simpa using l
        have hK0 : K = 0 := by rw [hK, this, mul_zero]
        refine ⟨x, le_rfl, h.trans (lt_t _ _ h), hK0 ▸ zero_le, fun a' l => ?_⟩
        rw [hK0, zero_add, hx, add_assoc]; gcongr; exact Order.add_one_le_iff.2 l
      · obtain ⟨z', h', h1, h2⟩ := sub δ0 (Order.lt_succ δ0) l
        have xw : x < t x z' h' := h'.trans (lt_t _ _ h')
        have h3 : K + 1 ≤ rk (t _ _ (x0.trans xw)) := Order.add_one_le_iff.2 (h1.trans_lt (rk_lt.2 (lt_t _ _ _)))
        refine ⟨t _ _ (x0.trans xw), (xw.trans (lt_t _ _ _)).le, t_lt _ _ _ _ _ h (.inl x0) h2, le_self_add.trans h3, fun a' l' => ?_⟩
        rw [← add_assoc, abs a' l' l]; exact h3
    obtain ⟨w0, s1, s2, s3, s4⟩ := start
    by_contra c
    have c := not_le.1 c
    have s5 : K ≤ rk (t x z h) := s3.trans (rk_le.2 s2.le)
    by_cases ha : a = 0
    · subst ha
      have run : ∀ n : ℕ, ∃ w, x ≤ w ∧ w < t x z h ∧ K + n ≤ rk w := fun n => by
        induction n with
        | zero => exact ⟨w0, s1, s2, by simpa using s3⟩
        | succ n ih =>
          obtain ⟨w, w1, w2, w3⟩ := ih
          have g := x0.trans_le w1
          refine ⟨t _ _ g, w1.trans (lt_t _ _ g).le, t_lt _ _ g _ _ h (.inl x0) w2, ?_⟩
          rw [Nat.cast_succ, ← add_assoc]; exact Order.add_one_le_iff.2 (w3.trans_lt (rk_lt.2 (lt_t _ _ g)))
      obtain ⟨ρ, hρ⟩ := exists_add_of_le s5
      rw [hρ] at c
      have c : ρ < ω := by have := lt_of_add_lt_add_left c; simpa [M] using this
      obtain ⟨n, rfl⟩ := lt_omega0.1 c
      obtain ⟨w, -, w2, w3⟩ := run n
      exact absurd (rk_lt.2 w2) (hρ ▸ w3).not_gt
    · obtain ⟨a', l, n, c⟩ := reach ha s5 c
      obtain ⟨y, hy⟩ := rk_surj (o := 1 + a') (e := x) (by rw [hx]; gcongr)
      have yx : y < x := rk_lt.1 (by rw [hy, hx]; gcongr)
      have run : ∀ n : ℕ, ∃ w, x ≤ w ∧ w < t x z h ∧ 1 + a' + (K + M a' ^ n) ≤ rk w := fun n => by
        induction n with
        | zero => exact ⟨w0, s1, s2, by simpa using s4 a' l⟩
        | succ n ih =>
          obtain ⟨w, w1, w2, w3⟩ := ih
          have g := yx.trans_le w1
          have p1 : 1 ≤ M a' ^ n := Order.one_le_iff_pos.2 (by rw [M_pow]; exact opow_pos _ omega0_pos)
          have big := iha a' l y hy (K + M a' ^ n) (p1.trans le_add_self) w g w3
          have e1 : M a' * (K + M a' ^ n) = K + M a' ^ (n + 1) := by
            rw [mul_add, hK, ← mul_assoc, show M a' * M a = M a from mul_omega0_opow_opow (M_pos a') (M_lt l), pow_succ']
          have lw := w1.trans (lt_t _ _ g).le
          have tw := t_lt _ _ g _ _ h (.inl yx) w2
          rcases lt_or_ge δ0 1 with l1 | l1
          · have K0 : K = 0 := by rw [hK, show δ0 = 0 by simpa using l1, mul_zero]
            rcases Nat.eq_zero_or_pos n with rfl | np
            · -- one more step at the start
              have g' := yx.trans_le lw
              have h2 : 1 + a' + 2 ≤ rk (t _ _ g) := by
                rw [← one_add_one_eq_two, ← add_assoc]
                refine Order.add_one_le_iff.2 (lt_of_le_of_lt ?_ (rk_lt.2 (lt_t _ _ g)))
                simpa [K0] using w3
              have h3 := iha a' l y hy 2 (by rw [← one_add_one_eq_two]; exact le_self_add) _ g' h2
              refine ⟨t _ _ g', lw.trans (lt_t _ _ g').le, t_lt _ _ g' _ _ h (.inl yx) tw, le_trans ?_ h3⟩
              rw [K0, zero_add, zero_add, pow_one, ← one_add_one_eq_two, mul_add, mul_one]
              gcongr; exact one_add_le_M a'
            · refine ⟨t _ _ g, lw, tw, ?_⟩
              have : 1 + a' + M a' ^ (n + 1) = M a' ^ (n + 1) := by
                rw [M_pow]
                refine add_omega0_opow ((one_add_le_M a').trans_lt ?_)
                refine (opow_lt_opow_iff_right one_lt_omega0).2 (lt_mul_of_one_lt_right (opow_pos _ omega0_pos) ?_)
                exact_mod_cast Nat.succ_lt_succ np
              rw [K0, zero_add, this]
              rwa [e1, K0, zero_add] at big
          · refine ⟨t _ _ g, lw, tw, ?_⟩
            rw [← add_assoc, abs a' l l1, ← e1]; exact big
      obtain ⟨w, -, w2, w3⟩ := run n
      exact absurd (c.trans_le (le_add_self.trans w3)) (rk_lt.2 w2).asymm
  · refine (mul_le_iff_of_isSuccLimit lim).2 fun δ' l => ?_
    rcases lt_or_ge δ' 1 with l1 | l1
    · have : δ' = 0 := by simpa using l1
      rw [this, mul_zero]; exact zero_le
    · obtain ⟨z', h', h1, h2⟩ := sub δ' l l1
      exact h1.trans (rk_le.2 h2.le)

/-- A point closed under the constructor is closed under ω^·. -/
theorem closed_opow {g : E} (hg : ∀ x z h, z < g → t x z h < g) {e : E} (h0 : o < e) (he : e < g) : ω ^ rk e < rk g := by
  have h1 := hg _ _ h0 he
  have h2 := h0.trans (lt_t _ _ h0)
  obtain ⟨a, ha⟩ := exists_add_of_le (Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le (rk_lt.2 h2)))
  have ea : rk e ≤ a := by
    by_contra c
    have h3 : rk (t _ _ h0) ≤ rk e := by rw [ha]; exact (one_add_le a).trans (Order.add_one_le_iff.2 (not_le.1 c))
    exact absurd (rk_lt.2 (lt_t _ _ h0)) h3.not_gt
  have h4 := low t lt_t t_lt o ho a _ ha 1 le_rfl _ (lt_t _ _ h2) (by rw [← ha]; exact Order.add_one_le_iff.2 (rk_lt.2 (lt_t _ _ h2)))
  rw [mul_one] at h4
  calc ω ^ rk e ≤ ω ^ ω ^ a := opow_le_opow_right omega0_pos (ea.trans (right_le_opow a one_lt_omega0))
    _ ≤ _ := h4
    _ < _ := rk_lt.2 (hg _ _ _ (hg _ _ h2 h1))
end abstract

abbrev ar : Bool → ℕ := fun _ => 2
/-- `false` lies below `true`; `false` compares the smaller argument first, `true` the greater one. -/
def lt (X : Type) [LinearOrder X] (p q : Tm ar X) : Prop :=
  (p.t = false ∧ q.t = true) ∨ (p.t = false ∧ q.t = false ∧ (p.v 0 < q.v 0 ∨ p.v 0 = q.v 0 ∧ p.v 1 < q.v 1)) ∨
    (p.t = true ∧ q.t = true ∧ (p.v 1 < q.v 1 ∨ p.v 1 = q.v 1 ∧ p.v 0 < q.v 0))
theorem ext {X : Type} [LinearOrder X] {p q : Tm ar X} (h : p.t = q.t) (h0 : p.v 0 = q.v 0) (h1 : p.v 1 = q.v 1) : p = q := by
  obtain ⟨s, v, sv⟩ := p; obtain ⟨s', w, sw⟩ := q
  have h : s = s' := h
  subst h
  have : v = w := funext fun i => by fin_cases i; exacts [h0, h1]
  subst this; rfl
def D : Sys ar where
  lt X := lt X
  nat X Y _ _ f hf p q := by
    show (_ ∧ _ ∨ (_ ∧ _ ∧ (_ ∨ _ ∧ _)) ∨ (_ ∧ _ ∧ (_ ∨ _ ∧ _))) ↔ (_ ∧ _ ∨ (_ ∧ _ ∧ (f _ < f _ ∨ (f _ = f _ ∧ f _ < f _))) ∨ (_ ∧ _ ∧ (f _ < f _ ∨ (f _ = f _ ∧ f _ < f _))))
    simp only [hf.lt_iff_lt, hf.injective.eq_iff]
    rfl
  tr X _ p q r h g := by
    rcases h with ⟨h, h'⟩ | ⟨h, h', k⟩ | ⟨h, h', k⟩ <;> rcases g with ⟨g, g'⟩ | ⟨g, g', l⟩ | ⟨g, g', l⟩ <;> first | exact absurd (h'.symm.trans g) (by decide) | skip
    · exact .inl ⟨h, g'⟩
    · exact .inl ⟨h, g'⟩
    · refine .inr (.inl ⟨h, g', ?_⟩)
      rcases k with k | ⟨k, k'⟩ <;> rcases l with l | ⟨l, l'⟩
      · exact .inl (k.trans l)
      · exact .inl (l ▸ k)
      · exact .inl (k ▸ l)
      · exact .inr ⟨k.trans l, k'.trans l'⟩
    · refine .inr (.inr ⟨h, g', ?_⟩)
      rcases k with k | ⟨k, k'⟩ <;> rcases l with l | ⟨l, l'⟩
      · exact .inl (k.trans l)
      · exact .inl (l ▸ k)
      · exact .inl (k ▸ l)
      · exact .inr ⟨k.trans l, k'.trans l'⟩
  irr X _ p h := by
    rcases h with ⟨h, h'⟩ | ⟨-, -, h | ⟨-, h⟩⟩ | ⟨-, -, h | ⟨-, h⟩⟩
    · exact absurd (h.symm.trans h') (by decide)
    all_goals exact lt_irrefl _ h
  tot X _ p q := by
    rcases hp : p.t with _ | _ <;> rcases hq : q.t with _ | _
    · rcases lt_trichotomy (p.v 0) (q.v 0) with h | h | h
      · exact .inl (.inr (.inl ⟨hp, hq, .inl h⟩))
      · rcases lt_trichotomy (p.v 1) (q.v 1) with g | g | g
        · exact .inl (.inr (.inl ⟨hp, hq, .inr ⟨h, g⟩⟩))
        · exact .inr (.inl (ext (hp.trans hq.symm) h g))
        · exact .inr (.inr (.inr (.inl ⟨hq, hp, .inr ⟨h.symm, g⟩⟩)))
      · exact .inr (.inr (.inr (.inl ⟨hq, hp, .inl h⟩)))
    · exact .inl (.inl ⟨hp, hq⟩)
    · exact .inr (.inr (.inl ⟨hq, hp⟩))
    · rcases lt_trichotomy (p.v 1) (q.v 1) with h | h | h
      · exact .inl (.inr (.inr ⟨hp, hq, .inl h⟩))
      · rcases lt_trichotomy (p.v 0) (q.v 0) with g | g | g
        · exact .inl (.inr (.inr ⟨hp, hq, .inr ⟨h, g⟩⟩))
        · exact .inr (.inl (ext (hp.trans hq.symm) g h))
        · exact .inr (.inr (.inr (.inr ⟨hq, hp, .inr ⟨h.symm, g⟩⟩)))
      · exact .inr (.inr (.inr (.inr ⟨hq, hp, .inl h⟩)))
theorem mono : Mono D ℕ := by
  rintro s v w hv hw i h1 h2
  cases s <;> fin_cases i
  · exact .inr (.inl ⟨rfl, rfl, .inl h2⟩)
  · exact .inr (.inl ⟨rfl, rfl, .inr ⟨h1 0 (by decide), h2⟩⟩)
  · exact .inr (.inr ⟨rfl, rfl, .inr ⟨h1 1 (by decide), h2⟩⟩)
  · exact .inr (.inr ⟨rfl, rfl, .inl h2⟩)

section size
variable {E : Type} [LinearOrder E] (C : Col D (Fin 2) E)
include C
theorem wfE : WellFoundedLT E := C.wf ((wf_iff_mono D).2 mono)
omit C in
theorem sm {x z : E} (h : x < z) : StrictMono (![x, z] : Fin 2 → E) := fun i j hij => by
  fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)
/-- The term with constructor s and arguments x < z. -/
def T (s : Bool) (x z : E) (h : x < z) : E := C.th ⟨s, ![x, z], sm h⟩
theorem lt_T (s : Bool) (x z : E) (h : x < z) : z < T C s x z h := C.arg ⟨s, ![x, z], _⟩ (1 : Fin 2)
theorem T_lt (s : Bool) (x z : E) (h : x < z) (s' : Bool) (y w : E) (g : y < w)
    (l : (s = false ∧ s' = true) ∨ (s = false ∧ s' = false ∧ (x < y ∨ x = y ∧ z < w)) ∨ (s = true ∧ s' = true ∧ (z < w ∨ z = w ∧ x < y)))
    (hz : z < T C s' y w g) : T C s x z h < T C s' y w g :=
  C.th_lt _ _ l fun i => by fin_cases i; exacts [h.trans hz, hz]
theorem cases_T (e : E) : (∃ i, e = C.at' i) ∨ ∃ s x z, ∃ h : x < z, e = T C s x z h := by
  rcases C.cases e with h | ⟨⟨s, v, sv⟩, rfl⟩
  · exact .inl h
  · refine .inr ⟨s, v 0, v 1, sv (show (0 : Fin 2) < 1 by decide), ?_⟩
    have : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
    unfold T; congr 2

variable [WellFoundedLT E]
theorem rk_zero : rk (C.at' 0) = 0 := le_antisymm (rk_le_of fun e' l => by
  obtain ⟨j, rfl⟩ | ⟨p, rfl⟩ := C.cases e'
  · exact absurd (C.at_lt.lt_iff_lt.1 l) (by simp)
  · exact absurd l (C.at_th _ _).asymm) zero_le
theorem rk_at (i : Fin 2) : rk (C.at' i) < ω := by
  have a1 : rk (C.at' 1) ≤ 1 := rk_le_of fun e' l => by
    obtain ⟨j, rfl⟩ | ⟨p, rfl⟩ := C.cases e'
    · have : j = 0 := by have := C.at_lt.lt_iff_lt.1 l; omega
      subst this; rw [rk_zero]; exact zero_lt_one
    · exact absurd l (C.at_th _ _).asymm
  fin_cases i
  · exact (rk_zero C).trans_lt omega0_pos
  · exact a1.trans_lt one_lt_omega0

/-! ### Upper bound -/
/-- The bounds: ω^(ω^x)·(z + 1) and the ε-number with number z² + x + 1. -/
noncomputable def V : Bool → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}
  | false, a, b => F a b
  | true, a, b => veblen 1 (b * b + a + 1)
omit C [LinearOrder E] [WellFoundedLT E] in
theorem F_eps {a b e : Ordinal.{0}} (he : ω ^ e = e) (e0 : 0 < e) (ha : a < e) (hb : b < e) : F a b < e := by
  have op : ∀ {c : Ordinal.{0}}, c < e → ω ^ c < e := fun h => he ▸ (opow_lt_opow_iff_right one_lt_omega0).2 h
  have pr := isPrincipal_mul_omega0_opow_opow e
  rw [he, he] at pr
  have h1 : b + 1 < e := by
    have := (isSuccLimit_opow_left isSuccLimit_omega0 e0.ne').add_one_lt (show b < ω ^ e by rwa [he])
    rwa [he] at this
  exact pr (op (op ha)) h1
omit C [LinearOrder E] [WellFoundedLT E] in
theorem eps_fix {u o : Ordinal.{0}} (h : 0 < u) : ω ^ veblen u o = veblen u o := by
  have := veblen_veblen_of_lt h o
  rwa [veblen_zero_apply] at this
omit C [LinearOrder E] [WellFoundedLT E] in
theorem V_big (s : Bool) {a b : Ordinal.{0}} (h : a < b) : b < V s a b := by
  cases s
  · exact F_big a b
  · refine lt_of_lt_of_le ?_ (right_le_veblen 1 _)
    refine lt_of_le_of_lt ?_ (lt_add_one _)
    exact (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le h))).trans le_self_add
omit C [LinearOrder E] [WellFoundedLT E] in
theorem V_om (s : Bool) (a b : Ordinal.{0}) : ω ≤ V s a b := by
  cases s
  · exact F_om a b
  · exact (omega0_lt_epsilon _).le

theorem rk_T {s : Bool} {x z : E} (h : x < z) : rk (T C s x z h) ≤ V s (rk x) (rk z) := by
  have : ∀ e : E, ∀ s x z (h : x < z), e = T C s x z h → rk e ≤ V s (rk x) (rk z) := fun e => by
    induction e using WellFoundedLT.induction with
    | ind e ih =>
      rintro s x z h rfl
      refine rk_le_of (C.gen {e' | e' < _ → rk e' < _} (fun i _ => (rk_at C i).trans_le (V_om _ _ _)) fun q hq l => ?_)
      obtain ⟨i, e⟩ | ⟨s', y, w, g, e⟩ := cases_T C (C.th q)
      · exact absurd (e ▸ C.at_th i q) (lt_irrefl _)
      · have l' : T C s' y w g < T C s x z h := e ▸ l
        have hw : w < T C s x z h := (lt_T C _ _ _ g).trans l'
        have qw : rk w < V s (rk x) (rk z) := by
          have e2 := C.th_inj e
          subst e2
          exact hq (1 : Fin 2) hw
        rw [e]
        rcases C.lt_iff.1 l' with ⟨h1, -⟩ | ⟨i, hi⟩
        · refine (ih _ l' s' y w g rfl).trans_lt ?_
          have yw := (rk_lt).2 g
          rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2, k⟩ | ⟨a1, a2, k⟩
          · have a1 : s' = false := a1
            have a2 : s = true := a2
            subst a1; subst a2
            exact F_eps (eps_fix zero_lt_one) veblen_pos (yw.trans qw) qw
          · have a1 : s' = false := a1
            have a2 : s = false := a2
            subst a1; subst a2
            rcases k with k | ⟨k, k'⟩
            · exact F_lt (rk_lt.2 k) qw
            · have k : y = x := k
              subst k
              exact mul_lt_mul_of_pos_left (by rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one]; exact Order.succ_lt_succ (rk_lt.2 k')) (opow_pos _ omega0_pos)
          · have a1 : s' = true := a1
            have a2 : s = true := a2
            subst a1; subst a2
            refine (veblen_lt_veblen_iff_right).2 ?_
            rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one]
            refine Order.succ_lt_succ (Lex3.sq_lt yw ?_)
            rcases k with k | ⟨k, k'⟩
            · exact .inl (rk_lt.2 k)
            · exact .inr ⟨congrArg rk (show w = z from k), rk_lt.2 k'⟩
        · have : T C s' y w g ≤ z := by fin_cases i; exacts [hi.trans h.le, hi]
          exact (rk_le.2 this).trans_lt (V_big s (rk_lt.2 h))
  exact this _ s x z h rfl

theorem rk_top (e : E) : rk e < veblen 2 0 := by
  have h12 : (1 : Ordinal.{0}) < 2 := by rw [← one_add_one_eq_two]; exact lt_add_one 1
  have f0 : ω ^ veblen 2 0 = veblen 2 (0 : Ordinal.{0}) := eps_fix (zero_lt_one.trans h12)
  have f1 : veblen 1 (veblen 2 0) = veblen 2 (0 : Ordinal.{0}) := veblen_veblen_of_lt h12 0
  refine C.gen {e | rk e < veblen 2 0} (fun i => (rk_at C i).trans ?_) (fun p hp => ?_) e
  · rw [← f1]; exact omega0_lt_epsilon _
  · obtain ⟨i, e⟩ | ⟨s, x, z, h, e⟩ := cases_T C (C.th p)
    · exact absurd (e ▸ C.at_th i p) (lt_irrefl _)
    · have e2 := C.th_inj e
      subst e2
      have hx : rk x < veblen 2 0 := hp (0 : Fin 2)
      have hz : rk z < veblen 2 0 := hp (1 : Fin 2)
      refine (rk_T C h).trans_lt ?_
      cases s
      · exact F_eps f0 veblen_pos hx hz
      · show veblen 1 _ < _
        rw [← f1]
        refine (veblen_lt_veblen_iff_right).2 ?_
        have h1 := Lex3.closed_sq (zero_lt_one.trans h12) hz (rk_lt.2 h)
        have := (isSuccLimit_opow_left isSuccLimit_omega0 (veblen_pos (o := 2) (a := (0 : Ordinal.{0}))).ne').add_one_lt (show _ < ω ^ veblen 2 0 by rwa [f0])
        rwa [f0] at this

/-! ### Lower bound -/
/-- The terms of the upper constructor are ε-numbers. -/
theorem eps_T {x z : E} (h : x < z) : ω ^ rk (T C true x z h) = rk (T C true x z h) := by
  set g := T C true x z h with hg
  have cl : ∀ y w k, w < g → T C false y w k < g := fun y w k hw => T_lt C _ _ _ k _ _ _ h (.inl ⟨rfl, rfl⟩) hw
  have up : ∀ {e : E}, C.at' 0 < e → e < g → ω ^ rk e < rk g := closed_opow (T C false) (lt_T C false) (fun x z h y w g l hz => T_lt C _ _ _ h _ _ _ g (.inr (.inl ⟨rfl, rfl, l⟩)) hz) (C.at' 0) (rk_zero C) cl
  have o1 : C.at' 0 < C.at' 1 := C.at_lt (by decide)
  have zg : z < g := lt_T C _ _ _ h
  have big : ∀ s < rk g, ω ^ s < rk g := fun s hs => by
    obtain ⟨e, rfl⟩ := rk_surj hs.le
    have he := rk_lt.1 hs
    by_cases h0 : C.at' 0 < e
    · exact up h0 he
    · have k : C.at' 1 < g := C.at_th _ _
      exact (opow_le_opow_right omega0_pos (rk_le.2 ((not_lt.1 h0).trans o1.le))).trans_lt (up o1 k)
  have g0 : 0 < rk g := lt_of_le_of_lt zero_le (rk_lt.2 zg)
  have lim : Order.IsSuccLimit (rk g) := by
    rw [isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨g0.ne', fun s hs => ?_⟩
    obtain ⟨e, rfl⟩ := rk_surj hs.le
    have he := rk_lt.1 hs
    rw [Order.succ_eq_add_one]
    by_cases h0 : C.at' 0 < e
    · exact (Order.add_one_le_iff.2 (rk_lt.2 (lt_T C false _ _ h0))).trans_lt (rk_lt.2 (cl _ _ h0 he))
    · exact (Order.add_one_le_iff.2 (rk_lt.2 ((not_lt.1 h0).trans_lt o1))).trans_lt (rk_lt.2 (C.at_th _ _))
  exact le_antisymm (((isNormal_opow one_lt_omega0).le_iff_forall_le lim).2 fun s hs => (big s hs).le) (right_le_opow _ one_lt_omega0)

theorem eps_le : ∀ (η : Ordinal.{0}) (z : E) (h : C.at' 0 < z), 1 + η ≤ rk z → veblen 1 η ≤ rk (T C true _ z h) := fun η => by
  induction η using WellFoundedLT.induction with
  | ind η ih =>
  intro z h hz
  have mem : rk (T C true _ z h) ∈ range (veblen 1) := (mem_range_veblen one_ne_zero).2 fun b hb => by
    rw [show b = 0 by simpa using hb, veblen_zero_apply]; exact eps_T C h
  obtain ⟨ξ, hξ⟩ := mem
  rw [← hξ]
  refine (veblen_le_veblen_iff_right).2 (not_lt.1 fun c => ?_)
  obtain ⟨z', hz'⟩ := rk_surj (o := 1 + ξ) (e := z) (le_trans (by gcongr) hz)
  have h' : C.at' 0 < z' := rk_lt.1 (by rw [rk_zero, hz']; exact zero_lt_one.trans_le le_self_add)
  have l : z' < z := rk_lt.1 (lt_of_lt_of_le (by rw [hz']; gcongr) hz)
  have := (ih ξ c z' h' hz'.ge).trans_lt (rk_lt.2 (T_lt C _ _ _ h' _ _ _ h (.inr (.inr ⟨rfl, rfl, .inl l⟩)) (l.trans (lt_T C _ _ _ h))))
  exact absurd this (by rw [← hξ]; exact lt_irrefl _)

/-- **The collapse has type φ₂(0).** -/
theorem type_eq : typeLT E = veblen 2 0 := by
  refine le_antisymm (not_lt.1 fun c => ?_) (not_lt.1 fun c => ?_)
  · obtain ⟨e, he⟩ := typein_surj (α := E) (· < ·) c
    exact absurd (rk_top C e) (by rw [show rk e = veblen 2 0 from he]; exact lt_irrefl _)
  · have step : ∀ o < typeLT E, veblen 1 o < typeLT E := fun o ho => by
      obtain ⟨e, he⟩ := typein_surj (α := E) (· < ·) ho
      have he : rk e = o := he
      have : ∃ x, C.at' 0 < x ∧ e < x := by
        by_cases h : C.at' 0 < e
        · exact ⟨T C true _ _ h, h.trans (lt_T C _ _ _ h), lt_T C _ _ _ h⟩
        · exact ⟨C.at' 1, C.at_lt (by decide), (not_lt.1 h).trans_lt (C.at_lt (by decide))⟩
      obtain ⟨x, h0, h1⟩ := this
      refine (eps_le C o x h0 ?_).trans_lt (typein_lt_type _ _)
      exact (one_add_le o).trans (Order.add_one_le_iff.2 (he ▸ rk_lt.2 h1))
    rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, veblen_add_one, deriv_zero_right] at c
    obtain ⟨n, hn⟩ := lt_nfp_iff.1 c
    have : ∀ n : ℕ, (veblen (1 : Ordinal.{0}))^[n] 0 < typeLT E := fun n => by
      induction n with
      | zero => exact lt_of_le_of_lt zero_le (typein_lt_type (α := E) (· < ·) (C.at' 0))
      | succ n ih => rw [Function.iterate_succ_apply']; exact step _ ih
    exact lt_asymm hn (this n)
end size

/-- **There is a system with two constructors of two arguments whose collapse over two points has type exactly φ₂(0).** -/
theorem exists_phi : ∃ (E : Type) (_ : LinearOrder E) (_ : WellFoundedLT E), Nonempty (Col D (Fin 2) E) ∧ typeLT E = veblen 2 0 := by
  obtain ⟨E, _, ⟨C⟩⟩ := exists_col D ((wf_iff_mono D).2 mono) (Fin 2)
  haveI := wfE C
  exact ⟨E, inferInstance, inferInstance, ⟨C⟩, type_eq C⟩

end LogicUnity.FoothillSystems.Two
#print axioms LogicUnity.FoothillSystems.Two.exists_phi
#print axioms LogicUnity.FoothillSystems.Two.type_eq
