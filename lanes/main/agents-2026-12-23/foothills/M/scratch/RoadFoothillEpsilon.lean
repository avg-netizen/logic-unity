import RoadFoothillPath
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Ordinal.Principal

/-!
# The smallest collapse that reaches ε₀

One constructor with two arguments x < y keeps well-orders in exactly two ways: compare y first (then the greatest argument decides), or compare x first. `First.D` is the second. Its collapse over two
points has order type **exactly ε₀** (`First.type_eq`).
-/

namespace LogicUnity.FoothillSystems.First
open Ordinal Set

abbrev ar : Unit → ℕ := fun _ => 2
/-- The smaller argument first. -/
def lt (X : Type) [LinearOrder X] (p q : Tm ar X) : Prop := p.v 0 < q.v 0 ∨ (p.v 0 = q.v 0 ∧ p.v 1 < q.v 1)
def D : Sys ar where
  lt X := lt X
  nat X Y _ _ f hf p q := by
    show _ ∨ _ ↔ (f _ < f _ ∨ (f _ = f _ ∧ f _ < f _))
    rw [hf.lt_iff_lt, hf.lt_iff_lt, hf.injective.eq_iff]
  tr X _ p q r h g := by
    rcases h with h | ⟨h, h'⟩ <;> rcases g with g | ⟨g, g'⟩
    · exact .inl (h.trans g)
    · exact .inl (g ▸ h)
    · exact .inl (h ▸ g)
    · exact .inr ⟨h.trans g, h'.trans g'⟩
  irr X _ p h := by rcases h with h | ⟨-, h⟩ <;> exact lt_irrefl _ h
  tot X _ p q := by
    rcases lt_trichotomy (p.v 0) (q.v 0) with h | h | h
    · exact .inl (.inl h)
    · rcases lt_trichotomy (p.v 1) (q.v 1) with g | g | g
      · exact .inl (.inr ⟨h, g⟩)
      · refine .inr (.inl ?_)
        obtain ⟨⟨⟩, v, sv⟩ := p; obtain ⟨⟨⟩, w, sw⟩ := q
        have : v = w := funext fun i => by fin_cases i; exacts [h, g]
        subst this; rfl
      · exact .inr (.inr (.inr ⟨h.symm, g⟩))
    · exact .inr (.inr (.inl h))
theorem mono : Mono D ℕ := by
  rintro ⟨⟩ v w hv hw i h1 h2
  fin_cases i
  · exact .inl h2
  · exact .inr ⟨h1 0 (by decide), h2⟩
/-- The greatest argument does not decide: (1, 2) is above (0, 3). -/
theorem not_top : ¬ Top D ℕ := fun h => by
  have s1 : StrictMono (![0, 3] : Fin 2 → ℕ) := by decide
  have s2 : StrictMono (![1, 2] : Fin 2 → ℕ) := by decide
  have := h ⟨(), _, s1⟩ ⟨(), _, s2⟩ ⟨1, (by decide : ∀ j : Fin 2, (![1, 2] : Fin 2 → ℕ) j < 3)⟩
  rcases this with h | ⟨h, -⟩
  · exact absurd (show (1 : ℕ) < 0 from h) (by decide)
  · exact absurd (show (1 : ℕ) = 0 from h) (by decide)

section size
variable {E : Type} [LinearOrder E] (C : Col D (Fin 2) E)
include C

theorem wfE : WellFoundedLT E := C.wf ((wf_iff_mono D).2 mono)

/-- The term with arguments x < z. -/
def t {x z : E} (h : x < z) : E := C.th ⟨(), ![x, z], fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)⟩
theorem lt_t {x z : E} (h : x < z) : z < t C h := C.arg ⟨(), ![x, z], _⟩ (1 : Fin 2)
theorem t_lt {x z y w : E} (h : x < z) (g : y < w) (l : x < y ∨ x = y ∧ z < w) (hz : z < t C g) : t C h < t C g :=
  C.th_lt _ _ l fun i => by fin_cases i; exacts [h.trans hz, hz]
theorem cases_t (e : E) : (∃ i, e = C.at' i) ∨ ∃ x z, ∃ h : x < z, e = t C h := by
  rcases C.cases e with h | ⟨⟨⟨⟩, v, sv⟩, rfl⟩
  · exact .inl h
  · refine .inr ⟨v 0, v 1, sv (by decide), ?_⟩
    have : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
    unfold t; congr 2

variable [WellFoundedLT E]
/-- The rank. -/
noncomputable def r (_ : Col D (Fin 2) E) (e : E) : Ordinal.{0} := typein (α := E) (· < ·) e
theorem r_lt {a b : E} : r C a < r C b ↔ a < b := typein_lt_typein _
theorem r_le {a b : E} : r C a ≤ r C b ↔ a ≤ b := by rw [← not_lt, r_lt, not_lt]
theorem r_surj {o : Ordinal} {e : E} (h : o ≤ r C e) : ∃ e', r C e' = o := typein_surj _ (h.trans_lt (typein_lt_type _ e))
theorem r_le_of {e : E} {o : Ordinal} (h : ∀ e' < e, r C e' < o) : r C e ≤ o := by
  by_contra c
  obtain ⟨e', rfl⟩ := r_surj C (not_le.1 c).le
  exact lt_irrefl _ (h e' ((r_lt C).1 (not_le.1 c)))

/-! ### Upper bound -/
noncomputable def F (a b : Ordinal.{0}) : Ordinal.{0} := ω ^ ω ^ a * (b + 1)
omit C [WellFoundedLT E] [LinearOrder E] in
theorem F_big (a b : Ordinal.{0}) : b < F a b := (lt_add_one b).trans_le (le_mul_of_one_le_left (by simp) (Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)))
omit C [WellFoundedLT E] [LinearOrder E] in
theorem F_om (a b : Ordinal.{0}) : ω ≤ F a b := by
  calc ω = ω ^ (1 : Ordinal) := (opow_one _).symm
    _ ≤ ω ^ ω ^ a := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 (opow_pos _ omega0_pos))
    _ ≤ F a b := le_mul_of_one_le_right (by simp) (by simp)
omit C [WellFoundedLT E] [LinearOrder E] in
theorem F_lt {a b c d : Ordinal.{0}} (h : a < c) (g : b < F c d) : F a b < F c d := by
  have hM : ω ^ ω ^ a < ω ^ ω ^ c := (opow_lt_opow_iff_right one_lt_omega0).2 ((opow_lt_opow_iff_right one_lt_omega0).2 h)
  have p0 : 0 < ω ^ ω ^ a := opow_pos _ omega0_pos
  have q0 : ω ^ ω ^ c ≠ 0 := (opow_pos _ omega0_pos).ne'
  have e : F c d = ω ^ ω ^ a * F c d := by unfold F; rw [← mul_assoc, mul_omega0_opow_opow p0 hM]
  have lim : b + 1 < F c d := by
    exact (isSuccLimit_mul_left (isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne') (by simp)).add_one_lt g
  rw [e]; exact mul_lt_mul_of_pos_left lim p0

theorem r_zero : r C (C.at' 0) = 0 := le_antisymm (r_le_of C fun e' l => by
  obtain ⟨j, rfl⟩ | ⟨p, rfl⟩ := C.cases e'
  · exact absurd (C.at_lt.lt_iff_lt.1 l) (by simp)
  · exact absurd l (C.at_th _ _).asymm) zero_le
theorem r_at (i : Fin 2) : r C (C.at' i) < ω := by
  have a1 : r C (C.at' 1) ≤ 1 := r_le_of C fun e' l => by
    obtain ⟨j, rfl⟩ | ⟨p, rfl⟩ := C.cases e'
    · have : j = 0 := by have := C.at_lt.lt_iff_lt.1 l; omega
      subst this; rw [r_zero]; exact zero_lt_one
    · exact absurd l (C.at_th _ _).asymm
  fin_cases i
  · exact (r_zero C).trans_lt omega0_pos
  · exact a1.trans_lt one_lt_omega0
theorem r_th {x z : E} (h : x < z) : r C (t C h) ≤ F (r C x) (r C z) := by
  have : ∀ e : E, ∀ x z (h : x < z), e = t C h → r C e ≤ F (r C x) (r C z) := fun e => by
    induction e using WellFoundedLT.induction with
    | ind e ih =>
      rintro x z h rfl
      refine r_le_of C (C.gen {e' | e' < _ → r C e' < _} (fun i _ => (r_at C i).trans_le (F_om _ _)) fun q hq l => ?_)
      · obtain ⟨i, e⟩ | ⟨y, w, g, e⟩ := cases_t C (C.th q)
        · exact absurd (e ▸ C.at_th i q) (lt_irrefl _)
        · have hy : y < t C h := (g.trans (lt_t C g)).trans (e ▸ l)
          have hw : w < t C h := (lt_t C g).trans (e ▸ l)
          have l' : t C g < t C h := e ▸ l
          have qw : r C w < F (r C x) (r C z) := by
            have e2 := C.th_inj e
            subst e2
            exact hq (1 : Fin 2) hw
          rw [e]
          rcases C.lt_iff.1 l' with ⟨h1, -⟩ | ⟨i, hi⟩
          · refine (ih _ l' y w g rfl).trans_lt ?_
            rcases h1 with h1 | ⟨h1, h2⟩
            · exact F_lt ((r_lt C).2 h1) qw
            · have h1 : y = x := h1
              subst h1
              exact mul_lt_mul_of_pos_left (by rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one]; exact Order.succ_lt_succ ((r_lt C).2 h2)) (opow_pos _ omega0_pos)
          · have : t C g ≤ z := by fin_cases i; exacts [hi.trans h.le, hi]
            exact ((r_le C).2 this).trans_lt (F_big _ _)
  exact this _ x z h rfl
omit C [WellFoundedLT E] [LinearOrder E] in
open scoped Ordinal in
theorem eps_opow {a : Ordinal.{0}} (h : a < ε₀) : ω ^ a < ε₀ := by
  rw [← omega0_opow_epsilon 0]; exact (opow_lt_opow_iff_right one_lt_omega0).2 h
omit C [WellFoundedLT E] [LinearOrder E] in
open scoped Ordinal in
theorem lt_opow_self {a : Ordinal.{0}} (h : a < ε₀) : a < ω ^ a := by
  by_contra c; exact absurd (epsilon_zero_le_of_omega0_opow_le (not_lt.1 c)) h.not_ge
open scoped Ordinal in
/-- **All ranks are below ε₀.** -/
theorem r_eps (e : E) : r C e < ε₀ := by
  refine C.gen {e | r C e < ε₀} (fun i => (r_at C i).trans (omega0_lt_epsilon 0)) (fun p hp => ?_) e
  obtain ⟨i, e⟩ | ⟨x, z, h, e⟩ := cases_t C (C.th p)
  · exact absurd (e ▸ C.at_th i p) (lt_irrefl _)
  · have e2 := C.th_inj e
    subst e2
    have hx : r C x < ε₀ := hp (0 : Fin 2)
    have hz : r C z < ε₀ := hp (1 : Fin 2)
    refine (r_th C h).trans_lt ?_
    have pr := isPrincipal_mul_omega0_opow_opow ε₀
    rw [omega0_opow_epsilon, omega0_opow_epsilon] at pr
    have h1 : r C z + 1 < ε₀ := by
      have := (isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos 0).ne').add_one_lt (show r C z < ω ^ ε₀ by rwa [omega0_opow_epsilon])
      rwa [omega0_opow_epsilon] at this
    exact pr (eps_opow (eps_opow hx)) h1

/-! ### Lower bound -/
/-- Step constants. -/
noncomputable def M (a : Ordinal.{0}) : Ordinal.{0} := ω ^ ω ^ a
omit C [WellFoundedLT E] [LinearOrder E] in
theorem M_pos (a : Ordinal.{0}) : 0 < M a := opow_pos _ omega0_pos
omit C [WellFoundedLT E] [LinearOrder E] in
theorem M_lt {a b : Ordinal.{0}} (h : a < b) : M a < M b := (opow_lt_opow_iff_right one_lt_omega0).2 ((opow_lt_opow_iff_right one_lt_omega0).2 h)
omit C [WellFoundedLT E] [LinearOrder E] in
theorem M_pow (a : Ordinal.{0}) (n : ℕ) : M a ^ n = ω ^ (ω ^ a * n) := by rw [opow_mul, opow_natCast]; rfl
omit C [WellFoundedLT E] [LinearOrder E] in
open scoped Ordinal in
theorem lt_M {a : Ordinal.{0}} (h : a < ε₀) : a + 1 < M a := by
  have h1 := lt_opow_self h
  have h2 := lt_opow_self (eps_opow h)
  exact (isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne').add_one_lt (h1.trans h2)
omit C [WellFoundedLT E] [LinearOrder E] in
theorem one_add_le (a : Ordinal.{0}) : 1 + a ≤ a + 1 := by
  rcases lt_or_ge a ω with h | h
  · obtain ⟨n, rfl⟩ := lt_omega0.1 h
    exact_mod_cast (Nat.add_comm 1 n).le
  · rw [one_add_of_omega0_le h]; exact (lt_add_one a).le
omit C [WellFoundedLT E] [LinearOrder E] in
theorem absorb {c a d : Ordinal.{0}} (h : c < M a) (hd : 1 ≤ d) : c + M a * d = M a * d := by
  obtain ⟨d', rfl⟩ := exists_add_of_le hd
  rw [mul_add, mul_one, ← add_assoc, show c + M a = M a from add_omega0_opow h]

omit C [WellFoundedLT E] [LinearOrder E] in
/-- Below K + M a there is always a smaller step constant. -/
theorem reach {K R a : Ordinal.{0}} (ha : a ≠ 0) (h1 : K ≤ R) (h2 : R < K + M a) : ∃ a' < a, ∃ n : ℕ, R < K + M a' ^ n := by
  obtain ⟨ρ, rfl⟩ := exists_add_of_le h1
  have h2 : ρ < M a := lt_of_add_lt_add_left h2
  obtain ⟨ζ, hζ, k, hk⟩ := (lt_omega0_opow (opow_pos _ omega0_pos).ne').1 h2
  obtain ⟨a', ha', n, hn⟩ := (lt_omega0_opow ha).1 hζ
  refine ⟨a', ha', n, ?_⟩
  have : ρ < M a' ^ n := by rw [M_pow]; exact hk.trans (opow_mul_lt_opow (natCast_lt_omega0 k) hn)
  gcongr

theorem low : ∀ a x, r C x = 1 + a → ∀ δ, 1 ≤ δ → ∀ z (h : x < z), 1 + a + δ ≤ r C z → M a * δ ≤ r C (t C h) := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a iha =>
  intro x hx δ
  induction δ using WellFoundedLT.induction with
  | ind δ ihδ =>
  intro hδ z h hz
  have x0 : C.at' 0 < x := (r_lt C).1 (by rw [hx, r_zero]; exact zero_lt_one.trans_le le_self_add)
  have aeps : a < ε_ 0 := lt_of_le_of_lt le_add_self (hx ▸ r_eps C x)
  -- smaller second arguments
  have sub : ∀ δ' < δ, 1 ≤ δ' → ∃ z', ∃ h' : x < z', M a * δ' ≤ r C (t C h') ∧ t C h' < t C h := fun δ' l l1 => by
    obtain ⟨z', hz'⟩ := r_surj C (o := 1 + a + δ') (e := z) (le_trans (by gcongr) hz)
    have h' : x < z' := (r_lt C).1 (by rw [hx, hz']; exact lt_add_of_pos_right _ (zero_lt_one.trans_le l1))
    have l' : z' < z := (r_lt C).1 (lt_of_lt_of_le (by rw [hz']; gcongr) hz)
    exact ⟨z', h', ihδ δ' l l1 z' h' hz'.ge, t_lt C h' h (.inr ⟨rfl, l'⟩) (l'.trans (lt_t C h))⟩
  rcases zero_or_succ_or_isSuccLimit δ with rfl | ⟨δ0, rfl⟩ | lim
  · exact absurd hδ (by simp)
  · set K := M a * δ0 with hK
    rw [mul_succ]
    have abs : ∀ a' < a, 1 ≤ δ0 → 1 + a' + K = K := fun a' l l1 => absorb ((one_add_le a').trans_lt ((Order.add_one_le_iff.2 l).trans_lt ((lt_add_one a).trans (lt_M aeps)))) l1
    -- the start
    have start : ∃ w, x ≤ w ∧ w < t C h ∧ K ≤ r C w ∧ ∀ a' < a, 1 + a' + (K + 1) ≤ r C w := by
      rcases lt_or_ge δ0 1 with l | l
      · have : δ0 = 0 := by simpa using l
        have hK0 : K = 0 := by rw [hK, this, mul_zero]
        refine ⟨x, le_rfl, h.trans (lt_t C h), hK0 ▸ zero_le, fun a' l => ?_⟩
        rw [hK0, zero_add, hx, add_assoc]; gcongr; exact Order.add_one_le_iff.2 l
      · obtain ⟨z', h', h1, h2⟩ := sub δ0 (Order.lt_succ δ0) l
        have xw : x < t C h' := h'.trans (lt_t C h')
        have h3 : K + 1 ≤ r C (t C (x0.trans xw)) := Order.add_one_le_iff.2 (h1.trans_lt ((r_lt C).2 (lt_t C _)))
        refine ⟨t C (x0.trans xw), (xw.trans (lt_t C _)).le, t_lt C _ h (.inl x0) h2, le_self_add.trans h3, fun a' l' => ?_⟩
        rw [← add_assoc, abs a' l' l]; exact h3
    obtain ⟨w0, s1, s2, s3, s4⟩ := start
    by_contra c
    have c := not_le.1 c
    have s5 : K ≤ r C (t C h) := s3.trans ((r_le C).2 s2.le)
    by_cases ha : a = 0
    · subst ha
      have run : ∀ n : ℕ, ∃ w, x ≤ w ∧ w < t C h ∧ K + n ≤ r C w := fun n => by
        induction n with
        | zero => exact ⟨w0, s1, s2, by simpa using s3⟩
        | succ n ih =>
          obtain ⟨w, w1, w2, w3⟩ := ih
          have g := x0.trans_le w1
          refine ⟨t C g, w1.trans (lt_t C g).le, t_lt C g h (.inl x0) w2, ?_⟩
          rw [Nat.cast_succ, ← add_assoc]; exact Order.add_one_le_iff.2 (w3.trans_lt ((r_lt C).2 (lt_t C g)))
      obtain ⟨ρ, hρ⟩ := exists_add_of_le s5
      rw [hρ] at c
      have c : ρ < ω := by have := lt_of_add_lt_add_left c; simpa [M] using this
      obtain ⟨n, rfl⟩ := lt_omega0.1 c
      obtain ⟨w, -, w2, w3⟩ := run n
      exact absurd ((r_lt C).2 w2) (hρ ▸ w3).not_gt
    · obtain ⟨a', l, n, c⟩ := reach ha s5 c
      obtain ⟨y, hy⟩ := r_surj C (o := 1 + a') (e := x) (by rw [hx]; gcongr)
      have yx : y < x := (r_lt C).1 (by rw [hy, hx]; gcongr)
      have a'eps := l.trans aeps
      have run : ∀ n : ℕ, ∃ w, x ≤ w ∧ w < t C h ∧ 1 + a' + (K + M a' ^ n) ≤ r C w := fun n => by
        induction n with
        | zero => exact ⟨w0, s1, s2, by simpa using s4 a' l⟩
        | succ n ih =>
          obtain ⟨w, w1, w2, w3⟩ := ih
          have g := yx.trans_le w1
          have p1 : 1 ≤ M a' ^ n := Order.one_le_iff_pos.2 (by rw [M_pow]; exact opow_pos _ omega0_pos)
          have := iha a' l y hy (K + M a' ^ n) (p1.trans le_add_self) w g w3
          have e1 : M a' * (K + M a' ^ n) = K + M a' ^ (n + 1) := by
            rw [mul_add, hK, ← mul_assoc, show M a' * M a = M a from mul_omega0_opow_opow (M_pos a') (M_lt l), pow_succ']
          have e2 : 1 + a' + (K + M a' ^ (n + 1)) = K + M a' ^ (n + 1) := by
            rcases lt_or_ge δ0 1 with l1 | l1
            · have : δ0 = 0 := by simpa using l1
              rw [hK, this, mul_zero, zero_add, M_pow]
              refine add_omega0_opow (((one_add_le a').trans_lt (lt_M a'eps)).trans_le ?_)
              refine opow_le_opow_right omega0_pos (le_mul_of_one_le_right (by simp) ?_)
              exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
            · rw [← add_assoc, abs a' l l1]
          exact ⟨t C g, w1.trans (lt_t C g).le, t_lt C g h (.inl yx) w2, by rw [e2, ← e1]; exact this⟩
      obtain ⟨w, -, w2, w3⟩ := run n
      exact absurd (c.trans_le (le_add_self.trans w3)) ((r_lt C).2 w2).asymm
  · refine (mul_le_iff_of_isSuccLimit lim).2 fun δ' l => ?_
    rcases lt_or_ge δ' 1 with l1 | l1
    · have : δ' = 0 := by simpa using l1
      rw [this, mul_zero]; exact zero_le
    · obtain ⟨z', h', h1, h2⟩ := sub δ' l l1
      exact h1.trans ((r_le C).2 h2.le)

open scoped Ordinal in
/-- **The collapse has type ε₀.** -/
theorem type_eq : typeLT E = ε₀ := by
  refine le_antisymm (not_lt.1 fun c => ?_) (not_lt.1 fun c => ?_)
  · obtain ⟨e, he⟩ := typein_surj (α := E) (· < ·) c
    exact absurd (r_eps C e) (by rw [show r C e = ε₀ from he]; exact lt_irrefl _)
  · have step : ∀ o < typeLT E, ω ^ o < typeLT E := fun o ho => by
      obtain ⟨e, he⟩ := typein_surj (α := E) (· < ·) ho
      have he : r C e = o := he
      have : ∃ x, C.at' 0 < x ∧ e < x := by
        by_cases h : C.at' 0 < e
        · exact ⟨t C h, h.trans (lt_t C h), lt_t C h⟩
        · exact ⟨C.at' 1, C.at_lt (by decide), (not_lt.1 h).trans_lt (C.at_lt (by decide))⟩
      obtain ⟨x, h0, h1⟩ := this
      obtain ⟨a, ha⟩ := exists_add_of_le (Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le ((r_lt C).2 h0)))
      have oa : o ≤ a := by
        by_contra c
        have h2 : r C x ≤ o := by
          rw [ha]; exact (one_add_le a).trans (Order.add_one_le_iff.2 (not_le.1 c))
        exact absurd ((r_lt C).2 h1) (he ▸ h2).not_gt
      have h2 := low C a x ha 1 le_rfl (t C h0) (lt_t C h0) (by rw [← ha]; exact Order.add_one_le_iff.2 ((r_lt C).2 (lt_t C h0)))
      rw [mul_one] at h2
      calc ω ^ o ≤ ω ^ ω ^ a := opow_le_opow_right omega0_pos (oa.trans (right_le_opow a one_lt_omega0))
        _ ≤ _ := h2
        _ < _ := typein_lt_type _ _
    obtain ⟨n, hn⟩ := lt_epsilon_zero.1 c
    have : ∀ n : ℕ, (fun a : Ordinal.{0} => ω ^ a)^[n] 0 < typeLT E := fun n => by
      induction n with
      | zero => exact lt_of_le_of_lt zero_le (typein_lt_type (α := E) (· < ·) (C.at' 0))
      | succ n ih => rw [Function.iterate_succ_apply']; exact step _ ih
    exact lt_asymm hn (this n)
end size

open scoped Ordinal in
/-- **There is a system with one constructor whose collapse over two points has type exactly ε₀.** -/
theorem exists_eps : ∃ (E : Type) (_ : LinearOrder E) (_ : WellFoundedLT E), Nonempty (Col D (Fin 2) E) ∧ typeLT E = ε₀ := by
  obtain ⟨E, _, ⟨C⟩⟩ := exists_col D ((wf_iff_mono D).2 mono) (Fin 2)
  haveI := wfE C
  exact ⟨E, inferInstance, inferInstance, ⟨C⟩, type_eq C⟩
/-! ### One constructor with two arguments: ω or ε₀ -/

/-- The greater argument first. -/
def ltL (X : Type) [LinearOrder X] (p q : Tm ar X) : Prop := p.v 1 < q.v 1 ∨ (p.v 1 = q.v 1 ∧ p.v 0 < q.v 0)

theorem s03 : StrictMono (![0, 3] : Fin 2 → ℕ) := by decide
theorem s12 : StrictMono (![1, 2] : Fin 2 → ℕ) := by decide

/-- **There are exactly two systems** with one constructor of two arguments that keep well-orders. One comparison, (0, 3) with (1, 2), decides. -/
theorem two_systems (D' : Sys ar) (h : Mono D' ℕ) : (∀ (X : Type) [LinearOrder X] (p q : Tm ar X), D'.lt X p q ↔ lt X p q) ∨ ∀ (X : Type) [LinearOrder X] (p q : Tm ar X), D'.lt X p q ↔ ltL X p q := by
  have hM : ∀ (X : Type) [LinearOrder X], Mono D' X := fun X _ => (up_iff_mono D' X).1 (up_of_nat ((up_iff_mono D' ℕ).2 h) X)
  have of_le : ∀ (X : Type) [LinearOrder X] (p q : Tm ar X), p.v 0 ≤ q.v 0 → p.v 1 ≤ q.v 1 → p.v 0 < q.v 0 ∨ p.v 1 < q.v 1 → D'.lt X p q := by
    rintro X _ ⟨⟨⟩, v, sv⟩ ⟨⟨⟩, w, sw⟩ h0 h1 hs
    refine ((hM X).le sv sw fun i => by fin_cases i; exacts [h0, h1]).resolve_left ?_
    rintro rfl; exact hs.elim (lt_irrefl _) (lt_irrefl _)
  have sq : ∀ (X : Type) [LinearOrder X] (p q : Tm ar X), p.v 0 < q.v 0 → q.v 1 < p.v 1 → (D'.lt X p q ↔ D'.lt ℕ ⟨(), _, s03⟩ ⟨(), _, s12⟩) ∧ (D'.lt X q p ↔ D'.lt ℕ ⟨(), _, s12⟩ ⟨(), _, s03⟩) := by
    rintro X _ ⟨⟨⟩, v, sv⟩ ⟨⟨⟩, w, sw⟩ h0 h1
    have h0 : v 0 < w 0 := h0
    have h1 : w 1 < v 1 := h1
    have h2 : w 0 < w 1 := sw (show (0 : Fin 2) < 1 by decide)
    have a : ∀ i j : Fin 2, v i < w j ↔ (![0, 3] : Fin 2 → ℕ) i < (![1, 2] : Fin 2 → ℕ) j := fun i j => by
      fin_cases i <;> fin_cases j
      · exact iff_of_true h0 (by decide)
      · exact iff_of_true (h0.trans h2) (by decide)
      · exact iff_of_false (h2.trans h1).asymm (by decide)
      · exact iff_of_false h1.asymm (by decide)
    have b : ∀ i j : Fin 2, w j < v i ↔ (![1, 2] : Fin 2 → ℕ) j < (![0, 3] : Fin 2 → ℕ) i := fun i j => by
      fin_cases i <;> fin_cases j
      · exact iff_of_false h0.asymm (by decide)
      · exact iff_of_false (h0.trans h2).asymm (by decide)
      · exact iff_of_true (h2.trans h1) (by decide)
      · exact iff_of_true h1 (by decide)
    exact ⟨D'.pattern sv sw s03 s12 a b, D'.pattern sw sv s12 s03 (fun i j => b j i) fun i j => a j i⟩
  -- a total relation inside an asymmetric one is all of it
  have up : ∀ (X : Type) [LinearOrder X] (R : Tm ar X → Tm ar X → Prop), (∀ p q, R p q → D'.lt X p q) → (∀ p q, R p q ∨ p = q ∨ R q p) → ∀ p q, D'.lt X p q ↔ R p q := fun X _ R h1 h2 p q => by
    refine ⟨fun l => ?_, h1 p q⟩
    rcases h2 p q with r | rfl | r
    · exact r
    · exact absurd l (D'.irr X _)
    · exact absurd (D'.tr X _ _ _ l (h1 _ _ r)) (D'.irr X _)
  by_cases c : D'.lt ℕ ⟨(), _, s03⟩ ⟨(), _, s12⟩
  · left; intro X _
    refine up X _ (fun p q l => ?_) (D.tot X)
    rcases l with l | ⟨l, l'⟩
    · rcases le_or_gt (p.v 1) (q.v 1) with g | g
      · exact of_le X p q l.le g (.inl l)
      · exact (sq X p q l g).1.2 c
    · exact of_le X p q l.le l'.le (.inr l')
  · right; intro X _
    have c : D'.lt ℕ ⟨(), _, s12⟩ ⟨(), _, s03⟩ := by
      rcases D'.tot ℕ ⟨(), _, s03⟩ ⟨(), _, s12⟩ with l | l | l
      · exact absurd l c
      · have := congrArg (fun p : Tm ar ℕ => p.v 0) l
        exact absurd (show (0 : ℕ) = 1 from this) (by decide)
      · exact l
    refine up X _ (fun p q l => ?_) fun p q => ?_
    · rcases l with l | ⟨l, l'⟩
      · rcases le_or_gt (p.v 0) (q.v 0) with g | g
        · exact of_le X p q g l.le (.inr l)
        · exact (sq X q p g l).2.2 c
      · exact of_le X p q l'.le l.le (.inl l')
    · rcases lt_trichotomy (p.v 1) (q.v 1) with h | h | h
      · exact .inl (.inl h)
      · rcases lt_trichotomy (p.v 0) (q.v 0) with g | g | g
        · exact .inl (.inr ⟨h, g⟩)
        · refine .inr (.inl ?_)
          obtain ⟨⟨⟩, v, sv⟩ := p; obtain ⟨⟨⟩, w, sw⟩ := q
          have : v = w := funext fun i => by fin_cases i; exacts [g, h]
          subst this; rfl
        · exact .inr (.inr (.inr ⟨h.symm, g⟩))
      · exact .inr (.inr (.inl h))

/-- If the greater argument comes first, the collapse over two points has type ω. -/
theorem type_last {D' : Sys ar} (h : ∀ (X : Type) [LinearOrder X] (p q : Tm ar X), D'.lt X p q ↔ ltL X p q) {E : Type} [LinearOrder E] [WellFoundedLT E] (C : Col D' (Fin 2) E) : typeLT E = ω := by
  have fin : ∀ e : E, (Iic e).Finite := fun e => by
    induction e using WellFoundedLT.induction with
    | ind e ih =>
      have fa : (range C.at').Finite := finite_range _
      obtain ⟨i, rfl⟩ | ⟨p, rfl⟩ := C.cases e
      · refine fa.subset fun e' l => ?_
        obtain ⟨j, rfl⟩ | ⟨q, rfl⟩ := C.cases e'
        · exact ⟨j, rfl⟩
        · exact absurd (C.at_th i q) (not_lt.2 l)
      · have f1 := ih _ (C.arg p (1 : Fin 2))
        have f2 : {q : Tm ar E | q.v 0 ∈ Iic (p.v 1) ∧ q.v 1 ∈ Iic (p.v 1)}.Finite := by
          refine Finite.of_injOn (f := fun q : Tm ar E => (q.v 0, q.v 1)) (t := Iic (p.v 1) ×ˢ Iic (p.v 1)) (fun q hq => hq) ?_ (f1.prod f1)
          rintro ⟨⟨⟩, v, sv⟩ - ⟨⟨⟩, w, sw⟩ - e
          have e := Prod.mk.inj e
          have : v = w := funext fun i => by fin_cases i; exacts [e.1, e.2]
          subst this; rfl
        refine ((fa.union f1).union (f2.image C.th)).subset fun e' l => ?_
        obtain ⟨j, rfl⟩ | ⟨q, rfl⟩ := C.cases e'
        · exact .inl (.inl ⟨j, rfl⟩)
        · have hq : q.v 0 < q.v 1 := q.sm (show (0 : Fin 2) < 1 by decide)
          have key : q.v 1 ≤ p.v 1 → C.th q ∈ (range C.at' ∪ Iic (p.v 1)) ∪ C.th '' {q : Tm ar E | q.v 0 ∈ Iic (p.v 1) ∧ q.v 1 ∈ Iic (p.v 1)} :=
            fun g => .inr ⟨q, ⟨hq.le.trans g, g⟩, rfl⟩
          rcases (show C.th q ≤ C.th p from l).lt_or_eq with l | l
          · rcases C.lt_iff.1 l with ⟨g, -⟩ | ⟨i, g⟩
            · rcases (h E q p).1 g with g | ⟨g, -⟩
              · exact key g.le
              · exact key g.le
            · refine .inl (.inr (g.trans ?_))
              fin_cases i
              · exact (p.sm (show (0 : Fin 2) < 1 by decide)).le
              · exact le_rfl
          · exact key (C.th_inj l ▸ le_rfl)
  have r_fin : ∀ e : E, typein (α := E) (· < ·) e < ω := fun e => by
    by_contra c
    obtain ⟨e', he⟩ := typein_surj (α := E) (· < ·) ((not_lt.1 c).trans_lt (typein_lt_type _ e))
    -- infinitely many below e'
    have : ∀ n : ℕ, ∃ d : E, typein (α := E) (· < ·) d = n := fun n => typein_surj _ ((natCast_lt_omega0 n).trans (he ▸ typein_lt_type _ e'))
    choose d hd using this
    refine (infinite_range_of_injective (f := d) fun m n e => ?_) ((fin e').subset ?_)
    · have := hd m; rw [e, hd n] at this; exact_mod_cast this.symm
    · rintro _ ⟨n, rfl⟩
      exact ((typein_lt_typein (α := E) (· < ·)).1 (by rw [hd n, he]; exact natCast_lt_omega0 n)).le
  refine le_antisymm (not_lt.1 fun c => ?_) (not_lt.1 fun c => ?_)
  · obtain ⟨e, he⟩ := typein_surj (α := E) (· < ·) c
    exact absurd (r_fin e) (he ▸ lt_irrefl _)
  · obtain ⟨n, hn⟩ := lt_omega0.1 c
    have run : ∀ n : ℕ, ∃ e : E, C.at' 0 < e ∧ (n : Ordinal) ≤ typein (α := E) (· < ·) e := fun n => by
      induction n with
      | zero => exact ⟨C.at' 1, C.at_lt (by decide), by simp⟩
      | succ n ih =>
        obtain ⟨e, h0, h1⟩ := ih
        let p : Tm ar E := ⟨(), ![C.at' 0, e], fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact h0 | exact absurd hij (by decide)⟩
        have : e < C.th p := C.arg p (1 : Fin 2)
        refine ⟨C.th p, h0.trans this, ?_⟩
        rw [Nat.cast_succ]; exact Order.add_one_le_iff.2 (h1.trans_lt ((typein_lt_typein (α := E) (· < ·)).2 this))
    obtain ⟨e, -, he⟩ := run n
    exact absurd (typein_lt_type (α := E) (· < ·) e) (hn ▸ he).not_gt

open scoped Ordinal in
/-- **ω or ε₀, and nothing else.** One constructor with two arguments, a system that keeps well-orders: its collapse over two points has type ω or ε₀. -/
theorem jump (D' : Sys ar) (h : Mono D' ℕ) {E : Type} [LinearOrder E] (C : Col D' (Fin 2) E) : ∃ _ : WellFoundedLT E, typeLT E = ω ∨ typeLT E = ε₀ := by
  haveI : WellFoundedLT E := C.wf ((wf_iff_mono D').2 h)
  refine ⟨inferInstance, ?_⟩
  rcases two_systems D' h with e | e
  · right
    let C' : Col D (Fin 2) E := { C with th_lt := fun p q l => C.th_lt p q ((e E p q).2 l) }
    exact type_eq C'
  · exact .inl (type_last e C)

end LogicUnity.FoothillSystems.First
#print axioms LogicUnity.FoothillSystems.First.jump
#print axioms LogicUnity.FoothillSystems.First.exists_eps
