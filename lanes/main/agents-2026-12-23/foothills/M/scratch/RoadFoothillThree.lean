import RoadFoothillEpsilon

/-!
# One constructor with three arguments

Terms (x, y, z) with x < y < z. The systems that keep well-orders compare the arguments in a fixed order of priority (`Lex3.D`; six of them). Collapses over three points:
compare z first: ω (`type_last`); y first: ε₀ (`type_mid1`, `type_mid2`); **x, then z, then y: exactly Γ₀** (`type_gamma`); x, then y, then z: more than Γ₀ (`Smallest.gamma_lt_type`).
-/

namespace LogicUnity.FoothillSystems.Lex3
open Ordinal Set

abbrev ar : Unit → ℕ := fun _ => 3
/-- Compare argument a, then b, then c. -/
def lt (a b c : Fin 3) (X : Type) [LinearOrder X] (p q : Tm ar X) : Prop := p.v a < q.v a ∨ (p.v a = q.v a ∧ (p.v b < q.v b ∨ (p.v b = q.v b ∧ p.v c < q.v c)))
def D (a b c : Fin 3) (h : ∀ i, i = a ∨ i = b ∨ i = c) : Sys ar where
  lt X := lt a b c X
  nat X Y _ _ f hf p q := by
    show _ ∨ _ ↔ (f _ < f _ ∨ (f _ = f _ ∧ (f _ < f _ ∨ (f _ = f _ ∧ f _ < f _))))
    rw [hf.lt_iff_lt, hf.lt_iff_lt, hf.lt_iff_lt, hf.injective.eq_iff, hf.injective.eq_iff]
  tr X _ p q r h g := by
    rcases h with h | ⟨h, h' | ⟨h', h''⟩⟩ <;> rcases g with g | ⟨g, g' | ⟨g', g''⟩⟩
    · exact .inl (h.trans g)
    · exact .inl (g ▸ h)
    · exact .inl (g ▸ h)
    · exact .inl (h ▸ g)
    · exact .inr ⟨h.trans g, .inl (h'.trans g')⟩
    · exact .inr ⟨h.trans g, .inl (g' ▸ h')⟩
    · exact .inl (h ▸ g)
    · exact .inr ⟨h.trans g, .inl (h' ▸ g')⟩
    · exact .inr ⟨h.trans g, .inr ⟨h'.trans g', h''.trans g''⟩⟩
  irr X _ p h := by rcases h with h | ⟨-, h | ⟨-, h⟩⟩ <;> exact lt_irrefl _ h
  tot X _ p q := by
    rcases lt_trichotomy (p.v a) (q.v a) with h1 | h1 | h1
    · exact .inl (.inl h1)
    · rcases lt_trichotomy (p.v b) (q.v b) with h2 | h2 | h2
      · exact .inl (.inr ⟨h1, .inl h2⟩)
      · rcases lt_trichotomy (p.v c) (q.v c) with h3 | h3 | h3
        · exact .inl (.inr ⟨h1, .inr ⟨h2, h3⟩⟩)
        · refine .inr (.inl ?_)
          obtain ⟨⟨⟩, v, sv⟩ := p; obtain ⟨⟨⟩, w, sw⟩ := q
          have : v = w := funext fun i => by rcases h i with rfl | rfl | rfl; exacts [h1, h2, h3]
          subst this; rfl
        · exact .inr (.inr (.inr ⟨h1.symm, .inr ⟨h2.symm, h3⟩⟩))
      · exact .inr (.inr (.inr ⟨h1.symm, .inl h2⟩))
    · exact .inr (.inr (.inl h1))
variable {a b c : Fin 3} {h : ∀ i, i = a ∨ i = b ∨ i = c}
theorem mono : Mono (D a b c h) ℕ := by
  rintro ⟨⟩ v w hv hw i h1 h2
  have e : ∀ j, v j = w j ∨ v j < w j := fun j => by
    by_cases c : j = i
    · subst c; exact .inr h2
    · exact .inl (h1 j c)
  rcases e a with ha | ha
  · rcases e b with hb | hb
    · refine .inr ⟨ha, .inr ⟨hb, ?_⟩⟩
      rcases h i with rfl | rfl | rfl
      · exact absurd ha h2.ne
      · exact absurd hb h2.ne
      · exact h2
    · exact .inr ⟨ha, .inl hb⟩
  · exact .inl ha
theorem keeps (X : Type) [LinearOrder X] [WellFoundedLT X] : (D a b c h).Wf X := (wf_iff_mono _).2 mono X

section
variable {E : Type} [LinearOrder E] (C : Col (D a b c h) (Fin 3) E)
include C
theorem wfE : WellFoundedLT E := C.wf keeps

/-- The term with arguments x < y < z. -/
def t {x y z : E} (h1 : x < y) (h2 : y < z) : E := C.th ⟨(), ![x, y, z], fun i j hij => by
  fin_cases i <;> fin_cases j <;> first | exact h1 | exact h2 | exact h1.trans h2 | exact absurd hij (by decide)⟩
theorem lt_t {x y z : E} (h1 : x < y) (h2 : y < z) : z < t C h1 h2 := C.arg ⟨(), ![x, y, z], _⟩ (2 : Fin 3)
theorem cases_t (e : E) : (∃ i, e = C.at' i) ∨ ∃ x y z, ∃ (h1 : x < y) (h2 : y < z), e = t C h1 h2 := by
  rcases C.cases e with h | ⟨⟨⟨⟩, v, sv⟩, rfl⟩
  · exact .inl h
  · refine .inr ⟨v 0, v 1, v 2, sv (by decide), sv (by decide), ?_⟩
    have : v = ![v 0, v 1, v 2] := funext fun i => by fin_cases i <;> rfl
    unfold t; congr 2
theorem t_lt {x y z x' y' z' : E} (h1 : x < y) (h2 : y < z) (g1 : x' < y') (g2 : y' < z')
    (l : (![x, y, z] : Fin 3 → E) a < (![x', y', z'] : Fin 3 → E) a ∨ ((![x, y, z] : Fin 3 → E) a = (![x', y', z'] : Fin 3 → E) a ∧ ((![x, y, z] : Fin 3 → E) b < (![x', y', z'] : Fin 3 → E) b ∨
      ((![x, y, z] : Fin 3 → E) b = (![x', y', z'] : Fin 3 → E) b ∧ (![x, y, z] : Fin 3 → E) c < (![x', y', z'] : Fin 3 → E) c))))
    (hz : z < t C g1 g2) : t C h1 h2 < t C g1 g2 :=
  C.th_lt _ _ l fun i => by fin_cases i; exacts [(h1.trans h2).trans hz, h2.trans hz, hz]

variable [WellFoundedLT E]
noncomputable def r (_ : Col (D a b c h) (Fin 3) E) (e : E) : Ordinal.{0} := typein (α := E) (· < ·) e
theorem r_lt {d e : E} : r C d < r C e ↔ d < e := typein_lt_typein _
theorem r_le {d e : E} : r C d ≤ r C e ↔ d ≤ e := by rw [← not_lt, r_lt, not_lt]
theorem r_surj {o : Ordinal} {e : E} (h : o ≤ r C e) : ∃ e', r C e' = o := typein_surj _ (h.trans_lt (typein_lt_type _ e))
theorem r_le_of {e : E} {o : Ordinal} (h : ∀ e' < e, r C e' < o) : r C e ≤ o := by
  by_contra c
  obtain ⟨e', rfl⟩ := r_surj C (not_le.1 c).le
  exact lt_irrefl _ (h e' ((r_lt C).1 (not_le.1 c)))
theorem r_at (i : Fin 3) : r C (C.at' i) = i.1 := by
  have key : ∀ n : ℕ, ∀ i : Fin 3, i.1 = n → r C (C.at' i) = i.1 := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro i rfl
      refine le_antisymm (r_le_of C fun e' l => ?_) ?_
      · obtain ⟨j, rfl⟩ | ⟨p, rfl⟩ := C.cases e'
        · have l := C.at_lt.lt_iff_lt.1 l
          rw [ih _ l j rfl]; exact_mod_cast l
        · exact absurd l (C.at_th _ _).asymm
      · rcases Nat.eq_zero_or_pos i.1 with h0 | h0
        · rw [h0]; simp
        · let j : Fin 3 := ⟨i.1 - 1, by omega⟩
          have l : j < i := Fin.lt_def.2 (by show i.1 - 1 < i.1; omega)
          have h1 := (r_lt C).2 (C.at_lt l)
          rw [ih j.1 l j rfl] at h1
          have h2 := Order.add_one_le_iff.2 h1
          have : ((j.1 : ℕ) : Ordinal.{0}) + 1 = (i.1 : ℕ) := by
            rw [← Nat.cast_succ]; congr 1; show i.1 - 1 + 1 = i.1; omega
          rwa [this] at h2
  exact key _ i rfl

/-- **Upper bounds.** A function on ranks that respects the rule bounds the ranks. -/
theorem r_bound (F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) (hz : ∀ x y z, x < y → y < z → z < F x y z) (h3 : ∀ x y z, x < y → y < z → 3 ≤ F x y z)
    (hF : ∀ x y z x' y' z', x < y → y < z → x' < y' → y' < z' → z < F x' y' z' →
      ((![x, y, z] : Fin 3 → Ordinal) a < (![x', y', z'] : Fin 3 → Ordinal) a ∨ ((![x, y, z] : Fin 3 → Ordinal) a = (![x', y', z'] : Fin 3 → Ordinal) a ∧ ((![x, y, z] : Fin 3 → Ordinal) b < (![x', y', z'] : Fin 3 → Ordinal) b ∨
      ((![x, y, z] : Fin 3 → Ordinal) b = (![x', y', z'] : Fin 3 → Ordinal) b ∧ (![x, y, z] : Fin 3 → Ordinal) c < (![x', y', z'] : Fin 3 → Ordinal) c)))) → F x y z < F x' y' z')
    {x y z : E} (g1 : x < y) (g2 : y < z) : r C (t C g1 g2) ≤ F (r C x) (r C y) (r C z) := by
  have : ∀ e : E, ∀ x y z (g1 : x < y) (g2 : y < z), e = t C g1 g2 → r C e ≤ F (r C x) (r C y) (r C z) := fun e => by
    induction e using WellFoundedLT.induction with
    | ind e ih =>
      rintro x y z g1 g2 rfl
      have k1 := (r_lt C).2 g1
      have k2 := (r_lt C).2 g2
      refine r_le_of C (C.gen {e' | e' < _ → r C e' < _} (fun i _ => ?_) fun q hq l => ?_)
      · rw [r_at]; refine lt_of_lt_of_le ?_ (h3 _ _ _ k1 k2); exact_mod_cast i.2
      · obtain ⟨i, e⟩ | ⟨x', y', z', g1', g2', e⟩ := cases_t C (C.th q)
        · exact absurd (e ▸ C.at_th i q) (lt_irrefl _)
        · have l' : t C g1' g2' < t C g1 g2 := e ▸ l
          have hw : z' < t C g1 g2 := (lt_t C g1' g2').trans l'
          have qw : r C z' < F (r C x) (r C y) (r C z) := by
            have e2 := C.th_inj e
            subst e2
            exact hq (2 : Fin 3) hw
          rw [e]
          rcases C.lt_iff.1 l' with ⟨k, -⟩ | ⟨i, hi⟩
          · refine (ih _ l' x' y' z' g1' g2' rfl).trans_lt (hF _ _ _ _ _ _ ((r_lt C).2 g1') ((r_lt C).2 g2') k1 k2 qw ?_)
            have ev : ∀ (x y z : E) (i : Fin 3), (![r C x, r C y, r C z] : Fin 3 → Ordinal) i = r C ((![x, y, z] : Fin 3 → E) i) := fun x y z i => by fin_cases i <;> rfl
            simp only [ev, r_lt]
            have ei : ∀ u v : E, r C u = r C v ↔ u = v := fun u v => (typein_injective (α := E) (· < ·)).eq_iff
            simp only [ei]
            exact k
          · have : t C g1' g2' ≤ z := by fin_cases i; exacts [hi.trans (g1.trans g2).le, hi.trans g2.le, hi]
            exact ((r_le C).2 this).trans_lt (hz _ _ _ k1 k2)
  exact this _ x y z g1 g2 rfl

/-- If the bound does not leave an ordinal o, the whole collapse has at most this type. -/
theorem type_le (F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) (hb : ∀ {x y z : E} (g1 : x < y) (g2 : y < z), r C (t C g1 g2) ≤ F (r C x) (r C y) (r C z))
    {o : Ordinal.{0}} (h3 : 3 ≤ o) (ho : ∀ x y z, x < o → y < o → z < o → F x y z < o) : typeLT E ≤ o := by
  have all : ∀ e, r C e < o := C.gen {e | r C e < o} (fun i => by
      show r C (C.at' i) < o
      rw [r_at]; refine lt_of_lt_of_le ?_ h3; exact_mod_cast i.2) fun p hp => by
    obtain ⟨i, e⟩ | ⟨x, y, z, g1, g2, e⟩ := cases_t C (C.th p)
    · exact absurd (e ▸ C.at_th i p) (lt_irrefl _)
    · have e2 := C.th_inj e
      subst e2
      exact (hb g1 g2).trans_lt (ho _ _ _ (hp (0 : Fin 3)) (hp (1 : Fin 3)) (hp (2 : Fin 3)))
  by_contra c
  obtain ⟨e, he⟩ := typein_surj (α := E) (· < ·) (not_le.1 c)
  exact absurd (all e) (by rw [show r C e = o from he]; exact lt_irrefl _)
end

/-! ### x, then z, then y: Γ₀ -/
section gamma
theorem perm : ∀ i : Fin 3, i = 0 ∨ i = 2 ∨ i = 1 := by decide
variable {E : Type} [LinearOrder E] (C : Col (D 0 2 1 perm) (Fin 3) E)

theorem sq_lt {y z y' z' : Ordinal.{0}} (h1 : y < z) (h : z < z' ∨ z = z' ∧ y < y') : z * z + y < z' * z' + y' := by
  rcases h with h | ⟨rfl, h⟩
  · calc z * z + y < z * z + z := by gcongr
      _ = z * (z + 1) := by rw [mul_add, mul_one]
      _ ≤ z' * z' := mul_le_mul' h.le (Order.add_one_le_iff.2 h)
      _ ≤ _ := le_self_add
  · gcongr
theorem not_fix {b y z : Ordinal.{0}} (h0 : 0 < y) (h : y < z) : z * z + y < veblen b (z * z + y) := by
  refine lt_of_le_of_ne (right_le_veblen b _) fun e => ?_
  obtain ⟨ξ, hξ⟩ := veblen_mem_range_opow b (z * z + y)
  have hξ : ω ^ ξ = z * z + y := hξ.trans e.symm
  have pr := isPrincipal_add_omega0_opow ξ
  rw [hξ] at pr
  have z0 := h0.trans h
  have h1 : z * z < z * z + y := lt_add_of_pos_right _ h0
  have h2 : z ≤ z * z := le_mul_of_one_le_left (zero_le) (Order.one_le_iff_pos.2 z0)
  exact absurd (pr h1 h1) (not_lt.2 (add_le_add le_rfl (h.le.trans h2)))
theorem closed_sq {b u y z : Ordinal.{0}} (hb : 0 < b) (hz : z < veblen b u) (hy : y < z) : z * z + y < veblen b u := by
  have e : veblen 0 (veblen b u) = veblen b u := veblen_veblen_of_lt hb u
  rw [veblen_zero_apply] at e
  have pm := isPrincipal_mul_omega0_opow_opow (veblen b u)
  rw [e, e] at pm
  have pa := isPrincipal_add_omega0_opow (veblen b u)
  rw [e] at pa
  exact pa (pm hz hz) (hy.trans hz)

open scoped Ordinal in
include C in
theorem type_le_gamma [WellFoundedLT E] : typeLT E ≤ Γ₀ := by
  have pos : ∀ {x y : Ordinal.{0}}, x < y → 0 < y := fun h => lt_of_le_of_lt zero_le h
  have hz : ∀ x y z : Ordinal.{0}, x < y → y < z → z < veblen x (z * z + y) := fun x y z h1 h2 => by
    refine lt_of_le_of_lt ?_ (not_fix (pos h1) h2)
    exact (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.2 (pos h2))).trans le_self_add
  have h3 : ∀ x y z : Ordinal.{0}, x < y → y < z → 3 ≤ veblen x (z * z + y) := fun x y z h1 h2 => by
    have a1 : (1 : Ordinal) ≤ y := Order.one_le_iff_pos.2 (pos h1)
    have a2 : (2 : Ordinal) ≤ z := by have := Order.add_one_le_iff.2 (lt_of_le_of_lt a1 h2); rwa [one_add_one_eq_two] at this
    have a3 := Order.add_one_le_iff.2 (lt_of_le_of_lt a2 (hz x y z h1 h2))
    have : (2 : Ordinal.{0}) + 1 = 3 := by norm_num
    rwa [this] at a3
  refine type_le C (fun x y z => veblen x (z * z + y)) (fun g1 g2 => r_bound C _ hz h3 ?_ g1 g2) ?_ ?_
  · intro x y z x' y' z' h1 h2 g1 g2 l k
    rcases k with k | ⟨k, k'⟩
    · have k : x < x' := k
      calc veblen x (z * z + y) < veblen x (veblen x' (z' * z' + y')) := (veblen_lt_veblen_iff_right).2 (closed_sq (pos k) l h2)
        _ = _ := veblen_veblen_of_lt k _
    · have k : x = x' := k
      subst k
      exact (veblen_lt_veblen_iff_right).2 (sq_lt h2 k')
  · have := natCast_lt_gamma 3 (o := 0); exact_mod_cast this.le
  · intro x y z hx hy hz'
    have g0 : veblen Γ₀ 0 = Γ₀ := veblen_gamma_zero 0
    have pm := isPrincipal_mul_omega0_opow_opow Γ₀
    have e : ω ^ Γ₀ = Γ₀ := by
      have := veblen_veblen_of_lt (gamma_pos (o := 0)) (0 : Ordinal.{0})
      rwa [g0, veblen_zero_apply] at this
    rw [e, e] at pm
    have pa := isPrincipal_add_omega0_opow Γ₀
    rw [e] at pa
    have h1 : z * z + y < Γ₀ := pa (pm hz' hz') hy
    calc veblen x (z * z + y) < veblen x (veblen Γ₀ 0) := (veblen_lt_veblen_iff_right).2 (by rwa [g0])
      _ = Γ₀ := by rw [veblen_veblen_of_lt hx, g0]

section lower
variable [WellFoundedLT E]
include C
theorem r_t_lt {x y z x' y' z' : E} (h1 : x < y) (h2 : y < z) (g1 : x' < y') (g2 : y' < z') (l : x < x' ∨ x = x' ∧ (z < z' ∨ z = z' ∧ y < y')) (hz : z < t C g1 g2) :
    r C (t C h1 h2) < r C (t C g1 g2) := (r_lt C).2 (t_lt C h1 h2 g1 g2 l hz)
/-- With the least first argument one can add. -/
theorem add_one_arg : ∀ (η : Ordinal.{0}) (y e : E) (h1 : C.at' 0 < y) (h2 : y < e), r C y = 1 + η → r C e + (1 + η) ≤ r C (t C h1 h2) := fun η => by
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro y e h1 h2 hy
    by_contra c
    have c := not_le.1 c
    have k := (r_lt C).2 (lt_t C h1 h2)
    obtain ⟨ρ, hρ⟩ := exists_add_of_le k.le
    rw [hρ] at c k
    have ρ1 : ρ < 1 + η := lt_of_add_lt_add_left c
    have ρ0 : 1 ≤ ρ := Order.one_le_iff_pos.2 (by by_contra q; rw [nonpos_iff_eq_zero.1 (not_lt.1 q), add_zero] at k; exact lt_irrefl _ k)
    obtain ⟨η', rfl⟩ := exists_add_of_le ρ0
    have l : η' < η := lt_of_add_lt_add_left ρ1
    obtain ⟨y', hy'⟩ := r_surj C (o := 1 + η') (e := y) (by rw [hy]; exact ρ1.le)
    have g1 : C.at' 0 < y' := (r_lt C).1 (by rw [hy', r_at]; exact lt_of_lt_of_le (by simp) ρ0)
    have g2 : y' < y := (r_lt C).1 (by rw [hy', hy]; exact ρ1)
    have := ih η' l y' e g1 (g2.trans h2) hy'
    have q := r_t_lt C g1 (g2.trans h2) h1 h2 (.inr ⟨rfl, .inr ⟨rfl, g2⟩⟩) (lt_t C h1 h2)
    rw [hρ] at q
    exact absurd q this.not_gt
/-- Terms with a greater first argument are closed under addition. -/
theorem add_closed {x y z : E} (h0 : C.at' 0 < x) (h1 : x < y) (h2 : y < z) {s : Ordinal.{0}} (hs : s < r C (t C h1 h2)) : s + s < r C (t C h1 h2) := by
  have two : (2 : Ordinal.{0}) < r C (t C h1 h2) := by
    have a0 := Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le ((r_lt C).2 h0))
    have a1 := Order.add_one_le_iff.2 (lt_of_le_of_lt a0 ((r_lt C).2 h1))
    rw [one_add_one_eq_two] at a1
    exact (lt_of_le_of_lt a1 ((r_lt C).2 h2)).trans ((r_lt C).2 (lt_t C h1 h2))
  suffices H : ∀ s, 2 ≤ s → s < r C (t C h1 h2) → s + s < r C (t C h1 h2) by
    rcases le_total 2 s with k | k
    · exact H s k hs
    · exact lt_of_le_of_lt (add_le_add k k) (H 2 le_rfl two)
  intro s k hs
  obtain ⟨e, he⟩ := r_surj C hs.le
  have el : e < t C h1 h2 := (r_lt C).1 (he ▸ hs)
  have o1 : C.at' 0 < C.at' 1 := C.at_lt (by decide)
  have r1 : r C (C.at' 1) = 1 := by rw [r_at]; simp
  have e1 : C.at' 1 < e := (r_lt C).1 (by rw [r1, he]; exact lt_of_lt_of_le (by rw [← one_add_one_eq_two]; exact lt_add_one 1) k)
  have p1 := (t_lt C o1 e1 h1 h2 (.inl h0) el)
  have e2 := e1.trans (lt_t C o1 e1)
  have p2 := (t_lt C o1 e2 h1 h2 (.inl h0) p1)
  refine lt_of_le_of_lt ?_ ((r_lt C).2 p2)
  by_contra c
  have c := not_le.1 c
  have q1 : s < r C (t C o1 e2) := he ▸ (r_lt C).2 ((lt_t C o1 e1).trans (lt_t C o1 e2))
  obtain ⟨ρ, hρ⟩ := exists_add_of_le q1.le
  rw [hρ] at c
  have c := lt_of_add_lt_add_left c
  obtain ⟨η, hη⟩ := exists_add_of_le (le_max_right ρ 1)
  have m1 : max ρ 1 < s := max_lt c (lt_of_lt_of_le (by rw [← one_add_one_eq_two]; exact lt_add_one 1) k)
  obtain ⟨y', hy'⟩ := r_surj C (o := max ρ 1) (e := e) (by rw [he]; exact m1.le)
  have g1 : C.at' 0 < y' := (r_lt C).1 (by rw [hy', r_at]; exact lt_of_lt_of_le (by simp) (le_max_right ρ 1))
  have g2 : y' < e := (r_lt C).1 (by rw [hy', he]; exact m1)
  have a := add_one_arg C η y' e g1 g2 (hy'.trans hη)
  have b := r_t_lt C g1 g2 o1 e2 (.inr ⟨rfl, .inl (lt_t C o1 e1)⟩) ((lt_t C o1 e1).trans (lt_t C o1 e2))
  rw [hρ] at b
  refine absurd b (not_lt.2 (le_trans ?_ a))
  rw [he, ← hη]; exact add_le_add le_rfl (le_max_left _ _)

/-- **Lower bound by the Veblen functions.** -/
theorem low : ∀ (a : Ordinal.{0}) (x : E), r C x = 1 + a → ∀ (δ : Ordinal.{0}) (y z : E) (h1 : x < y) (h2 : y < z), r C y + 1 + δ ≤ r C z → veblen a δ ≤ r C (t C h1 h2) := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a iha =>
  intro x hx δ
  induction δ using WellFoundedLT.induction with
  | ind δ ihδ =>
  intro y z h1 h2 hz
  have h0 : C.at' 0 < x := (r_lt C).1 (by rw [hx, r_at]; exact lt_of_lt_of_le (by simp) (le_self_add (a := (1 : Ordinal.{0})) (b := a)))
  set R := r C (t C h1 h2) with hR
  have big : ∀ δ' < δ, veblen a δ' < R := fun δ' l => by
    obtain ⟨z', hz'⟩ := r_surj C (o := r C y + 1 + δ') (e := z) (le_trans (by gcongr) hz)
    have g2 : y < z' := (r_lt C).1 (by rw [hz', add_assoc]; exact lt_add_of_pos_right _ (lt_of_lt_of_le zero_lt_one le_self_add))
    have g3 : z' < z := (r_lt C).1 (lt_of_lt_of_le (by rw [hz']; gcongr) hz)
    exact (ihδ δ' l y z' h1 g2 hz'.ge).trans_lt (r_t_lt C h1 g2 h1 h2 (.inr ⟨rfl, .inl g3⟩) (g3.trans (lt_t C h1 h2)))
  have pr : IsPrincipal (· + ·) R := isPrincipal_add_iff_add_self_lt.2 fun s hs => add_closed C h0 h1 h2 hs
  have xR : r C x < R := (r_lt C).2 ((h1.trans h2).trans (lt_t C h1 h2))
  have oR : 1 < R := lt_of_le_of_lt (hx ▸ le_self_add) xR
  have closed : ∀ b < a, ∀ s < R, veblen b s < R := fun b hb s hs => by
    obtain ⟨xb, hxb⟩ := r_surj C (o := 1 + b) (e := x) (by rw [hx]; gcongr)
    have g1 : xb < x := (r_lt C).1 (by rw [hxb, hx]; gcongr)
    have m : r C x + 1 + s < R := pr (pr xR oR) hs
    obtain ⟨z', hz'⟩ := r_surj C m.le
    have g2 : x < z' := (r_lt C).1 (by rw [hz', add_assoc]; exact lt_add_of_pos_right _ (lt_of_lt_of_le zero_lt_one le_self_add))
    exact (iha b hb xb hxb s x z' g1 g2 hz'.ge).trans_lt (r_t_lt C g1 g2 h1 h2 (.inl g1) ((r_lt C).1 (hz' ▸ m)))
  have mem : R ∈ range (veblen a) := by
    by_cases ha : a = 0
    · subst ha
      rcases isPrincipal_add_iff_zero_or_omega0_opow.1 pr with e | e
      · exact absurd (e ▸ oR) (by simp)
      · rwa [veblen_zero]
    · refine (mem_range_veblen ha).2 fun b hb => le_antisymm ?_ (right_le_veblen b R)
      have lim : Order.IsSuccLimit R := by
        rw [isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
        exact ⟨(zero_lt_one.trans oR).ne', fun s hs => pr hs oR⟩
      exact ((isNormal_veblen b).le_iff_forall_le lim).2 fun s hs => (closed b hb s hs).le
  obtain ⟨ξ, hξ⟩ := mem
  rw [← hξ]
  refine (veblen_le_veblen_iff_right).2 (not_lt.1 fun c => ?_)
  exact absurd (big ξ c) (by rw [← hξ]; exact lt_irrefl _)

open scoped Ordinal in
/-- **x, then z, then y: the collapse has type Γ₀.** -/
theorem type_gamma : typeLT E = Γ₀ := by
  refine le_antisymm (type_le_gamma C) (not_lt.1 fun c => ?_)
  have step : ∀ o < typeLT E, veblen o 0 < typeLT E := fun o ho => by
    obtain ⟨e, he⟩ := typein_surj (α := E) (· < ·) ho
    have he : r C e = o := he
    have nxt : ∀ e : E, ∃ x, C.at' 0 < x ∧ e < x := fun e => by
      have o1 : C.at' 0 < C.at' 1 := C.at_lt (by decide)
      by_cases h : C.at' 1 < e
      · exact ⟨t C o1 h, (o1.trans h).trans (lt_t C o1 h), lt_t C o1 h⟩
      · exact ⟨C.at' 2, C.at_lt (by decide), (not_lt.1 h).trans_lt (C.at_lt (by decide))⟩
    obtain ⟨x, h0, h1⟩ := nxt e
    obtain ⟨y, -, h2⟩ := nxt x
    obtain ⟨z, -, h3⟩ := nxt y
    obtain ⟨a, ha⟩ := exists_add_of_le (Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le ((r_lt C).2 h0)))
    have oa : o ≤ a := by
      by_contra c
      have h2 : r C x ≤ o := by rw [ha]; exact (First.one_add_le a).trans (Order.add_one_le_iff.2 (not_le.1 c))
      exact absurd ((r_lt C).2 h1) (he ▸ h2).not_gt
    have h4 := low C a x ha 0 y z h2 h3 (by rw [add_zero]; exact Order.add_one_le_iff.2 ((r_lt C).2 h3))
    exact ((veblen_zero_le_veblen_zero.2 oa).trans h4).trans_lt (typein_lt_type _ _)
  obtain ⟨n, hn⟩ := lt_gamma_zero.1 c
  have : ∀ n : ℕ, (fun a : Ordinal.{0} => veblen a 0)^[n] 0 < typeLT E := fun n => by
    induction n with
    | zero => exact lt_of_le_of_lt zero_le (typein_lt_type (α := E) (· < ·) (C.at' 0))
    | succ n ih => rw [Function.iterate_succ_apply']; exact step _ ih
  exact lt_asymm hn (this n)
end lower
end gamma

/-! ### y first: ε₀ -/
section mid
variable {b c : Fin 3} {h : ∀ i, i = 1 ∨ i = b ∨ i = c} {E : Type} [LinearOrder E] (C : Col (D 1 b c h) (Fin 3) E)

include C in
/-- The terms with the least first argument form a copy of `First.D`. -/
theorem copy : ∃ G : Set E, Nonempty (Col First.D (Fin 2) G) := by
  let G : Set E := ⋂₀ {S | C.at' 1 ∈ S ∧ C.at' 2 ∈ S ∧ ∀ y z (h1 : C.at' 0 < y) (h2 : y < z), y ∈ S → z ∈ S → t C h1 h2 ∈ S}
  have o1 : C.at' 0 < C.at' 1 := C.at_lt (by decide)
  have o2 : C.at' 0 < C.at' 2 := C.at_lt (by decide)
  have pos : ∀ e ∈ G, C.at' 0 < e := fun e he => he {e | C.at' 0 < e} ⟨o1, o2, fun y z h1 h2 _ _ => (h1.trans h2).trans (lt_t C h1 h2)⟩
  have g3 : ∀ y z (h1 : C.at' 0 < y) (h2 : y < z), y ∈ G → z ∈ G → t C h1 h2 ∈ G := fun y z h1 h2 hy hz S hS => hS.2.2 y z h1 h2 (hy S hS) (hz S hS)
  let a : Fin 2 → G := ![⟨_, fun S hS => hS.1⟩, ⟨_, fun S hS => hS.2.1⟩]
  have ha : ∀ i, (a i).1 = C.at' ⟨i.1 + 1, by omega⟩ := fun i => by fin_cases i <;> rfl
  have lp : ∀ p : Tm First.ar G, (p.v 0).1 < (p.v 1).1 := fun p => p.sm (show (0 : Fin 2) < 1 by decide)
  refine ⟨G, ⟨{
    at' := a
    th := fun p => ⟨t C (pos _ (p.v 0).2) (lp p), g3 _ _ (pos _ (p.v 0).2) (lp p) (p.v 0).2 (p.v 1).2⟩
    at_lt := fun i j l => by
      show (a i).1 < (a j).1
      rw [ha, ha]; exact C.at_lt (Fin.lt_def.2 (Nat.succ_lt_succ l))
    at_th := fun i p => by show (a i).1 < _; rw [ha]; exact C.at_th _ _
    arg := fun p i => by
      fin_cases i
      · exact (lp p).trans (lt_t C (pos _ (p.v 0).2) (lp p))
      · exact lt_t C (pos _ (p.v 0).2) (lp p)
    th_lt := fun p q l hp => ?_
    gen := fun S h1 h2 e => ?_ }⟩⟩
  · refine t_lt C (pos _ (p.v 0).2) (lp p) (pos _ (q.v 0).2) (lp q) ?_ (hp (1 : Fin 2))
    rcases l with l | ⟨l, l'⟩
    · exact .inl l
    · refine .inr ⟨congrArg Subtype.val l, ?_⟩
      have e0 : ∀ y z : E, (![C.at' 0, y, z] : Fin 3 → E) 0 = C.at' 0 := fun _ _ => rfl
      have e1 : (![C.at' 0, (p.v 0).1, (p.v 1).1] : Fin 3 → E) 1 = (![C.at' 0, (q.v 0).1, (q.v 1).1] : Fin 3 → E) 1 := congrArg Subtype.val l
      have e2 : (![C.at' 0, (p.v 0).1, (p.v 1).1] : Fin 3 → E) 2 < (![C.at' 0, (q.v 0).1, (q.v 1).1] : Fin 3 → E) 2 := l'
      have hb := h 2
      rcases hb with hb | hb | hb
      · exact absurd hb (by decide)
      · subst hb; exact .inl e2
      · subst hb
        have : (![C.at' 0, (p.v 0).1, (p.v 1).1] : Fin 3 → E) b = (![C.at' 0, (q.v 0).1, (q.v 1).1] : Fin 3 → E) b ∨ (![C.at' 0, (p.v 0).1, (p.v 1).1] : Fin 3 → E) b < (![C.at' 0, (q.v 0).1, (q.v 1).1] : Fin 3 → E) b := by
          fin_cases b
          · exact .inl rfl
          · exact .inl e1
          · exact .inr e2
        rcases this with g | g
        · exact .inr ⟨g, e2⟩
        · exact .inl g
  · have := e.2 {y | ∃ h : y ∈ G, (⟨y, h⟩ : G) ∈ S} ⟨⟨_, h1 0⟩, ⟨_, h1 1⟩, fun y z g1 g2 hy hz => ?_⟩
    · exact this.2
    · obtain ⟨k1, k2⟩ := hy
      obtain ⟨m1, m2⟩ := hz
      let p : Tm First.ar G := ⟨(), ![⟨y, k1⟩, ⟨z, m1⟩], fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact g2 | exact absurd hij (by decide)⟩
      exact ⟨g3 y z g1 g2 k1 m1, h2 p fun i => by fin_cases i; exacts [k2, m2]⟩

open scoped Ordinal in
include C in
theorem eps_le [WellFoundedLT E] : ε₀ ≤ typeLT E := by
  obtain ⟨G, ⟨C'⟩⟩ := copy C
  rw [← First.type_eq C']
  exact type_le_iff'.2 ⟨⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩⟩

theorem three_le {o : Ordinal.{0}} (h : ω ≤ o) : 3 ≤ o := (by exact_mod_cast (natCast_lt_omega0 3).le : (3 : Ordinal.{0}) ≤ ω).trans h
open scoped Ordinal in
theorem eps_closed : IsPrincipal (· * ·) (ε₀ : Ordinal.{0}) ∧ IsPrincipal (· + ·) (ε₀ : Ordinal.{0}) := by
  have pm := isPrincipal_mul_omega0_opow_opow (ε₀ : Ordinal.{0})
  have pa := isPrincipal_add_omega0_opow (ε₀ : Ordinal.{0})
  rw [omega0_opow_epsilon, omega0_opow_epsilon] at pm
  rw [omega0_opow_epsilon] at pa
  exact ⟨pm, pa⟩
theorem M_om (a : Ordinal.{0}) : ω ≤ First.M a := by simpa [First.F, First.M] using First.F_om a 0
theorem le_M (a : Ordinal.{0}) : a ≤ First.M a := (right_le_opow a one_lt_omega0).trans (right_le_opow _ one_lt_omega0)
end mid

open scoped Ordinal in
/-- **y, then x, then z: ε₀.** -/
theorem type_mid1 {h : ∀ i : Fin 3, i = 1 ∨ i = 0 ∨ i = 2} {E : Type} [LinearOrder E] [WellFoundedLT E] (C : Col (D 1 0 2 h) (Fin 3) E) : typeLT E = ε₀ := by
  refine le_antisymm ?_ (eps_le C)
  have code : ∀ {x y x' y' : Ordinal.{0}}, x < y → y < y' → ω ^ y + x < ω ^ y' + x' := fun {x y x' y'} h1 h2 => by
    have h3 : ω ^ y < ω ^ y' := (opow_lt_opow_iff_right one_lt_omega0).2 h2
    exact (isPrincipal_add_omega0_opow y' h3 ((h1.trans_le (right_le_opow y one_lt_omega0)).trans h3)).trans_le le_self_add
  refine type_le C (fun x y z => First.F (ω ^ y + x) z) (fun g1 g2 => r_bound C (fun x y z => First.F (ω ^ y + x) z) (fun _ _ _ _ _ => First.F_big _ _) (fun _ _ _ _ _ => three_le (First.F_om _ _)) ?_ g1 g2) (three_le (omega0_lt_epsilon 0).le) ?_
  · intro x y z x' y' z' h1 h2 g1 g2 l k
    rcases k with k | ⟨k, k1 | ⟨k', k''⟩⟩
    · exact First.F_lt (code h1 k) l
    · have k : y = y' := k
      have k2 : x < x' := k1
      subst k; exact First.F_lt (by gcongr) l
    · have k : y = y' := k
      have k' : x = x' := k'
      have k'' : z < z' := k''
      subst k; subst k'
      exact mul_lt_mul_of_pos_left (by rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one]; exact Order.succ_lt_succ k'') (First.M_pos _)
  · intro x y z hx hy hz
    refine eps_closed.1 (First.eps_opow (First.eps_opow (eps_closed.2 (First.eps_opow hy) hx))) (eps_closed.2 hz ?_)
    exact one_lt_omega0.trans (omega0_lt_epsilon 0)

open scoped Ordinal in
/-- **y, then z, then x: ε₀.** -/
theorem type_mid2 {h : ∀ i : Fin 3, i = 1 ∨ i = 2 ∨ i = 0} {E : Type} [LinearOrder E] [WellFoundedLT E] (C : Col (D 1 2 0 h) (Fin 3) E) : typeLT E = ε₀ := by
  refine le_antisymm ?_ (eps_le C)
  have M1 : ∀ a, 1 ≤ First.M a := fun a => Order.one_le_iff_pos.2 (First.M_pos a)
  -- multiples of M a are closed under addition of small ordinals
  have hB : ∀ {a u v N : Ordinal.{0}}, u < First.M a * N → v < First.M a → u + v < First.M a * N := fun {a u v N} hu hv => by
    have m0 := (First.M_pos a).ne'
    have h1 : u / First.M a < N := (lt_mul_iff_div_lt m0).1 hu
    calc u + v = First.M a * (u / First.M a) + (u % First.M a + v) := by rw [← add_assoc, div_add_mod]
      _ < First.M a * (u / First.M a) + First.M a := by gcongr; exact isPrincipal_add_omega0_opow _ (mod_lt u m0) hv
      _ = First.M a * (u / First.M a + 1) := by rw [mul_add, mul_one]
      _ ≤ _ := mul_le_mul_right (Order.add_one_le_iff.2 h1) _
  have hA : ∀ {a b u N : Ordinal.{0}}, a < b → u < First.M b * N → First.M a * u < First.M b * N := fun {a b u N} hab hu => by
    have e : First.M b * N = First.M a * (First.M b * N) := by rw [← mul_assoc, show First.M a * First.M b = First.M b from mul_omega0_opow_opow (First.M_pos a) (First.M_lt hab)]
    rw [e]; exact mul_lt_mul_of_pos_left hu (First.M_pos a)
  let F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Ordinal.{0} := fun x y z => First.M y * (First.M y * (z + 1) + x)
  have hN : ∀ x y z, z + 1 ≤ First.M y * (z + 1) + x := fun x y z => (le_mul_of_one_le_left zero_le (M1 y)).trans le_self_add
  refine type_le C F (fun g1 g2 => r_bound C F (fun x y z _ _ => ?_) (fun x y z _ _ => ?_) ?_ g1 g2) (three_le (omega0_lt_epsilon 0).le) ?_
  · exact (Order.add_one_le_iff.1 (hN x y z)).trans_le (le_mul_of_one_le_left zero_le (M1 y))
  · exact three_le ((M_om y).trans (le_mul_of_one_le_right zero_le ((le_add_self (a := (1 : Ordinal.{0})) (b := z)).trans (hN x y z))))
  · intro x y z x' y' z' h1 h2 g1 g2 l k
    rcases k with k | ⟨k, k1 | ⟨k', k''⟩⟩
    · have k : y < y' := k
      have one : (1 : Ordinal.{0}) < First.M y' := one_lt_omega0.trans_le (M_om y')
      exact hA k (hB (hA k (hB l one)) ((h1.trans k).trans_le (le_M y')))
    · have k : y = y' := k
      have k2 : z < z' := k1
      subst k
      refine mul_lt_mul_of_pos_left ?_ (First.M_pos y)
      calc First.M y * (z + 1) + x < First.M y * (z + 1) + First.M y := by gcongr; exact h1.trans_le (le_M y)
        _ = First.M y * (z + 1 + 1) := by rw [mul_add _ (z + 1), mul_one]
        _ ≤ First.M y * (z' + 1) := mul_le_mul_right (add_le_add (Order.add_one_le_iff.2 k2) le_rfl) _
        _ ≤ _ := le_self_add
    · have k : y = y' := k
      have k' : z = z' := k'
      have k'' : x < x' := k''
      subst k; subst k'
      exact mul_lt_mul_of_pos_left ((add_lt_add_iff_left _).2 k'') (First.M_pos y)
  · intro x y z hx hy hz
    have m := First.eps_opow (First.eps_opow hy)
    exact eps_closed.1 m (eps_closed.2 (eps_closed.1 m (eps_closed.2 hz (one_lt_omega0.trans (omega0_lt_epsilon 0)))) hx)

/-! ### z first: ω -/
/-- **If z comes first, the collapse has type ω.** -/
theorem type_last {b c : Fin 3} {h : ∀ i, i = 2 ∨ i = b ∨ i = c} {E : Type} [LinearOrder E] [WellFoundedLT E] (C : Col (D 2 b c h) (Fin 3) E) : typeLT E = ω := by
  have fin : ∀ e : E, (Iic e).Finite := fun e => by
    induction e using WellFoundedLT.induction with
    | ind e ih =>
      have fa : (range C.at').Finite := finite_range _
      obtain ⟨i, rfl⟩ | ⟨p, rfl⟩ := C.cases e
      · refine fa.subset fun e' l => ?_
        obtain ⟨j, rfl⟩ | ⟨q, rfl⟩ := C.cases e'
        · exact ⟨j, rfl⟩
        · exact absurd (C.at_th i q) (not_lt.2 l)
      · have f1 := ih _ (C.arg p (2 : Fin 3))
        have f2 : {q : Tm ar E | ∀ i : Fin 3, q.v i ∈ Iic (p.v 2)}.Finite := by
          refine Finite.of_injOn (f := fun q : Tm ar E => (q.v : Fin 3 → E)) (t := Set.univ.pi fun _ => Iic (p.v 2)) (fun q hq i _ => hq i) ?_ (Set.Finite.pi fun _ => f1)
          rintro ⟨⟨⟩, v, sv⟩ - ⟨⟨⟩, w, sw⟩ - e
          have : v = w := e
          subst this; rfl
        have le2 : ∀ (q : Tm ar E) (i : Fin 3), q.v i ≤ q.v 2 := fun q i => q.sm.monotone (show i ≤ (2 : Fin 3) by omega)
        refine ((fa.union f1).union (f2.image C.th)).subset fun e' l => ?_
        obtain ⟨j, rfl⟩ | ⟨q, rfl⟩ := C.cases e'
        · exact .inl (.inl ⟨j, rfl⟩)
        · have key : q.v 2 ≤ p.v 2 → C.th q ∈ (range C.at' ∪ Iic (p.v 2)) ∪ C.th '' {q : Tm ar E | ∀ i : Fin 3, q.v i ∈ Iic (p.v 2)} :=
            fun g => .inr ⟨q, fun i => (le2 q i).trans g, rfl⟩
          rcases (show C.th q ≤ C.th p from l).lt_or_eq with l | l
          · rcases C.lt_iff.1 l with ⟨g, -⟩ | ⟨i, g⟩
            · rcases g with g | ⟨g, -⟩
              · exact key g.le
              · exact key g.le
            · exact .inl (.inr (g.trans (le2 p i)))
          · exact key (C.th_inj l ▸ le_rfl)
  refine le_antisymm (not_lt.1 fun c => ?_) (not_lt.1 fun c => ?_)
  · obtain ⟨e, he⟩ := typein_surj (α := E) (· < ·) c
    have : ∀ n : ℕ, ∃ d : E, typein (α := E) (· < ·) d = n := fun n => typein_surj _ ((natCast_lt_omega0 n).trans c)
    choose d hd using this
    refine (infinite_range_of_injective (f := d) fun m n e => ?_) ((fin e).subset ?_)
    · have := hd m; rw [e, hd n] at this; exact_mod_cast this.symm
    · rintro _ ⟨n, rfl⟩
      exact ((typein_lt_typein (α := E) (· < ·)).1 (by rw [hd n, he]; exact natCast_lt_omega0 n)).le
  · obtain ⟨n, hn⟩ := lt_omega0.1 c
    have run : ∀ n : ℕ, ∃ e : E, C.at' 1 < e ∧ (n : Ordinal) ≤ typein (α := E) (· < ·) e := fun n => by
      induction n with
      | zero => exact ⟨C.at' 2, C.at_lt (by decide), by simp⟩
      | succ n ih =>
        obtain ⟨e, h0, h1⟩ := ih
        have := lt_t C (C.at_lt (show (0 : Fin 3) < 1 by decide)) h0
        refine ⟨_, h0.trans this, ?_⟩
        rw [Nat.cast_succ]; exact Order.add_one_le_iff.2 (h1.trans_lt ((typein_lt_typein (α := E) (· < ·)).2 this))
    obtain ⟨e, -, he⟩ := run n
    exact absurd (typein_lt_type (α := E) (· < ·) e) (hn ▸ he).not_gt

/-! ### x, then y, then z: more than Γ₀ -/
namespace Smallest
theorem perm : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
variable {E : Type} [LinearOrder E] (C : Col (D 0 1 2 perm) (Fin 3) E) [WellFoundedLT E]
include C
theorem r_t_lt {x y z x' y' z' : E} (h1 : x < y) (h2 : y < z) (g1 : x' < y') (g2 : y' < z') (l : x < x' ∨ x = x' ∧ (y < y' ∨ y = y' ∧ z < z')) (hz : z < t C g1 g2) :
    r C (t C h1 h2) < r C (t C g1 g2) := (r_lt C).2 (t_lt C h1 h2 g1 g2 l hz)
/-- With the least first argument one can add. -/
theorem add_one_arg : ∀ (η : Ordinal.{0}) (y e : E) (h1 : C.at' 0 < y) (h2 : y < e), r C y = 1 + η → r C e + (1 + η) ≤ r C (t C h1 h2) := fun η => by
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro y e h1 h2 hy
    by_contra c
    have c := not_le.1 c
    have k := (r_lt C).2 (lt_t C h1 h2)
    obtain ⟨ρ, hρ⟩ := exists_add_of_le k.le
    rw [hρ] at c k
    have ρ1 : ρ < 1 + η := lt_of_add_lt_add_left c
    have ρ0 : 1 ≤ ρ := Order.one_le_iff_pos.2 (by by_contra q; rw [nonpos_iff_eq_zero.1 (not_lt.1 q), add_zero] at k; exact lt_irrefl _ k)
    obtain ⟨η', rfl⟩ := exists_add_of_le ρ0
    have l : η' < η := lt_of_add_lt_add_left ρ1
    obtain ⟨y', hy'⟩ := r_surj C (o := 1 + η') (e := y) (by rw [hy]; exact ρ1.le)
    have g1 : C.at' 0 < y' := (r_lt C).1 (by rw [hy', r_at]; exact lt_of_lt_of_le (by simp) ρ0)
    have g2 : y' < y := (r_lt C).1 (by rw [hy', hy]; exact ρ1)
    have := ih η' l y' e g1 (g2.trans h2) hy'
    have q := r_t_lt C g1 (g2.trans h2) h1 h2 (.inr ⟨rfl, .inl g2⟩) (lt_t C h1 h2)
    rw [hρ] at q
    exact absurd q this.not_gt
/-- Terms with a greater first argument are closed under addition. -/
theorem add_closed {x y z : E} (h0 : C.at' 0 < x) (h1 : x < y) (h2 : y < z) {s : Ordinal.{0}} (hs : s < r C (t C h1 h2)) : s + s < r C (t C h1 h2) := by
  have two : (2 : Ordinal.{0}) < r C (t C h1 h2) := by
    have a0 := Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le ((r_lt C).2 h0))
    have a1 := Order.add_one_le_iff.2 (lt_of_le_of_lt a0 ((r_lt C).2 h1))
    rw [one_add_one_eq_two] at a1
    exact (lt_of_le_of_lt a1 ((r_lt C).2 h2)).trans ((r_lt C).2 (lt_t C h1 h2))
  suffices H : ∀ s, 2 ≤ s → s < r C (t C h1 h2) → s + s < r C (t C h1 h2) by
    rcases le_total 2 s with k | k
    · exact H s k hs
    · exact lt_of_le_of_lt (add_le_add k k) (H 2 le_rfl two)
  intro s k hs
  obtain ⟨e, he⟩ := r_surj C hs.le
  have el : e < t C h1 h2 := (r_lt C).1 (he ▸ hs)
  have o1 : C.at' 0 < C.at' 1 := C.at_lt (by decide)
  have r1 : r C (C.at' 1) = 1 := by rw [r_at]; simp
  have e1 : C.at' 1 < e := (r_lt C).1 (by rw [r1, he]; exact lt_of_lt_of_le (by rw [← one_add_one_eq_two]; exact lt_add_one 1) k)
  have p1 := (t_lt C o1 e1 h1 h2 (.inl h0) el)
  have o2 := o1.trans e1
  have e3 := lt_t C o1 e1
  have p2 := (t_lt C o2 e3 h1 h2 (.inl h0) p1)
  refine lt_of_le_of_lt ?_ ((r_lt C).2 p2)
  by_contra c
  have c := not_le.1 c
  have q1 : s < r C (t C o2 e3) := he ▸ (r_lt C).2 (e3.trans (lt_t C o2 e3))
  obtain ⟨ρ, hρ⟩ := exists_add_of_le q1.le
  rw [hρ] at c
  have c := lt_of_add_lt_add_left c
  obtain ⟨η, hη⟩ := exists_add_of_le (le_max_right ρ 1)
  have m1 : max ρ 1 < s := max_lt c (lt_of_lt_of_le (by rw [← one_add_one_eq_two]; exact lt_add_one 1) k)
  obtain ⟨y', hy'⟩ := r_surj C (o := max ρ 1) (e := e) (by rw [he]; exact m1.le)
  have g1 : C.at' 0 < y' := (r_lt C).1 (by rw [hy', r_at]; exact lt_of_lt_of_le (by simp) (le_max_right ρ 1))
  have g2 : y' < e := (r_lt C).1 (by rw [hy', he]; exact m1)
  have a := add_one_arg C η y' e g1 g2 (hy'.trans hη)
  have b := r_t_lt C g1 g2 o2 e3 (.inr ⟨rfl, .inl g2⟩) (e3.trans (lt_t C o2 e3))
  rw [hρ] at b
  refine absurd b (not_lt.2 (le_trans ?_ a))
  rw [he, ← hη]; exact add_le_add le_rfl (le_max_left _ _)

/-- **Lower bound by the Veblen functions**, with the second point as first argument. -/
theorem low : ∀ (a : Ordinal.{0}) (y : E) (h1 : C.at' 1 < y), r C y = 2 + a → ∀ (δ : Ordinal.{0}) (z : E) (h2 : y < z), r C y + 1 + δ ≤ r C z → veblen a δ ≤ r C (t C h1 h2) := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a iha =>
  intro y h1 hy δ
  induction δ using WellFoundedLT.induction with
  | ind δ ihδ =>
  intro z h2 hz
  have h0 : C.at' 0 < C.at' 1 := C.at_lt (by decide)
  set R := r C (t C h1 h2) with hR
  have big : ∀ δ' < δ, veblen a δ' < R := fun δ' l => by
    obtain ⟨z', hz'⟩ := r_surj C (o := r C y + 1 + δ') (e := z) (le_trans (by gcongr) hz)
    have g2 : y < z' := (r_lt C).1 (by rw [hz', add_assoc]; exact lt_add_of_pos_right _ (lt_of_lt_of_le zero_lt_one le_self_add))
    have g3 : z' < z := (r_lt C).1 (lt_of_lt_of_le (by rw [hz']; gcongr) hz)
    exact (ihδ δ' l z' g2 hz'.ge).trans_lt (r_t_lt C h1 g2 h1 h2 (.inr ⟨rfl, .inr ⟨rfl, g3⟩⟩) (g3.trans (lt_t C h1 h2)))
  have pr : IsPrincipal (· + ·) R := isPrincipal_add_iff_add_self_lt.2 fun s hs => add_closed C h0 h1 h2 hs
  have xR : r C y < R := (r_lt C).2 (h2.trans (lt_t C h1 h2))
  have oR : 1 < R := lt_of_le_of_lt (hy ▸ (by rw [← one_add_one_eq_two]; exact le_self_add : (1 : Ordinal.{0}) ≤ 2).trans le_self_add) xR
  have closed : ∀ b < a, ∀ s < R, veblen b s < R := fun b hb s hs => by
    obtain ⟨yb, hyb⟩ := r_surj C (o := 2 + b) (e := y) (by rw [hy]; gcongr)
    have g1 : yb < y := (r_lt C).1 (by rw [hyb, hy]; gcongr)
    have g0 : C.at' 1 < yb := (r_lt C).1 (by
      rw [hyb, r_at]; refine lt_of_lt_of_le ?_ (le_self_add (a := (2 : Ordinal.{0})) (b := b))
      show ((1 : ℕ) : Ordinal.{0}) < 2
      exact_mod_cast one_lt_two)
    have m : r C yb + 1 + s < R := pr (pr (((r_lt C).2 g1).trans xR) oR) hs
    obtain ⟨z', hz'⟩ := r_surj C m.le
    have g2 : yb < z' := (r_lt C).1 (by rw [hz', add_assoc]; exact lt_add_of_pos_right _ (lt_of_lt_of_le zero_lt_one le_self_add))
    exact (iha b hb yb g0 hyb s z' g2 hz'.ge).trans_lt (r_t_lt C g0 g2 h1 h2 (.inr ⟨rfl, .inl g1⟩) ((r_lt C).1 (hz' ▸ m)))
  have mem : R ∈ range (veblen a) := by
    by_cases ha : a = 0
    · subst ha
      rcases isPrincipal_add_iff_zero_or_omega0_opow.1 pr with e | e
      · exact absurd (e ▸ oR) (by simp)
      · rwa [veblen_zero]
    · refine (mem_range_veblen ha).2 fun b hb => le_antisymm ?_ (right_le_veblen b R)
      have lim : Order.IsSuccLimit R := by
        rw [isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
        exact ⟨(zero_lt_one.trans oR).ne', fun s hs => pr hs oR⟩
      exact ((isNormal_veblen b).le_iff_forall_le lim).2 fun s hs => (closed b hb s hs).le
  obtain ⟨ξ, hξ⟩ := mem
  rw [← hξ]
  refine (veblen_le_veblen_iff_right).2 (not_lt.1 fun c => ?_)
  exact absurd (big ξ c) (by rw [← hξ]; exact lt_irrefl _)

open scoped Ordinal in
/-- **Smallest argument first: the collapse is longer than Γ₀.** -/
theorem gamma_lt_type : Γ₀ < typeLT E := by
  have o0 : C.at' 0 < C.at' 1 := C.at_lt (by decide)
  have o1 : C.at' 1 < C.at' 2 := C.at_lt (by decide)
  have o2 := lt_t C o0 o1
  have o3 := lt_t C o1 o2
  refine lt_of_le_of_lt ?_ (typein_lt_type (α := E) (· < ·) (t C o2 o3))
  change _ ≤ r C (t C o2 o3)
  set R := r C (t C o2 o3)
  have pr : IsPrincipal (· + ·) R := isPrincipal_add_iff_add_self_lt.2 fun s hs => add_closed C (o0.trans o1) o2 o3 hs
  have two : (2 : Ordinal.{0}) < R := by
    have h : r C (C.at' 2) < R := (r_lt C).2 (o2.trans (o3.trans (lt_t C o2 o3)))
    rw [r_at] at h; exact_mod_cast h
  have oR : (1 : Ordinal.{0}) < R := lt_trans (by rw [← one_add_one_eq_two]; exact lt_add_one 1) two
  have step : ∀ o < R, veblen o 0 < R := fun o ho => by
    have m1 : 2 + o < R := pr two ho
    have m2 : 2 + o + 1 < R := pr m1 oR
    obtain ⟨y, hy⟩ := r_surj C m1.le
    obtain ⟨z, hz⟩ := r_surj C m2.le
    have g1 : C.at' 1 < y := (r_lt C).1 (by
      rw [hy, r_at]; refine lt_of_lt_of_le ?_ (le_self_add (a := (2 : Ordinal.{0})) (b := o))
      show ((1 : ℕ) : Ordinal.{0}) < 2
      exact_mod_cast one_lt_two)
    have g2 : y < z := (r_lt C).1 (by rw [hy, hz]; exact lt_add_one _)
    exact (low C o y g1 hy 0 z g2 (by rw [add_zero, hy, hz])).trans_lt (r_t_lt C g1 g2 o2 o3 (.inl o1) ((r_lt C).1 (hz ▸ m2)))
  by_contra c
  obtain ⟨n, hn⟩ := lt_gamma_zero.1 (not_le.1 c)
  have : ∀ n : ℕ, (fun a : Ordinal.{0} => veblen a 0)^[n] 0 < R := fun n => by
    induction n with
    | zero => exact zero_lt_one.trans oR
    | succ n ih => rw [Function.iterate_succ_apply']; exact step _ ih
  exact lt_asymm hn (this n)
end Smallest
end LogicUnity.FoothillSystems.Lex3
#print axioms LogicUnity.FoothillSystems.Lex3.type_gamma
#print axioms LogicUnity.FoothillSystems.Lex3.type_mid1
#print axioms LogicUnity.FoothillSystems.Lex3.type_mid2
#print axioms LogicUnity.FoothillSystems.Lex3.type_last
#print axioms LogicUnity.FoothillSystems.Lex3.Smallest.gamma_lt_type
