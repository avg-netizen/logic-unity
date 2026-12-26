import LogicUnity.CrossRepo.RoadFoothillsRuleMod

/-!
# The place of order 1 over the order with the colours "remainder modulo `ω ^ s`" is `ε₀`

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled patterns, or on the systems E and I.

* `rule_all`: the relation `≤₁` for all ordinals. A multiple of `ε₀`, not `0`, reaches everything. A point `ε₀ * ν + p`, `0 < p < ε₀`, stays in
  its block, and there the relation is `Rel s`.
* `place`: **for `s < ε₀` the least point that reaches everything is `ε₀`.** So a bare stretch of fixed length `ω ^ s` behind the candidates
  gives no collapse; `s = ω` is the case of the note, `s = 0` the order alone.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsPlaceMod
open Ordinal RoadFoothillBase RoadFoothillsRuleMod
open RoadFoothillsRule (O lt_pow pow_eps add_pow pow_mono pow_lt below_add last_unique last_exists last_lt)

variable {s : O}

theorem eps_ne : (ε₀ : O) ≠ 0 := (epsilon_pos 0).ne'

theorem add_eps {a b : O} (h : a < ε₀) (k : b < ε₀) : a + b < ε₀ := by
  have := add_pow (c := ε₀) (a := a) (b := b) (by rwa [omega0_opow_epsilon]) (by rwa [omega0_opow_epsilon])
  rwa [omega0_opow_epsilon] at this

/-- The relation on all ordinals. -/
def All (s α β : O) : Prop := α ≤ β ∧ (α = β ∨ (α ≠ 0 ∧ α % ε₀ = 0) ∨ (α % ε₀ ≠ 0 ∧ α / ε₀ = β / ε₀ ∧ Rel s (α % ε₀) (β % ε₀)))

theorem div_eq {ν p : O} (h : p < ε₀) : (ε₀ * ν + p) / ε₀ = ν := by rw [mul_add_div _ eps_ne, div_eq_zero_of_lt h, add_zero]
theorem mod_eq {ν p : O} (h : p < ε₀) : (ε₀ * ν + p) % ε₀ = p := by rw [mul_add_mod_self, mod_eq_of_lt h]

theorem all_in {ν p q : O} (hp : p < ε₀) (hq : q < ε₀) (p0 : p ≠ 0) : All s (ε₀ * ν + p) (ε₀ * ν + q) ↔ Rel s p q := by
  rw [All, mod_eq hp, mod_eq hq, div_eq hp, div_eq hq, add_le_add_iff_left]
  constructor
  · rintro ⟨-, h | h | h⟩
    · exact .inl (add_left_cancel h)
    · exact absurd h.2 p0
    · exact h.2.2
  · exact fun h => ⟨h.le, .inr (.inr ⟨p0, rfl, h⟩)⟩

theorem all_out {ν p β : O} (hp : p < ε₀) (p0 : p ≠ 0) (h : ε₀ * (ν + 1) ≤ β) : ¬ All s (ε₀ * ν + p) β := by
  have l : ε₀ * ν + p < ε₀ * (ν + 1) := by rw [mul_add, mul_one]; exact (add_lt_add_iff_left _).2 hp
  rintro ⟨-, h' | h' | h'⟩
  · exact absurd (h' ▸ h) (not_le.2 l)
  · rw [mod_eq hp] at h'; exact p0 h'.2
  · rw [div_eq hp] at h'
    have : ν + 1 ≤ β / ε₀ := (mul_le_iff_le_div eps_ne).1 h
    rw [← h'.2.1] at this
    exact absurd this (not_le.2 (lt_add_one ν))

theorem all_mul {ν β : O} (h : ε₀ * ν ≤ β) (ν0 : ν ≠ 0) : All s (ε₀ * ν) β :=
  ⟨h, .inr (.inl ⟨mul_ne_zero eps_ne ν0, by simp⟩)⟩

theorem col_eps (hs : s < ε₀) (ν p : O) : (ε₀ * ν + p) % ω ^ s = p % ω ^ s := by
  refine col_shift (dvd_iff_mod_eq_zero.1 (Dvd.dvd.mul_right ?_ ν)) p
  conv_rhs => rw [← omega0_opow_epsilon 0]
  exact opow_dvd_opow _ hs.le

/-- Finitely many candidates below `ε₀`, each of which reaches the later ones and a stretch `ω ^ m` behind them. -/
theorem stairs (hs : s < ε₀) {m : O} (hm : m < ε₀) (N : Finset O) : ∀ ξ < ε₀, ∃ U E : O → O, (∀ μ ∈ N, ξ < U μ ∧ U μ < ε₀ ∧ (∃ θ, U μ = θ + ω ^ (s + E μ)) ∧ ω ^ m ≤ ρ s (E μ)) ∧
    ∀ μ ∈ N, ∀ μ' ∈ N, μ < μ' → U μ + ω ^ m ≤ U μ' ∧ U μ' + ω ^ m ≤ U μ + ρ s (E μ) := by
  classical
  induction N using Finset.induction_on_min with
  | empty => exact fun ξ _ => ⟨id, id, by simp, by simp⟩
  | insert μ₀ N hmin ih =>
    intro ξ hξ
    have hme := pow_eps hm
    obtain ⟨U, E, h1, h2⟩ := ih (ω ^ m) hme
    obtain ⟨B, hB, hB1, hB2⟩ : ∃ B < ε₀, ω ^ m ≤ B ∧ ∀ μ ∈ N, U μ + ω ^ m ≤ B := by
      obtain ⟨b, hb, hmax⟩ := (insert (ω ^ m) (N.image fun μ => U μ + ω ^ m)).exists_max_image id ⟨_, Finset.mem_insert_self _ _⟩
      refine ⟨b, ?_, hmax _ (Finset.mem_insert_self _ _), fun μ hμ => hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hμ))⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hme
      · obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hb; exact add_eps (h1 μ hμ).2.1 hme
    have hBr : B ≤ ρ s B := le_ρ hB
    set u := ξ + ω ^ (s + B) with hu
    have huε : u < ε₀ := add_eps hξ (pow_eps (add_eps hs hB))
    have hξu : ξ < u := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    refine ⟨fun μ => if μ = μ₀ then u else u + U μ, fun μ => if μ = μ₀ then B else E μ, ?_, ?_⟩
    · intro μ hμ
      by_cases c : μ = μ₀
      · simp only [if_pos c]; exact ⟨hξu, huε, ⟨ξ, hu⟩, hB1.trans hBr⟩
      · simp only [if_neg c]
        obtain ⟨-, a2, ⟨θ, a3⟩, a4⟩ := h1 μ (Finset.mem_of_mem_insert_of_ne hμ c)
        exact ⟨hξu.trans_le le_self_add, add_eps huε a2, ⟨u + θ, by rw [add_assoc u, ← a3]⟩, a4⟩
    · intro μ hμ μ' hμ' l
      have c' : μ' ≠ μ₀ := by
        rintro rfl
        rcases Finset.mem_insert.1 hμ with e | e
        · exact l.ne e
        · exact absurd l (hmin μ e).not_gt
      have n' := Finset.mem_of_mem_insert_of_ne hμ' c'
      simp only [if_neg c']
      by_cases c : μ = μ₀
      · simp only [if_pos c]
        exact ⟨add_le_add_right (h1 μ' n').1.le _, by rw [add_assoc]; exact add_le_add_right ((hB2 μ' n').trans hBr) _⟩
      · simp only [if_neg c]
        obtain ⟨a1, a2⟩ := h2 μ (Finset.mem_of_mem_insert_of_ne hμ c) μ' n' l
        exact ⟨by rw [add_assoc u]; exact add_le_add_right a1 _, by rw [add_assoc u, add_assoc u]; exact add_le_add_right a2 _⟩

/-- Every finite set from a multiple of `ε₀` on has copies in each earlier block, beyond each point of it. -/
theorem recur (hs : s < ε₀) {B : Type} [Finite B] (y : B → O) (hy : ∀ b, y b / ε₀ ≠ 0) (μ₀ : O) {ξ : O} (hξ : ξ < ε₀) :
    ∃ y' : B → O, Sim (fun x : O => x % ω ^ s) (All s) y y' ∧ ∀ b, ∃ p, ξ < p ∧ p < ε₀ ∧ y' b = ε₀ * μ₀ + p := by
  classical
  cases nonempty_fintype B
  have hz : ∀ b, y b % ε₀ < ε₀ := fun b => mod_lt _ eps_ne
  have ey : ∀ b, y b = ε₀ * (y b / ε₀) + y b % ε₀ := fun b => (div_add_mod _ _).symm
  obtain ⟨m, hm, hm1⟩ : ∃ m < ε₀, ∀ b, y b % ε₀ < ω ^ m := by
    obtain ⟨b, hb, hmax⟩ := (insert 0 (Finset.univ.image fun b => y b % ε₀)).exists_max_image id ⟨_, Finset.mem_insert_self _ _⟩
    have hbε : b < ε₀ := by
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact epsilon_pos 0
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb; exact hz a
    exact ⟨b, hbε, fun a => (hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))).trans_lt (lt_pow hbε)⟩
  obtain ⟨U, E, h1, h2⟩ := stairs hs hm (Finset.univ.image fun b => y b / ε₀) ξ hξ
  have mem : ∀ b, y b / ε₀ ∈ Finset.univ.image fun b => y b / ε₀ := fun b => Finset.mem_image_of_mem _ (Finset.mem_univ b)
  let p : B → O := fun b => U (y b / ε₀) + y b % ε₀
  have pε : ∀ b, p b < ε₀ := fun b => add_eps (h1 _ (mem b)).2.1 (hz b)
  have pξ : ∀ b, ξ < p b := fun b => (h1 _ (mem b)).1.trans_le le_self_add
  have p0 : ∀ b, p b ≠ 0 := fun b => (bot_le.trans_lt (pξ b)).ne'
  have up : ∀ a b, y a / ε₀ < y b / ε₀ → p a < p b := fun a b l =>
    (((add_lt_add_iff_left _).2 (hm1 a)).trans_le (h2 _ (mem a) _ (mem b) l).1).trans_le le_self_add
  have lt_iff : ∀ a b, y a < y b ↔ p a < p b := fun a b => by
    rcases lt_trichotomy (y a / ε₀) (y b / ε₀) with l | l | l
    · refine iff_of_true ?_ (up a b l)
      by_contra c
      exact absurd (div_le_left (not_lt.1 c) _) (not_le.2 l)
    · conv_lhs => rw [ey a, ey b, l, add_lt_add_iff_left]
      simp only [p, l, add_lt_add_iff_left]
    · refine iff_of_false (fun c => ?_) (up b a l).not_gt
      exact absurd (div_le_left c.le _) (not_le.2 l)
  refine ⟨fun b => ε₀ * μ₀ + p b, ⟨fun a b => by rw [add_lt_add_iff_left]; exact lt_iff a b, fun a => ?_, fun a b => ?_⟩, fun b => ⟨p b, pξ b, pε b, rfl⟩⟩
  · obtain ⟨θ, hθ⟩ := (h1 _ (mem a)).2.2.1
    show y a % ω ^ s = (ε₀ * μ₀ + p a) % ω ^ s
    rw [col_eps hs]
    conv_lhs => rw [ey a, col_eps hs]
    exact (col_shift (by rw [hθ]; exact mul_iff.2 le_self_add) _).symm
  · rw [all_in (pε a) (pε b) (p0 a)]
    rcases lt_trichotomy (y b) (y a) with l | l | l
    · exact iff_of_false (fun c => absurd c.1 (not_le.2 l)) (fun c => absurd c.le (not_le.2 ((lt_iff b a).1 l)))
    · have e : p a = p b := le_antisymm (not_lt.1 fun c => absurd ((lt_iff b a).2 c) l.not_lt) (not_lt.1 fun c => absurd ((lt_iff a b).2 c) l.not_gt)
      exact iff_of_true ⟨l.ge, .inl l.symm⟩ (.inl e)
    have lp := (lt_iff a b).1 l
    have dle : y a / ε₀ ≤ y b / ε₀ := div_le_left l.le _
    obtain ⟨θ, hθ⟩ := (h1 _ (mem a)).2.2.1
    have small := (h1 _ (mem a)).2.2.2
    rcases eq_or_ne (y a % ε₀) 0 with z0 | z0
    · -- a multiple of `ε₀`
      have pa : p a = θ + ω ^ (s + E (y a / ε₀)) := by simp only [p, z0, add_zero]; exact hθ
      refine iff_of_true ⟨l.le, .inr (.inl ⟨fun c => hy a (by rw [c, Ordinal.zero_div]), z0⟩)⟩ ((rel_iff pa).2 ⟨lp.le, ?_⟩)
      have pa' : p a = U (y a / ε₀) := by simp only [p, z0, add_zero]
      rw [r_add, pa']
      rcases dle.eq_or_lt with d | d
      · simp only [p, ← d]; exact add_le_add_right ((hm1 b).le.trans small) _
      · exact (add_le_add_right (hm1 b).le _).trans (h2 _ (mem a) _ (mem b) d).2
    · rcases dle.eq_or_lt with d | d
      · conv_lhs => rw [ey a, ey b, ← d]
        rw [all_in (hz a) (hz b) z0]
        simp only [p, ← d]; exact (rel_shift z0).symm
      · refine iff_of_false ?_ ?_
        · rw [ey a]
          refine all_out (hz a) z0 ?_
          exact (mul_le_iff_le_div eps_ne).2 (Order.add_one_le_of_lt d)
        · intro c
          obtain ⟨θ', e, he⟩ := last_exists _ z0
          have pa : p a = (U (y a / ε₀) + θ') + ω ^ e := by simp only [p]; rw [add_assoc, ← he]
          have c1 := ((rel_iff pa).1 c).2
          have c2 := (closedM (s := s) he (hm1 a) (hz a)).2
          refine absurd c1 (not_le.2 ?_)
          simp only [p]; rw [add_assoc]
          exact (((add_lt_add_iff_left _).2 c2).trans_le (h2 _ (mem a) _ (mem b) d).1).trans_le le_self_add

/-- What `down` shows: a finite set from `θ` to the end of the reach of `θ + ω ^ e` cannot be kept with this point moved down. -/
theorem stuck {x θ e : O} (hx : x < ε₀) (he : x = θ + ω ^ e) : ∃ G : Finset O, θ ∈ G ∧ x ∈ G ∧ (∀ g ∈ G, θ ≤ g ∧ g ≤ x + r s e) ∧
    ∀ f : O → O, Keeps s G f → f θ = θ → ¬ f x < x := by
  classical
  have eε := last_lt he hx
  have hθ : θ < x := by rw [he]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  obtain ⟨i, i1, i2⟩ : ∃ i < ε₀, r s e = ρ s i := by
    rcases cases_e s e with h | ⟨i, rfl, hi⟩
    · exact ⟨0, epsilon_pos 0, by rw [r_small h, ρ_zero]⟩
    · exact ⟨i, hi.trans_lt eε, r_add s i⟩
  obtain ⟨G, G0, G1, G2, G3⟩ := witness (s := s) i1 x
  rw [← i2] at G1 G2 G3
  have mG : G ⊆ insert θ G := fun g hg => Finset.mem_insert_of_mem hg
  refine ⟨insert θ G, Finset.mem_insert_self _ _, mG G0, fun g hg => ?_, fun f K fθ m2 => ?_⟩
  · rcases Finset.mem_insert.1 hg with rfl | hg
    · exact ⟨le_rfl, hθ.le.trans le_self_add⟩
    · exact ⟨hθ.le.trans (G2 g hg).1, (G2 g hg).2⟩
  · have a1 := G3 f (K.sub mG)
    have m0 := mG G0
    have m1 := mG G1
    rw [he] at a1 m0 m1 m2
    have := step eε K (Finset.mem_insert_self _ _) m0 m1 a1
    rw [fθ] at this
    exact absurd m2 (not_lt.2 this)

/-- **The relation `≤₁` for all ordinals.** -/
theorem rule_all {R : O → O → Prop} (hs : s < ε₀) (h : Res (fun x : O => x % ω ^ s) R) (α β : O) : R α β ↔ All s α β := by
  classical
  induction β using WellFoundedLT.induction generalizing α with
  | ind β ih =>
    rcases lt_trichotomy β α with l | rfl | l
    · exact iff_of_false (fun c => absurd (h.le c) (not_le.2 l)) (fun c => absurd c.1 (not_le.2 l))
    · exact iff_of_true (h.refl _) ⟨le_rfl, .inl rfl⟩
    have simi : ∀ {B : Type} {y y' : B → O}, (∀ b, y b < β) → (∀ b, y' b < β) → Sim (fun x : O => x % ω ^ s) (All s) y y' →
        Sim (fun x : O => x % ω ^ s) R y y' := fun h1 h2 k => (sim_congr (fun a b => ih _ (h1 b) _) (fun a b => ih _ (h2 b) _)).2 k
    have ea : α = ε₀ * (α / ε₀) + α % ε₀ := (div_add_mod _ _).symm
    have ap : α % ε₀ < ε₀ := mod_lt _ eps_ne
    set ν := α / ε₀ with hν
    set p := α % ε₀ with hp
    by_cases p0 : p = 0
    · -- multiples of `ε₀`
      rw [p0, add_zero] at ea
      rcases eq_or_ne ν 0 with ν0 | ν0
      · have a0 : α = 0 := by rw [ea, ν0, mul_zero]
        refine iff_of_false (fun c => ?_) ?_
        · obtain ⟨w, -, w2, -⟩ := ((h α β).1 c).2 (Fin 1) (fun _ => 0) fun _ => bot_le.trans_lt l
          rw [a0] at w2; exact absurd (w2 0) (not_lt.2 bot_le)
        · rintro ⟨-, c | c | c⟩
          exacts [l.ne c, c.1 a0, c.1 (hp ▸ p0)]
      refine iff_of_true ?_ (ea ▸ all_mul (ea ▸ l.le) ν0)
      have pos : 0 < α := by rw [ea]; exact pos_iff_ne_zero.2 (mul_ne_zero eps_ne ν0)
      refine (h.iff_recur l).2 ⟨⟨0, pos⟩, fun B _ y hy ξ hξ => ?_⟩
      have hξν : ξ / ε₀ < ν := by
        by_contra c
        exact absurd ((mul_le_iff_le_div eps_ne).2 (not_lt.1 c)) (not_le.2 (ea ▸ hξ))
      obtain ⟨y', k1, k2⟩ := recur hs y (fun b c => by
        have : ν ≤ y b / ε₀ := div_le_left (hy b).1 _
        rw [c] at this; exact ν0 (le_antisymm this bot_le)) (ξ / ε₀) (mod_lt ξ eps_ne)
      have low : ∀ b, ξ < y' b ∧ y' b < α := fun b => by
        obtain ⟨q, q1, q2, q3⟩ := k2 b
        rw [q3]
        constructor
        · conv_lhs => rw [← div_add_mod ξ ε₀]
          exact (add_lt_add_iff_left _).2 q1
        · refine ((add_lt_add_iff_left _).2 q2).trans_le ?_
          rw [← mul_add_one]; conv_rhs => rw [ea]
          exact mul_le_mul_right (Order.add_one_le_of_lt hξν) _
      exact ⟨y', simi (fun b => (hy b).2) (fun b => (low b).2.trans l) k1, low⟩
    · -- points inside a block
      obtain ⟨θ, e, he⟩ := last_exists p p0
      have pe : p + r s e < ε₀ := by
        have := (closedM (s := s) (a := ε₀) he (by rwa [omega0_opow_epsilon]) ap).2
        rwa [omega0_opow_epsilon] at this
      by_cases hb : β ≤ α + r s e
      · -- `β` is in the reach
        obtain ⟨q, hq⟩ := exists_add_of_le ((le_self_add : ε₀ * ν ≤ ε₀ * ν + p).trans (ea ▸ l.le))
        have q1 : p < q := by rw [ea, hq] at l; exact lt_of_add_lt_add_left l
        have q2 : q ≤ p + r s e := by rw [ea, hq, add_assoc] at hb; exact le_of_add_le_add_left hb
        have rel : Rel s p q := (rel_iff he).2 ⟨q1.le, q2⟩
        have qε := q2.trans_lt pe
        refine iff_of_true ?_ (by rw [ea, hq]; exact (all_in ap qε p0).2 rel)
        have R1 := (h.iff_recur q1).1 ((rule h qε).2 rel)
        refine (h.iff_recur l).2 ⟨⟨0, bot_le.trans_lt (ea ▸ (pos_iff_ne_zero.2 p0).trans_le le_add_self)⟩, fun B _ y hy ξ hξ => ?_⟩
        have : ∀ b, ∃ t, y b = ε₀ * ν + t ∧ p ≤ t ∧ t < q := fun b => by
          obtain ⟨t, ht⟩ := exists_add_of_le ((le_self_add : ε₀ * ν ≤ ε₀ * ν + p).trans (ea ▸ (hy b).1))
          have h1 := (hy b).1; have h2 := (hy b).2
          rw [ht] at h1 h2; rw [ea] at h1; rw [hq] at h2
          exact ⟨t, ht, le_of_add_le_add_left h1, lt_of_add_lt_add_left h2⟩
        choose t t1 t2 t3 using this
        obtain ⟨ξ', x1, x2⟩ : ∃ ξ' < p, ξ ≤ ε₀ * ν + ξ' := by
          rcases le_total (ε₀ * ν) ξ with c | c
          · obtain ⟨ξ', rfl⟩ := exists_add_of_le c
            exact ⟨ξ', by rw [ea] at hξ; exact lt_of_add_lt_add_left hξ, le_rfl⟩
          · exact ⟨0, pos_iff_ne_zero.2 p0, by rwa [add_zero]⟩
        obtain ⟨t', k1, k2⟩ := R1.2 B t (fun b => ⟨t2 b, t3 b⟩) ξ' x1
        have tε : ∀ b, t b < ε₀ := fun b => (t3 b).trans qε
        have tε' : ∀ b, t' b < ε₀ := fun b => (k2 b).2.trans ap
        have low : ∀ b, ξ < ε₀ * ν + t' b ∧ ε₀ * ν + t' b < α := fun b =>
          ⟨x2.trans_lt ((add_lt_add_iff_left _).2 (k2 b).1), (((add_lt_add_iff_left _).2 (k2 b).2).trans_eq ea.symm)⟩
        refine ⟨fun b => ε₀ * ν + t' b, simi (fun b => (hy b).2) (fun b => (low b).2.trans l) ⟨fun a b => ?_, fun a => ?_, fun a b => ?_⟩, low⟩
        · rw [t1, t1, add_lt_add_iff_left, add_lt_add_iff_left]; exact k1.1 a b
        · simp only [t1, col_eps hs]; exact k1.2.1 a
        · rw [t1, t1, all_in (tε a) (tε b) ((pos_iff_ne_zero.2 p0).trans_le (t2 a)).ne', all_in (tε' a) (tε' b) (bot_le.trans_lt (k2 a).1).ne',
            ← rule h (tε b), ← rule h (tε' b)]
          exact k1.2.2 a b
      · -- `β` is beyond the reach
        push Not at hb
        refine iff_of_false (fun c => ?_) (fun c => ?_)
        · obtain ⟨G, G0, G1, G2, G3⟩ := stuck (s := s) ap he
          let q := G.equivFin
          have hθ : ε₀ * ν + θ < α := by
            conv_rhs => rw [ea, he]
            exact (add_lt_add_iff_left _).2 (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
          have lG : ∀ g ∈ G, ε₀ * ν + g < β := fun g hg => by
            refine lt_of_le_of_lt ?_ hb
            conv_rhs => rw [ea, add_assoc]
            exact add_le_add_right (G2 g hg).2 _
          have gε : ∀ g ∈ G, g < ε₀ := fun g hg => (G2 g hg).2.trans_lt pe
          obtain ⟨w, ⟨w1, wc, w2⟩, w3, w4⟩ := ((h α β).1 c).2 (Fin G.card) (fun i => ε₀ * ν + (q.symm i).1) fun i => lG _ (q.symm i).2
          have wθ : w (q ⟨θ, G0⟩) = ε₀ * ν + θ := by rw [w4 _ (by simpa using hθ)]; simp
          have wge : ∀ g (hg : g ∈ G), ε₀ * ν + θ ≤ w (q ⟨g, hg⟩) := fun g hg => by
            rcases (G2 g hg).1.eq_or_lt with rfl | c
            · exact wθ.ge
            · rw [← wθ]; refine ((w1 _ _).1 ?_).le; simpa using c
          have wt : ∀ g (hg : g ∈ G), ∃ t, w (q ⟨g, hg⟩) = ε₀ * ν + t ∧ θ ≤ t ∧ t < p := fun g hg => by
            obtain ⟨t, ht⟩ := exists_add_of_le ((le_self_add : ε₀ * ν ≤ ε₀ * ν + θ).trans (wge g hg))
            have h1 := wge g hg; have h2 := w3 (q ⟨g, hg⟩)
            rw [ht] at h1 h2; rw [ea] at h2
            exact ⟨t, ht, le_of_add_le_add_left h1, lt_of_add_lt_add_left h2⟩
          choose t t1 t2 t3 using wt
          let f : O → O := fun x => if hx : x ∈ G then t x hx else 0
          have hf : ∀ x (hx : x ∈ G), f x = t x hx := fun x hx => dif_pos hx
          have tε : ∀ g hg, t g hg < ε₀ := fun g hg => (t3 g hg).trans ap
          have flt : ∀ g ∈ G, ∀ g' ∈ G, g < g' → f g < f g' := fun g hg g' hg' c => by
            rw [hf g hg, hf g' hg', ← add_lt_add_iff_left (ε₀ * ν), ← t1, ← t1, ← w1]; simpa using c
          refine G3 f ⟨flt, fun g hg => ?_, fun g hg g' hg' c => ?_, fun g hg => by rw [hf g hg]; exact tε g hg⟩ ?_ (by rw [hf p G1]; exact t3 p G1)
          · have := wc (q ⟨g, hg⟩)
            simp only [Equiv.symm_apply_apply, t1, col_eps hs] at this
            rw [hf g hg]; exact this.symm
          · rcases eq_or_ne g 0 with rfl | g0
            · have : g' = 0 := by by_contra c'; exact not_rel_zero c' c
              subst this; exact .inl rfl
            rcases c.le.eq_or_lt with rfl | cl
            · exact .inl rfl
            have hg0 : f g ≠ 0 := by
              rcases (G2 g hg).1.eq_or_lt with c' | c'
              · rw [hf g hg]
                exact ((pos_iff_ne_zero.2 (c' ▸ g0)).trans_le (t2 g hg)).ne'
              · exact (bot_le.trans_lt (flt θ G0 g hg c')).ne'
            have a1 : All s (ε₀ * ν + g) (ε₀ * ν + g') := (all_in (gε g hg) (gε g' hg') g0).2 c
            have a2 := (w2 (q ⟨g, hg⟩) (q ⟨g', hg'⟩)).1 (by simpa using (ih _ (lG g' hg') _).2 a1)
            have a3 := (ih _ ((w3 _).trans l) _).1 a2
            rw [t1, t1] at a3
            rw [hf g hg] at hg0
            rw [hf g hg, hf g' hg']; exact (all_in (tε g hg) (tε g' hg') hg0).1 a3
          · rw [hf θ G0]
            have := t1 θ G0; rw [wθ] at this; exact (add_left_cancel this).symm
        · rw [ea] at c
          rcases lt_or_ge β (ε₀ * (ν + 1)) with c1 | c1
          · obtain ⟨q, hq⟩ := exists_add_of_le ((le_self_add : ε₀ * ν ≤ ε₀ * ν + p).trans (ea ▸ l.le))
            have qε : q < ε₀ := by rw [hq, mul_add_one] at c1; exact lt_of_add_lt_add_left c1
            rw [hq] at c hb
            rw [ea, add_assoc] at hb
            exact absurd ((rel_iff he).1 ((all_in ap qε p0).1 c)).2 (not_le.2 (lt_of_add_lt_add_left hb))
          · exact all_out ap p0 c1 c

/-- **The least point that reaches everything is `ε₀`.** -/
theorem place {R : O → O → Prop} (hs : s < ε₀) (h : Res (fun x : O => x % ω ^ s) R) :
    (∀ β, ε₀ ≤ β → R ε₀ β) ∧ ∀ x < (ε₀ : O), ∃ β, x ≤ β ∧ ¬ R x β := by
  refine ⟨fun β hβ => (rule_all hs h _ _).2 ⟨hβ, .inr (.inl ⟨eps_ne, by simp⟩)⟩, fun x hx => ⟨ε₀, hx.le, fun c => ?_⟩⟩
  rcases ((rule_all hs h _ _).1 c).2 with c | c | c
  · exact hx.ne c
  · rw [mod_eq_of_lt hx] at c; exact c.1 c.2
  · have := c.2.1; rw [div_eq_zero_of_lt hx, div_self eps_ne] at this; exact zero_ne_one this

#print axioms place
end LogicUnity.CrossRepo.RoadFoothillsPlaceMod
