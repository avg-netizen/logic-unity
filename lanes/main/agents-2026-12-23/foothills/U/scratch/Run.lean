import LogicUnity.CrossRepo.RoadFoothillsMonadicMod

/-!
# How many steps a recursion of types needs

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled patterns, or on the systems E and I.

`Run` is pure algebra and mentions no relation on the ordinals: a monoid `S` with maps `w` ("`ω` copies"; `w (x * y) = x * w (y * x)`) and `R`, two sequences `m`, `t`
of elements of `S`, and a step function `g`, with `m (c + 1) = w (m c * R (t c))`, limits, and `t (g l + a) = m l * R (t l) * t a`.

* `Run.stop`: if `m` does not change from `c` to `g^[N + 1] c`, `N` the number of elements of `S`, it does not change later.
* `Run.upper`: from `g^[j] z` on `m` does not change, for every `z` and every `j ≥ N ^ 2`.
* `run_mod`: `≤₁` over the order with the colours modulo `ω ^ s` is an example, with `g l = ω ^ (s + l)`; `s = 0` is the order alone.
* `classes`: so for `j ≥ N ^ 2` each sentence with quantifiers over points and sets, of a depth with `N` types, has its final truth value at `ω ^ (s + g^[j] z)`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsRun
open Ordinal hiding add
open Set RoadFoothillBase RoadFoothillsRuleMod RoadFoothillsTypes RoadFoothillsFamily RoadFoothillsMonadicMod
open RoadFoothillsRule (lt_pow pow_eps add_pow pow_mono pow_lt)
open RoadFoothillsTowerMod (add_eps)
open RoadFoothillsMonadic (MF Holds dep monadic holds_iff)
open RoadFoothillsCertificate (upto)
abbrev Od := Ordinal.{0}

variable {S : Type*} [Monoid S]

structure Run (w R : S → S) (κ : Od) (g : Od → Od) (m t : Od → S) : Prop where
  law : ∀ x y, w (x * y) = x * w (y * x)
  sκ : ∀ c < κ, c + 1 < κ
  gκ : ∀ c < κ, g c < κ
  g_lt : ∀ c < κ, c < g c
  succ : ∀ c < κ, m (c + 1) = w (m c * R (t c))
  lim : ∀ a ≤ κ, ∀ d < a, (∀ c < a, c + 1 < a) → ∃ c, d ≤ c ∧ c < a ∧ m a = w (m c * R (t c))
  down : ∀ c a, c ≤ a → a ≤ κ → ∃ y, m a = m c * y
  at' : ∀ l a, a < g (l + 1) → g l + a < κ → t (g l + a) = m l * R (t l) * t a
  add : ∀ l b a, l < b → a < g b → g l + a < g b
  split : ∀ x < κ, ∀ c, g c ≤ x → ∃ l a, c ≤ l ∧ l < x ∧ a < x ∧ a < g (l + 1) ∧ x = g l + a

namespace Run
variable {w R : S → S} {κ : Od} {g : Od → Od} {m t : Od → S} (H : Run w R κ g m t)
include H

theorem itκ {c : Od} (hc : c < κ) (k : ℕ) : g^[k] c < κ := by
  induction k with
  | zero => exact hc
  | succ k ih => rw [Function.iterate_succ_apply']; exact H.gκ _ ih

theorem it_le {c : Od} (hc : c < κ) {i j : ℕ} (h : i ≤ j) : g^[i] c ≤ g^[j] c := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (H.g_lt _ (H.itκ hc _)).le

theorem pred {a x : Od} (h : a < x) (hx : x ≤ κ) : ∃ d, a ≤ d ∧ d < x ∧ m x = w (m d * R (t d)) := by
  by_cases hl : ∀ d < x, d + 1 < x
  · exact H.lim x hx a h hl
  · push Not at hl
    obtain ⟨d, d1, d2⟩ := hl
    have e : x = d + 1 := le_antisymm d2 (Order.add_one_le_of_lt d1)
    subst e
    exact ⟨d, Order.lt_add_one_iff.1 h, d1, H.succ d (d1.trans_le hx)⟩

variable [Finite S]

/-- If `m` stays the same for `N + 1` steps, it stays the same for ever. -/
theorem stop {c : Od} (hc : c < κ) (h : ∀ a, c ≤ a → a ≤ g^[Nat.card S + 1] c → m a = m c) : ∀ a, c ≤ a → a ≤ κ → m a = m c := by
  let U : ℕ → Set S := fun r => t '' Ico c (g^[r + 1] c)
  have mono : ∀ r, U r ⊆ U (r + 1) := fun r => image_mono (Ico_subset_Ico_right (H.it_le hc (by omega)))
  obtain ⟨r, hr, e⟩ : ∃ r < Nat.card S, U (r + 1) ⊆ U r := by
    by_contra k
    push Not at k
    have : ∀ r ≤ Nat.card S, r + 1 ≤ (U r).ncard := fun r => by
      induction r with
      | zero =>
        intro _
        have : (U 0).Nonempty := ⟨_, c, ⟨le_rfl, H.g_lt c hc⟩, rfl⟩
        exact (Set.ncard_pos (Set.toFinite _)).2 this
      | succ r ih =>
        intro hr
        have := Set.ncard_lt_ncard (ssubset_iff_subset_not_subset.2 ⟨mono r, k r (by omega)⟩) (Set.toFinite _)
        have := ih (by omega); omega
    have h1 := this _ le_rfl
    have h2 := Set.ncard_le_ncard (Set.subset_univ (U (Nat.card S))) (Set.toFinite _)
    rw [Set.ncard_univ] at h2; omega
  set y := g^[r + 1] c with hy
  have cy : c ≤ y := H.it_le hc (Nat.zero_le _)
  have yκ : y < κ := H.itκ hc _
  have big : g^[r + 1 + 1] c = g y := Function.iterate_succ_apply' _ _ _
  have gy : y < g y := H.g_lt y yκ
  have H' : ∀ l, c ≤ l → l ≤ y → m l = m c := fun l h1 h2 => h l h1 (h2.trans (H.it_le hc (by omega)))
  have key : ∀ δ, c ≤ δ → δ < y → ∀ ε < y, m c * R (t δ) * t ε ∈ U r := by
    intro δ h1 h2 ε h3
    rcases lt_or_ge ε (g (δ + 1)) with k | k
    · have lt : g δ + ε < g y := H.add δ y ε h2 (h3.trans gy)
      refine e ⟨g δ + ε, ⟨h1.trans ((H.g_lt δ (h2.trans yκ)).le.trans le_self_add), by rw [big]; exact lt⟩, ?_⟩
      rw [H.at' δ ε k (lt.trans (H.gκ y yκ)), H' δ h1 h2.le]
    · obtain ⟨l, a, l1, l2, -, l4, l5⟩ := H.split ε (h3.trans yκ) _ k
      have cl : c ≤ l := h1.trans (le_self_add.trans l1)
      refine ⟨ε, ⟨cl.trans l2.le, h3⟩, ?_⟩
      have e1 : t ε = m c * (R (t l) * t a) := by
        conv_lhs => rw [l5]
        rw [H.at' l a l4 (by rw [← l5]; exact h3.trans yκ), H' l cl (l2.trans h3).le, mul_assoc]
      have e2 : m c = w (m c * R (t δ)) := by
        have := H.succ δ (h2.trans yκ)
        rwa [H' (δ + 1) (h1.trans le_self_add) (Order.add_one_le_of_lt h2), H' δ h1 h2.le] at this
      have e3 : m c * R (t δ) * m c = m c := by
        have := H.law (m c * R (t δ)) 1
        rw [mul_one, one_mul, ← e2] at this
        exact this.symm
      rw [e1, ← mul_assoc (m c * R (t δ)), e3]
  have all : ∀ x, c ≤ x → (x ≤ κ → m x = m c) ∧ (x < κ → t x ∈ U r) := fun x => by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro cx
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · rcases cx.eq_or_lt with rfl | cx
        · rfl
        obtain ⟨d, d1, d2, d3⟩ := H.pred cx hx
        obtain ⟨i1, i2⟩ := ih d d2 d1
        obtain ⟨δ, δ1, δ2⟩ := i2 (d2.trans_le hx)
        have := H.succ δ (δ1.2.trans yκ)
        rw [H' (δ + 1) (δ1.1.trans le_self_add) (Order.add_one_le_of_lt δ1.2), H' δ δ1.1 δ1.2.le] at this
        rw [d3, i1 (d2.le.trans hx), ← δ2]; exact this.symm
      · rcases lt_or_ge x y with k | k
        · exact ⟨x, ⟨cx, k⟩, rfl⟩
        have gc : g c ≤ x := by
          have := H.it_le hc (i := 1) (j := r + 1) (by omega)
          exact le_trans this k
        obtain ⟨l, a, l1, l2, l3, l4, l5⟩ := H.split x hx c gc
        obtain ⟨i1, i2⟩ := ih l l2 l1
        obtain ⟨δ, δ1, δ2⟩ := i2 (l2.trans hx)
        obtain ⟨ε, ε1, ε2⟩ : ∃ ε < y, t ε = t a := by
          rcases lt_or_ge a c with q | q
          · exact ⟨a, q.trans_le cy, rfl⟩
          · obtain ⟨ε, h1, h2⟩ := (ih a l3 q).2 (l3.trans hx); exact ⟨ε, h1.2, h2⟩
        have e1 : t x = m c * R (t δ) * t ε := by
          conv_lhs => rw [l5]
          rw [H.at' l a l4 (by rwa [← l5]), i1 (l2.trans hx).le, δ2, ε2]
        rw [e1]; exact key δ δ1.1 δ1.2 ε ε1
  exact fun a h1 h2 => (all a h1).1 h2

/-- If `m` changes after `c`, a value that did not occur before occurs within `N + 1` steps. -/
theorem new_value {c : Od} (hc : c < κ) (h : ¬ ∀ a, c ≤ a → a ≤ κ → m a = m c) : ∃ b ≤ g^[Nat.card S + 1] c, c < b ∧ ∀ a ≤ c, m b ≠ m a := by
  have ne : ∃ b, c ≤ b ∧ b ≤ g^[Nat.card S + 1] c ∧ m b ≠ m c := by
    by_contra k; push Not at k; exact h (H.stop hc k)
  obtain ⟨b, ⟨b1, b2, b3⟩, -⟩ := (wellFounded_lt (α := Od)).has_min {b | c ≤ b ∧ b ≤ g^[Nat.card S + 1] c ∧ m b ≠ m c} ne
  have cb : c < b := lt_of_le_of_ne b1 fun e => b3 (by rw [e])
  have bκ : b ≤ κ := b2.trans (H.itκ hc _).le
  refine ⟨b, b2, cb, fun a ha e => ?_⟩
  rcases ha.eq_or_lt with rfl | ac
  · exact b3 e
  obtain ⟨d, d1, d2, d3⟩ := H.pred cb bκ
  obtain ⟨d', d1', d2', d3'⟩ := H.pred ac hc.le
  obtain ⟨z, hz⟩ := H.down a d (ac.le.trans d1) (d2.le.trans bκ)
  obtain ⟨y1, h1⟩ := H.down c b cb.le bκ
  obtain ⟨y2, h2⟩ := H.down a d' d1' (d2'.le.trans hc.le)
  obtain ⟨y3, h3⟩ := H.down d b d2.le bκ
  obtain ⟨y4, h4⟩ := H.down d' d (d2'.le.trans d1) (d2.le.trans bκ)
  refine b3 (RoadFoothillsSteady.next_eq H.law d3 (z := z) (by rw [e]; exact hz) d3' (z' := y1 * y2) ?_ (y := y3 * y2) ?_ h4)
  · rw [← mul_assoc, ← h1, e]; exact h2
  · rw [← mul_assoc, ← h3, e]; exact h2

/-- **With `N` elements nothing changes from step `N ^ 2` on**, wherever one starts. -/
theorem upper {z : Od} (hz : z < κ) {j : ℕ} (hj : Nat.card S ^ 2 ≤ j) : ∀ a, g^[j] z ≤ a → a ≤ κ → m a = m (g^[j] z) := by
  set N := Nat.card S with hN
  let C : ℕ → Prop := fun j => ∀ a, g^[j] z ≤ a → a ≤ κ → m a = m (g^[j] z)
  have key : ∀ i, (∃ k < i, C ((N + 1) * k)) ∨ i + 1 ≤ (m '' Iic (g^[(N + 1) * i] z)).ncard := fun i => by
    induction i with
    | zero => exact .inr ((Set.ncard_pos (Set.toFinite _)).2 ⟨_, _, mem_Iic.2 le_rfl, rfl⟩)
    | succ i ih =>
      rcases ih with ⟨k, h1, h2⟩ | ih
      · exact .inl ⟨k, by omega, h2⟩
      by_cases hC : C ((N + 1) * i)
      · exact .inl ⟨i, by omega, hC⟩
      obtain ⟨b, h1, h2, h3⟩ := H.new_value (H.itκ hz _) hC
      have e : g^[N + 1] (g^[(N + 1) * i] z) = g^[(N + 1) * (i + 1)] z := by
        rw [show (N + 1) * (i + 1) = (N + 1) + (N + 1) * i by ring]; exact (Function.iterate_add_apply _ _ _ _).symm
      rw [← hN, e] at h1
      refine .inr (lt_of_le_of_lt ih (Set.ncard_lt_ncard (ssubset_iff_subset_not_subset.2 ⟨image_mono (Iic_subset_Iic.2 (h2.le.trans h1)), fun k => ?_⟩) (Set.toFinite _)))
      obtain ⟨a, ha, e⟩ := k ⟨b, h1, rfl⟩
      exact h3 a ha e.symm
  rcases key N with ⟨k, h1, h2⟩ | h
  · have l : (N + 1) * k ≤ j := by
      obtain ⟨d, hd⟩ : ∃ d, N = k + 1 + d := ⟨N - (k + 1), by omega⟩
      refine le_trans ?_ hj
      rw [hd]; nlinarith
    exact fun a h3 h4 => (h2 a ((H.it_le hz l).trans h3) h4).trans (h2 _ (H.it_le hz l) (H.itκ hz j).le).symm
  · have h2 := Set.ncard_le_ncard (Set.subset_univ (m '' Iic (g^[(N + 1) * N] z))) (Set.toFinite _)
    rw [Set.ncard_univ, ← hN] at h2; omega
end Run

/-! ### The order with colours -/

variable {s : Od} {Q : Od → Od → Prop}

theorem run_mod (K : Cong) (J : Mark s Q) (hs : s < ε₀) : Run K.w K.R ε₀ (fun l => ω ^ (s + l)) (m K s Q) (t K s Q) where
  law := K.w_mul
  sκ := fun _ => RoadFoothillsCertificate.succ_eps
  gκ := fun _ hc => pow_eps (add_eps hs hc)
  g_lt := fun c hc => (le_add_self : c ≤ s + c).trans_lt (lt_pow (add_eps hs hc))
  succ := fun _ hc => m_succ J hs hc
  lim := fun _ ha _ hd hl => m_lim J hs ha hd hl
  down := fun c a h ha => ⟨K.cl (sub Q (Ico (ω ^ (s + c)) (ω ^ (s + a)))), K.isoCl (iso_down J hs h ha).some⟩
  at' := fun l a h1 h2 => t_add J hs (by rwa [add_assoc]) h2
  add := fun l b a h1 h2 => add_pow (pow_lt ((add_lt_add_iff_left s).2 h1)) h2
  split := fun x hx c h => by
    have x0 : x ≠ 0 := ((opow_pos _ omega0_pos).trans_le h).ne'
    obtain ⟨l, a, l1, l2, e, h1, hl⟩ := RoadFoothillsCertificate.split hx x0
    have sl : s + c ≤ l := by rw [← hl]; exact (opow_le_iff_le_log one_lt_omega0 x0).1 h
    obtain ⟨i, rfl⟩ := exists_add_of_le (le_self_add.trans sl)
    exact ⟨i, a, le_of_add_le_add_left sl, (le_add_self : i ≤ s + i).trans_lt l1, l2, by rwa [← add_assoc], e⟩

/-- **The number of steps, for sentences.** Let `N` be the number of types of depth `n`, and `≤₁` resemblance over the order with the colours modulo `ω ^ s`, `s < ε₀`.
Start at any `z < ε₀` and go on with `l ↦ ω ^ (s + l)`. From step `N ^ 2` on each sentence of depth `≤ n` with quantifiers over points and over sets has the same
truth value in `(ω ^ (s + l), <, ≤₁)` as in `(ε₀, <, ≤₁)`. For `s = ω`, `z = 1` these are the first points of the classes `K'_h`. -/
theorem classes {R : Od → Od → Prop} (hs : s < ε₀) (h : Res (fun x : Od => x % ω ^ s) R) (n : ℕ) {z : Od} (hz : z < ε₀) {j : ℕ}
    (hj : Nat.card (monadic n).T ^ 2 ≤ j) (φ : MF 0) (hφ : dep φ ≤ n) :
    Holds (upto R ε₀) φ ↔ Holds (upto R (ω ^ (s + (fun l => ω ^ (s + l))^[j] z))) φ := by
  have H := run_mod (monadic n) (mark_rel s) hs
  have l := H.itκ hz j
  have C := (cert_iff (K := monadic n) (mark_rel s) hs l).2 (H.upper hz hj)
  have le : ω ^ (s + (fun l => ω ^ (s + l))^[j] z) ≤ ε₀ := (pow_eps (add_eps hs l)).le
  rw [holds_congr (fun _ _ hy => rule h hy) φ, holds_congr (fun _ _ hy => rule h (hy.trans_le le)) φ]
  exact (holds_iff (same_of_cert (mark_rel s) hs l C le_rfl l.le) φ hφ).symm

#print axioms Run.upper
#print axioms classes
end LogicUnity.CrossRepo.RoadFoothillsRun
