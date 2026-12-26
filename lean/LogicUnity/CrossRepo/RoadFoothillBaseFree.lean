import LogicUnity.CrossRepo.RoadFoothillBaseLeast
import LogicUnity.CrossRepo.RoadFoothillBaseOne
import LogicUnity.CrossRepo.RoadFoothillsMinimal
import LogicUnity.CrossRepo.RoadFoothillsPlaceMod

/-!
# Rule M over the ordinals: the points behind a power, and what a code can reach

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

The rule is `p (x, y) = y + lab x` for powers `y` of `ω` and `x < y`, with any `lab x ≤ x`; no marks. `All 0` is the relation
`≤₁` of the order alone, for all ordinals (`RoadFoothillsPlaceMod.rule_all`). Let `y = ω ^ a`, `1 ≤ a`; the next power is `ω ^ (a + 1)`.

* `value_tied`: a value `y + lab x` with `lab x > 0` reaches nothing.
* `free`: behind each `S` with `y + lab x < S` for all `x < y`, up to the next power, `≤₁` is `All 0` of the distances from `S`.
  `free_two`: `S = y * n` with `2 ≤ n` is always possible.
* `free_end`: a point `S + α`, `α > 0`, reaches the next power iff `α` is a multiple of `ε₀`.
* `not_past`: no point strictly between `y` and the next power reaches beyond the next power.
* `power_iff`: a power reaches another point iff it is a limit of powers.
* `start_reach`: `y * 2` reaches `y * 2 + 1`; `start_rule`: for M and a limit `y` of powers it reaches no more.
* `loss`: **the first point from `y` on, in the block of `y`, that a point `z ≤ y` does not reach is `y + (s + 1)` with `s + 1 < y`, or
  `y * 2 + (α + 2)` with `α + 2 < ε₀`.**
* `power_far`: **who reaches `y * n + α` from `y` or from below, with `ε₀ ≤ α`, reaches the next power.**
* `code_rule`, `code_end`: for M and labels `r, r' < y`, `r > 0`: the code of `r` reaches the code of `r'` iff `r` reaches `r'` over the order
  alone, and it reaches the next power iff `r` is a multiple of `ε₀`.
* `no_exact_lowering`: so a map of the labels that keeps `≤₁` between codes keeps "multiple of `ε₀`".
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Free

open Ordinal
open Jump (Cp ResP Gr)
open Region (refl le trans region)
open Lower (tied)
open Label (copy_on LimP labM labM_le labM_code)
open RoadFoothillsMinimal (exists_resP)
open RoadFoothillsPlaceMod (All rule_all eps_ne div_eq mod_eq all_in all_mul)
open RoadFoothillsRule (O add_pow pow_mono pow_lt last_exists)

/-! ### The order alone -/

theorem all_res : ResP (fun _ _ _ => False) (All 0) := by
  obtain ⟨R, hR⟩ := exists_resP (M := O) (P := fun _ _ _ => False)
  have h : Res (fun x : O => x % ω ^ (0 : O)) R := fun α β => by
    refine (hR α β).trans (and_congr_right fun _ => forall_congr' fun A => forall_congr' fun _ => forall_congr' fun z => forall_congr' fun _ => ?_)
    refine exists_congr fun w => and_congr_left fun _ => ?_
    exact ⟨fun k => ⟨k.1, fun a => by simp, k.2.2⟩, fun k => ⟨k.1, fun _ _ _ => Iff.rfl, k.2.2⟩⟩
  have e : R = All 0 := by
    funext a b; exact propext (rule_all (epsilon_pos 0) h a b)
  rwa [e] at hR

/-- The order alone below `κ`. -/
theorem res_Iio {R : O → O → Prop} (h : ResP (fun _ _ _ => False) R) (κ : O) :
    ResP (M := Set.Iio κ) (fun _ _ _ => False) fun a b => R a.1 b.1 := by
  intro α β
  constructor
  · intro k
    refine ⟨le h k, fun A _ z hz => ?_⟩
    obtain ⟨w, w1, w2, w3⟩ := ((h _ _).1 k).2 A (fun a => (z a).1) hz
    exact ⟨fun a => ⟨w a, (w2 a).trans α.2⟩, ⟨w1.1, fun _ _ _ => Iff.rfl, w1.2.2⟩, w2, fun a ha => Subtype.ext (w3 a ha)⟩
  · rintro ⟨l, k⟩
    refine (h _ _).2 ⟨l, fun A _ z hz => ?_⟩
    obtain ⟨w, w1, w2, w3⟩ := k A (fun a => ⟨z a, (hz a).trans β.2⟩) hz
    exact ⟨fun a => (w a).1, ⟨w1.1, fun _ _ _ => Iff.rfl, w1.2.2⟩, w2, fun a ha => congrArg Subtype.val (w3 a ha)⟩

/-- `≤₁` is continuous at limits. -/
theorem limit {M : Type*} [LinearOrder M] {P : M → M → M → Prop} {R : M → M → Prop} (h : ResP P R) {x α : M}
    (lim : ∀ s < α, ∃ s' < α, s < s') (hx : x < α) (k : ∀ γ < α, x ≤ γ → R x γ) : R x α := by
  refine (h x α).2 ⟨hx.le, fun A _ z hz => ?_⟩
  obtain ⟨t, h1, h2, h3⟩ := bounded_below lim hx z hz
  exact ((h x t).1 (k t h1 h2.le)).2 A z h3

/-- A point below `ω ^ b` that is no multiple of `ε₀` loses below `ω ^ b`. -/
theorem all_stop {α b : O} (hα : α < ω ^ b) (b0 : 0 < b) (h : α % ε₀ ≠ 0) : ∃ β < ω ^ b, α ≤ β ∧ ¬ All 0 α β := by
  have hp : α % ε₀ < ε₀ := mod_lt α eps_ne
  have ea : ε₀ * (α / ε₀) + α % ε₀ = α := div_add_mod α ε₀
  obtain ⟨θ, e, he⟩ := last_exists _ h
  have k1 : α % ε₀ < ω ^ b := (mod_le α ε₀).trans_lt hα
  have k2 := (RoadFoothillsRuleMod.closedM (s := 0) he k1 hp).2
  have k3 := (RoadFoothillsRuleMod.closedM (s := 0) (a := ε₀) he (by rwa [omega0_opow_epsilon]) hp).2
  have o1 : ∀ {c : O}, 0 < c → (1 : O) < ω ^ c := fun hc => by simpa using pow_lt hc
  have k4 := add_pow k2 (o1 b0)
  have k5 := add_pow k3 (o1 (epsilon_pos 0))
  rw [omega0_opow_epsilon] at k5
  refine ⟨ε₀ * (α / ε₀) + (α % ε₀ + RoadFoothillsRuleMod.r 0 e + 1), add_pow (lt_of_le_of_lt ?_ hα) k4, ?_, fun c => ?_⟩
  · exact mul_div_le α ε₀
  · conv_lhs => rw [← ea]
    rw [add_assoc]
    exact (add_le_add_iff_left _).2 le_self_add
  · conv at c => arg 2; rw [← ea]
    have := ((RoadFoothillsRuleMod.rel_iff he).1 ((all_in hp k5 h).1 c)).2
    exact absurd this (not_le.2 (lt_add_one _))

theorem all_far {α β : O} (h0 : α ≠ 0) (h : α % ε₀ = 0) (l : α ≤ β) : All 0 α β := ⟨l, .inr (.inl ⟨h0, h⟩)⟩

/-! ### Behind a power -/

variable {lab : O → O} {R : O → O → Prop}

theorem pow_mem {a : O} (ha : 1 ≤ a) : (ω : O) ^ a ∈ Label.Pow := ⟨a, ha, rfl⟩

/-- **A value reaches nothing.** -/
theorem value_tied (h : ResP (Gr Label.Pow fun x y => y + lab x) R) {x y q : O} (hy : y ∈ Label.Pow) (xy : x < y) (l0 : 0 < lab x)
    (k : R (y + lab x) q) : q = y + lab x := by
  have l : y < y + lab x := lt_add_of_pos_right y l0
  exact tied h (xy.trans l) l ⟨xy, hy, rfl⟩ (fun c' hc => hc.2.2) k

/-- No power lies strictly between `ω ^ a` and `ω ^ (a + 1)`. -/
theorem no_pow {a z : O} (h1 : ω ^ a < z) (h2 : z < ω ^ (a + 1)) : z ∉ Label.Pow := by
  rintro ⟨b, -, rfl⟩
  exact absurd ((opow_lt_opow_iff_right one_lt_omega0).1 h1) (Order.lt_add_one_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 h2)).not_gt

/-- **The free points: `≤₁` is the relation of the order alone.** -/
theorem free (h : ResP (Gr Label.Pow fun x y => y + lab x) R) {a S : O} (ha : 1 ≤ a) (hS : ω ^ a < S) (hv : ∀ x < ω ^ a, ω ^ a + lab x < S)
    (hl : ∀ x, lab x ≤ x) {α β : O} (α0 : 0 < α) (hα : S + α < ω ^ (a + 1)) (hβ : S + β < ω ^ (a + 1)) :
    All 0 α β ↔ R (S + α) (S + β) := by
  have S1 : S < ω ^ (a + 1) := le_self_add.trans_lt hα
  letI : OrderBot (Set.Iio ((ω : O) ^ (a + 1))) :=
    { bot := ⟨0, opow_pos _ omega0_pos⟩, bot_le := fun x => (zero_le : (0 : O) ≤ x.1) }
  have b0 : ((⊥ : Set.Iio ((ω : O) ^ (a + 1))) : O) = 0 := rfl
  have np : ∀ m : Set.Iio ((ω : O) ^ (a + 1)), S + m.1 ∉ Label.Pow := fun m =>
    no_pow (hS.trans_le le_self_add) (add_pow S1 m.2)
  -- no value lies behind `S`
  have nv : ∀ x y (m : Set.Iio ((ω : O) ^ (a + 1))), x < y → y ∈ Label.Pow → S + m.1 ≠ y + lab x := by
    intro x y m xy hy e
    obtain ⟨b, hb, rfl⟩ := hy
    have hm : S + m.1 < ω ^ (a + 1) := add_pow S1 m.2
    have ba : b ≤ a := by
      refine Order.lt_add_one_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 (lt_of_le_of_lt ?_ hm))
      rw [e]; exact le_self_add
    rcases ba.eq_or_lt with rfl | ba
    · exact absurd (hv x xy) (not_lt.2 (e ▸ le_self_add))
    · have : ω ^ b + lab x < ω ^ a := (add_pow (pow_lt (lt_add_one b)) (((hl x).trans_lt xy).trans (pow_lt (lt_add_one b)))).trans_le
        (pow_mono (Order.add_one_le_of_lt ba))
      rw [← e] at this
      exact absurd (hS.trans_le le_self_add) this.not_gt
  refine region h (res_Iio all_res (ω ^ (a + 1))) (fun x => S + x.1) (fun x y l => (add_lt_add_iff_left S).2 l) (fun x m h1 h2 => ?_)
    (fun x y z => ?_) (fun _ _ _ q => q.1) (fun x y z q k => ?_) (fun x _ y z => ?_) ⟨β, le_add_self.trans_lt hβ⟩ ⟨α, le_add_self.trans_lt hα⟩ α0
  · simp only [b0, add_zero] at h1
    refine ⟨⟨m - S, (Ordinal.sub_le_self _ _).trans_lt (h2.trans_lt (add_pow S1 x.2))⟩, Ordinal.add_sub_cancel_of_le h1⟩
  · exact iff_of_false id fun q => np y q.2.1
  · exfalso
    rcases k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact np m q.2.1
    · exact nv _ _ m q.1 q.2.1 q.2.2
  · exact iff_of_false (fun q => np y q.2.1) fun q => np y q.2.1

/-- **Who reaches the next power.** -/
theorem free_end (h : ResP (Gr Label.Pow fun x y => y + lab x) R) {a S : O} (ha : 1 ≤ a) (hS : ω ^ a < S) (hv : ∀ x < ω ^ a, ω ^ a + lab x < S)
    (hl : ∀ x, lab x ≤ x) {α : O} (α0 : 0 < α) (hα : S + α < ω ^ (a + 1)) : R (S + α) (ω ^ (a + 1)) ↔ α % ε₀ = 0 := by
  have S1 : S < ω ^ (a + 1) := le_self_add.trans_lt hα
  have a1 : (0 : O) < a + 1 := zero_lt_one.trans_le le_add_self
  constructor
  · intro k
    by_contra q
    obtain ⟨β, b1, b2, b3⟩ := all_stop (le_add_self.trans_lt hα) a1 q
    have b4 := add_pow S1 b1
    exact b3 ((free h ha hS hv hl α0 hα b4).2 (h.mid k ((add_le_add_iff_left S).2 b2) b4.le))
  · intro q
    refine limit h (fun s hs => ⟨s + 1, add_pow hs (by simpa using pow_lt a1), lt_add_one s⟩) hα fun γ hγ l => ?_
    obtain ⟨β, rfl⟩ := exists_add_of_le (le_self_add.trans l)
    exact (free h ha hS hv hl α0 hα hγ).1 (all_far α0.ne' q ((add_le_add_iff_left S).1 l))

/-- **No point inside a block reaches beyond the next power.** -/
theorem not_past (h : ResP (Gr Label.Pow fun x y => y + lab x) R) (hl : ∀ x, lab x ≤ x) {a z q : O} (h1 : ω ^ a < z) (h2 : z < ω ^ (a + 1))
    (h3 : ω ^ (a + 1) < q) : ¬ R z q := fun k => by
  have l0 : lab 0 = 0 := le_antisymm (hl 0) zero_le
  have p0 : ∀ b : O, (0 : O) < ω ^ b := fun b => opow_pos _ omega0_pos
  obtain ⟨f, f1, f2, f3⟩ := copy_on h k (G := {0, ω ^ a, ω ^ (a + 1)}) (by simp)
    (by rintro x (rfl | rfl | rfl); exacts [(p0 _).trans h3, (h1.trans h2).trans h3, h3])
  have g1 := (f1.2.1 0 (by simp) (ω ^ (a + 1)) (by simp) (ω ^ (a + 1)) (by simp)).1 ⟨p0 _, pow_mem le_add_self, by simp [l0]⟩
  have g2 := (f1.1 (ω ^ a) (by simp) (ω ^ (a + 1)) (by simp)).1 (h1.trans h2)
  rw [f3 (ω ^ a) (by simp) h1] at g2
  exact no_pow g2 ((f2 _ (by simp)).trans h2) g1.2.1

/-- **A power that reaches another point is a limit of powers.** -/
theorem power_lim (h : ResP (Gr Label.Pow fun x y => y + lab x) R) (hl : ∀ x, lab x ≤ x) {y q : O} (hy : y ∈ Label.Pow) (l : y < q) (k : R y q) : LimP y := by
  refine ⟨hy, fun u hu => ?_⟩
  have l0 : lab 0 = 0 := le_antisymm (hl 0) zero_le
  have y0 : 0 < y := zero_le.trans_lt hu
  obtain ⟨f, f1, f2, f3⟩ := copy_on h k (G := {0, u, y}) (by simp) (by rintro x (rfl | rfl | rfl); exacts [y0.trans l, hu.trans l, l])
  have g1 := (f1.2.1 0 (by simp) y (by simp) y (by simp)).1 ⟨y0, hy, by simp [l0]⟩
  have g2 := (f1.1 u (by simp) y (by simp)).1 hu
  rw [f3 u (by simp) hu] at g2
  exact ⟨f y, g1.2.1, g2, f2 y (by simp)⟩

/-! ### Behind `y * n`, for all labels -/

theorem two {a : O} {n : ℕ} (hn : 2 ≤ n) : ω ^ a + ω ^ a ≤ ω ^ a * n := by
  have : (2 : O) ≤ n := by exact_mod_cast hn
  calc ω ^ a + ω ^ a = ω ^ a * 2 := by rw [← one_add_one_eq_two, mul_add, mul_one]
    _ ≤ _ := mul_le_mul_right this _

theorem mul_lt {a r : O} (n : ℕ) (hr : r < ω ^ (a + 1)) : ω ^ a * n + r < ω ^ (a + 1) := by
  refine add_pow ?_ hr
  rw [opow_add, opow_one]
  exact mul_lt_mul_of_pos_left (natCast_lt_omega0 n) (opow_pos _ omega0_pos)

theorem start_ok (hl : ∀ x, lab x ≤ x) {a : O} {n : ℕ} (hn : 2 ≤ n) : ω ^ a < ω ^ a * n ∧ ∀ x < ω ^ a, ω ^ a + lab x < ω ^ a * n :=
  ⟨(lt_add_of_pos_right _ (opow_pos _ omega0_pos)).trans_le (two hn),
    fun x hx => ((add_lt_add_iff_left _).2 ((hl x).trans_lt hx)).trans_le (two hn)⟩

theorem free_two (h : ResP (Gr Label.Pow fun x y => y + lab x) R) (hl : ∀ x, lab x ≤ x) {a : O} (ha : 1 ≤ a) {n : ℕ} (hn : 2 ≤ n) {α β : O}
    (α0 : 0 < α) (hα : α < ω ^ (a + 1)) (hβ : β < ω ^ (a + 1)) : R (ω ^ a * n + α) (ω ^ a * n + β) ↔ All 0 α β :=
  (free h ha (start_ok hl hn).1 (start_ok hl hn).2 hl α0 (mul_lt n hα) (mul_lt n hβ)).symm

theorem end_two (h : ResP (Gr Label.Pow fun x y => y + lab x) R) (hl : ∀ x, lab x ≤ x) {a : O} (ha : 1 ≤ a) {n : ℕ} (hn : 2 ≤ n) {α : O}
    (α0 : 0 < α) (hα : α < ω ^ (a + 1)) : R (ω ^ a * n + α) (ω ^ (a + 1)) ↔ α % ε₀ = 0 :=
  free_end h ha (start_ok hl hn).1 (start_ok hl hn).2 hl α0 (mul_lt n hα)

/-- **A power that reaches position `ε₀` reaches the next power.** -/
theorem power_far (h : ResP (Gr Label.Pow fun x y => y + lab x) R) (hl : ∀ x, lab x ≤ x) {a : O} (ha : 1 ≤ a) {n : ℕ} (hn : 2 ≤ n) {z α : O}
    (hz : z ≤ ω ^ a * n + ε₀) (hε : ε₀ ≤ α) (hα : α < ω ^ (a + 1)) (k : R z (ω ^ a * n + α)) : R z (ω ^ (a + 1)) :=
  trans h (h.mid k hz ((add_le_add_iff_left _).2 hε)) ((end_two h hl ha hn (epsilon_pos 0) (hε.trans_lt hα)).2 (mod_self _))

/-! ### The power itself, and the first point behind the values -/

theorem lim_pow {a : O} (a0 : 0 < a) : ∀ s < (ω : O) ^ a, ∃ s' < ω ^ a, s < s' :=
  fun s hs => ⟨s + 1, add_pow hs (by simpa using pow_lt a0), lt_add_one s⟩

/-- One point `c` at the top of a finite set may be replaced by a lower point `d`. -/
theorem replace {P : O → O → O → Prop} (h : ResP P R) {c : O} (H : ∀ (A : Type) [Finite A] (z : A → O), ∃ d < c, (∀ a, z a < c → z a < d) ∧
    (∀ a, z a < c → (R (z a) c ↔ R (z a) d)) ∧ ∀ i j k : Option A, (∀ a, (i = some a ∨ j = some a ∨ k = some a) → z a < c) → (i = none ∨ j = none ∨ k = none) →
      (P (i.elim c z) (j.elim c z) (k.elim c z) ↔ P (i.elim d z) (j.elim d z) (k.elim d z))) : R c (c + 1) := by
  classical
  refine (h _ _).2 ⟨le_self_add, fun A _ z hz => ?_⟩
  have hz : ∀ a, z a ≤ c := fun a => Order.lt_add_one_iff.1 (hz a)
  obtain ⟨d, d1, d2, d3, d4⟩ := H A z
  let o : A → Option A := fun a => if z a < c then some a else none
  have oc : ∀ a, (o a).elim c z = z a := fun a => by
    by_cases q : z a < c
    · simp [o, q]
    · simp [o, le_antisymm (hz a) (not_lt.1 q)]
  have ol : ∀ a b, o a = some b → z b < c := fun a b e => by
    by_cases q : z a < c
    · simp only [o, if_pos q, Option.some.injEq] at e; exact e ▸ q
    · simp [o, q] at e
  have w1 : ∀ a, z a < c → (o a).elim d z = z a := fun a q => by simp [o, q]
  have w2 : ∀ a, ¬ z a < c → (o a).elim d z = d := fun a q => by simp [o, q]
  have e2 : ∀ a, ¬ z a < c → z a = c := fun a q => le_antisymm (hz a) (not_lt.1 q)
  refine ⟨fun a => (o a).elim d z, ⟨fun a b => ?_, fun i j k => ?_, fun a b => ?_⟩, fun a => ?_, fun a ha => w1 a ha⟩
  · beta_reduce
    by_cases ha : z a < c <;> by_cases hb : z b < c
    · rw [w1 a ha, w1 b hb]
    · rw [w1 a ha, w2 b hb, e2 b hb]; exact iff_of_true ha (d2 a ha)
    · rw [w2 a ha, w1 b hb, e2 a ha]; exact iff_of_false hb.not_gt (d2 b hb).not_gt
    · rw [w2 a ha, w2 b hb, e2 a ha, e2 b hb]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · beta_reduce
    by_cases q : o i = none ∨ o j = none ∨ o k = none
    · have := d4 (o i) (o j) (o k) (by rintro a (e | e | e); exacts [ol _ _ e, ol _ _ e, ol _ _ e]) q
      rwa [oc, oc, oc] at this
    · simp only [not_or] at q
      have f : ∀ a, o a ≠ none → z a < c := fun a e => by by_contra q; exact e (by simp [o, q])
      rw [w1 i (f i q.1), w1 j (f j q.2.1), w1 k (f k q.2.2)]
  · beta_reduce
    by_cases ha : z a < c <;> by_cases hb : z b < c
    · rw [w1 a ha, w1 b hb]
    · rw [w1 a ha, w2 b hb, e2 b hb]; exact d3 a ha
    · rw [w2 a ha, w1 b hb, e2 a ha]
      exact iff_of_false (fun q => (le h q).not_gt hb) fun q => (le h q).not_gt (d2 b hb)
    · rw [w2 a ha, w2 b hb, e2 a ha, e2 b hb]; exact iff_of_true (refl h _) (refl h _)
  · by_cases ha : z a < c
    · show (o a).elim d z < c; rw [w1 a ha]; exact ha
    · show (o a).elim d z < c; rw [w2 a ha]; exact d1

/-- Beyond some point below the limit `c`, the points `z a < c` reach either everything below `c` and `c`, or nothing. -/
theorem settle {P : O → O → O → Prop} (h : ResP P R) {c : O} (c0 : 0 < c) (lim : ∀ s < c, ∃ s' < c, s < s') {A : Type} [Finite A] (z f : A → O)
    (hf : ∀ a, f a < c) : ∃ t < c, 0 < t ∧ (∀ a, f a < t) ∧ (∀ a, z a < c → z a < t) ∧
      ∀ a, z a < c → ∀ d, t ≤ d → d < c → (R (z a) c ↔ R (z a) d) := by
  classical
  have ex : ∀ a, ∃ m < c, z a < c → ¬ R (z a) c → ∀ b, m < b → ¬ R (z a) b := fun a => by
    by_cases q : z a < c ∧ ¬ R (z a) c
    · obtain ⟨m, m1, m2⟩ := Region.lost h q.1 q.2
      exact ⟨m, m1, fun _ _ => m2⟩
    · exact ⟨0, c0, fun q1 q2 => absurd ⟨q1, q2⟩ q⟩
  choose m m1 m2 using ex
  obtain ⟨t, t1, t2, t3⟩ := bounded_below (α := c) lim c0 (A := A) (fun a => max (f a) (max (m a) (if z a < c then z a else 0))) (fun a => by
    refine max_lt (hf a) (max_lt (m1 a) ?_)
    split_ifs with q
    exacts [q, c0])
  have t4 : ∀ a, z a < c → z a < t := fun a q => by
    have := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (t3 a))
    rwa [if_pos q] at this
  refine ⟨t, t1, t2, fun a => (le_max_left _ _).trans_lt (t3 a), t4, fun a q d td dc => ⟨fun k => h.mid k ((t4 a q).le.trans td) dc.le, fun k => ?_⟩⟩
  by_contra k'
  exact m2 a q k' d (((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt (t3 a))).trans_le td) k

/-- **A limit of powers reaches the next point.** -/
theorem lim_reach (h : ResP (Gr Label.Pow fun x y => y + lab x) R) (hl : ∀ x, lab x ≤ x) {y : O} (hy : LimP y) : R y (y + 1) := by
  have y0 : 0 < y := by obtain ⟨a, -, rfl⟩ := hy.1; exact opow_pos _ omega0_pos
  refine replace h fun A _ z => ?_
  obtain ⟨t, t1, -, -, t3, t4⟩ := settle h y0 (fun s hs => by obtain ⟨g, -, g1, g2⟩ := hy.2 s hs; exact ⟨g, g2, g1⟩) z (fun _ => 0) (fun _ => y0)
  obtain ⟨g, g0, g1, g2⟩ := hy.2 t t1
  have zg : ∀ a, z a < y → z a < g := fun a q => (t3 a q).trans g1
  refine ⟨g, g2, zg, fun a q => t4 a q g g1.le g2, fun i j k H N => ?_⟩
  -- both points that may stand in the place of `none`
  have key : ∀ c ∈ Label.Pow, (∀ a, z a < y → z a < c) → (Gr Label.Pow (fun x y => y + lab x) (i.elim c z) (j.elim c z) (k.elim c z) ↔
      j = none ∧ k = none ∧ ∃ a, i = some a ∧ lab (z a) = 0) := by
    intro c hc zc
    have ev : ∀ o : Option A, (∀ a, o = some a → z a < y) → o ≠ none → o.elim c z < c := fun o ho hn => by
      cases o with
      | none => exact absurd rfl hn
      | some a => exact zc a (ho a rfl)
    have H1 := ev i fun a e => H a (.inl e)
    have H2 := ev j fun a e => H a (.inr (.inl e))
    have H3 := ev k fun a e => H a (.inr (.inr e))
    constructor
    · rintro ⟨q1, q2, q3⟩
      have hi : i ≠ none := by
        rintro rfl
        rcases eq_or_ne j none with rfl | hj
        · exact lt_irrefl _ q1
        · exact (H2 hj).not_gt q1
      have hj : j = none := by
        by_contra hj
        have hk : k = none := (N.resolve_left hi).resolve_left hj
        subst hk
        have := Label.pow_add hc (H2 hj) (((hl _).trans_lt q1).trans (H2 hj))
        have q3 : c = j.elim c z + lab (i.elim c z) := q3
        exact this.ne' q3
      subst hj
      have hk : k = none := by
        by_contra hk
        have := H3 hk
        have q3 : k.elim c z = c + lab (i.elim c z) := q3
        rw [q3] at this
        exact absurd this (not_lt.2 le_self_add)
      subst hk
      cases i with
      | none => exact absurd rfl hi
      | some a =>
        refine ⟨rfl, rfl, a, rfl, ?_⟩
        have : c + 0 = c + lab (z a) := by rw [add_zero]; exact q3
        exact (add_left_cancel this).symm
    · rintro ⟨rfl, rfl, a, rfl, e⟩
      exact ⟨zc a (H a (.inl rfl)), hc, by show c = c + lab (z a); rw [e, add_zero]⟩
  exact (key y hy.1 fun a q => q).trans (key g g0 zg).symm

/-- **A power reaches another point iff it is a limit of powers.** -/
theorem power_iff (h : ResP (Gr Label.Pow fun x y => y + lab x) R) (hl : ∀ x, lab x ≤ x) {y : O} (hy : y ∈ Label.Pow) :
    (∃ q, y < q ∧ R y q) ↔ LimP y :=
  ⟨fun ⟨_, l, k⟩ => power_lim h hl hy l k, fun k => ⟨_, lt_add_one y, lim_reach h hl k⟩⟩

/-- **The point `y * 2` reaches the next point**: over a finite set it may be replaced by a value with a new, large label. -/
theorem start_reach (h : ResP (Gr Label.Pow fun x y => y + lab x) R) (hl : ∀ x, lab x ≤ x) {a : O} (ha : 1 ≤ a) :
    R (ω ^ a * 2) (ω ^ a * 2 + 1) := by
  classical
  have a0 : 0 < a := zero_lt_one.trans_le ha
  have p0 : (0 : O) < ω ^ a := opow_pos _ omega0_pos
  have e2 : (ω : O) ^ a * 2 = ω ^ a + ω ^ a := by rw [← one_add_one_eq_two, mul_add, mul_one]
  have l2 : (ω : O) ^ a < ω ^ a * 2 := by rw [e2]; exact lt_add_of_pos_right _ p0
  have l3 : (ω : O) ^ a * 2 < ω ^ (a + 1) := by have := mul_lt (a := a) (r := 0) 2 (opow_pos _ omega0_pos); simpa using this
  have lim : ∀ s < (ω : O) ^ a * 2, ∃ s' < ω ^ a * 2, s < s' := fun s hs => by
    rcases lt_or_ge s (ω ^ a) with q | q
    · exact ⟨_, l2, q⟩
    · obtain ⟨r, rfl⟩ := exists_add_of_le q
      rw [e2] at hs ⊢
      obtain ⟨r', r1, r2⟩ := lim_pow a0 r ((add_lt_add_iff_left _).1 hs)
      exact ⟨ω ^ a + r', (add_lt_add_iff_left _).2 r1, (add_lt_add_iff_left _).2 r2⟩
  refine replace h fun A _ z => ?_
  obtain ⟨t, t1, -, t2, t3, t4⟩ := settle h (p0.trans l2) lim z (fun a' => ω ^ a + if lab (z a') < ω ^ a then lab (z a') else 0) (fun a' => by
    rw [e2]
    refine (add_lt_add_iff_left _).2 ?_
    split_ifs with q
    exacts [q, p0])
  obtain ⟨d, d1, d2⟩ : ∃ d < (ω : O) ^ a * 2, t < d ∧ ω ^ a < d := by
    obtain ⟨d, d1, d2⟩ := lim _ (max_lt t1 l2)
    exact ⟨d, d1, (le_max_left _ _).trans_lt d2, (le_max_right _ _).trans_lt d2⟩
  have zd : ∀ a', z a' < ω ^ a * 2 → z a' < d := fun a' q => (t3 a' q).trans d2.1
  refine ⟨d, d1, zd, fun a' q => t4 a' q d d2.1.le d1, fun i j k H N => ?_⟩
  -- neither `y * 2` nor `d` takes part in the relation
  have key : ∀ c, ω ^ a < c → c ≤ ω ^ a * 2 → (∀ a', z a' < ω ^ a * 2 → z a' < c) → (∀ a', lab (z a') < ω ^ a → ω ^ a + lab (z a') < c) →
      ¬ Gr Label.Pow (fun x y => y + lab x) (i.elim c z) (j.elim c z) (k.elim c z) := by
    rintro c c1 c2 zc lc ⟨q1, q2, q3⟩
    have np : ∀ v, v ∈ Label.Pow → v < ω ^ (a + 1) → v ≤ ω ^ a := fun v hv l => not_lt.1 fun q => no_pow q l hv
    cases j with
    | none => exact absurd (np _ q2 (c2.trans_lt l3)) (not_le.2 c1)
    | some b =>
      have hb := H b (.inr (.inl rfl))
      have vb : z b ≤ ω ^ a := np _ q2 (hb.trans l3)
      cases i with
      | none => exact absurd (q1.trans_le vb) c1.not_gt
      | some u =>
        cases k with
        | some k => simp at N
        | none =>
          have q3 : c = z b + lab (z u) := q3
          have q1 : z u < z b := q1
          rcases vb.eq_or_lt with e | l
          · have lu : lab (z u) < ω ^ a := (hl _).trans_lt (e ▸ q1)
            have := lc u lu
            rw [q3, e] at this
            exact lt_irrefl _ this
          · have := Label.pow_add (pow_mem ha) l (((hl _).trans_lt q1).trans l)
            rw [← q3] at this
            exact this.not_gt c1
  exact iff_of_false (key _ l2 le_rfl (fun _ q => q) fun a' q => by rw [e2]; exact (add_lt_add_iff_left _).2 q)
    (key d d2.2 d1.le zd fun a' q => by have := (t2 a').trans d2.1; rwa [if_pos q] at this)

/-- Over the order alone a limit reaches the next point. -/
theorem all_next {α : O} (hα : α < ε₀) (α0 : α ≠ 0) (hs : ∀ β, α ≠ β + 1) : All 0 α (α + 1) := by
  obtain ⟨θ, e, he⟩ := last_exists α α0
  have e0 : e ≠ 0 := by rintro rfl; exact hs θ (by simpa using he)
  have e1 : e < ε₀ := RoadFoothillsRule.last_lt he hα
  have h1 : α + 1 < ε₀ := RoadFoothillsPlaceMod.add_eps hα (by simpa using (natCast_lt_epsilon 1 0))
  have := (all_in (s := 0) (ν := 0) hα h1 α0).2 ((RoadFoothillsRuleMod.rel_iff he).2 ⟨le_self_add, (add_le_add_iff_left α).2 ?_⟩)
  · simpa using this
  · have r1 : RoadFoothillsRuleMod.r 0 e = RoadFoothillsRuleMod.ρ 0 e := by simp [RoadFoothillsRuleMod.r]
    rw [r1]
    exact (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 e0)).trans (RoadFoothillsRuleMod.le_ρ e1)

/-- **Where a point can lose.** Let `z ≤ y = ω ^ a`, and let `q`, from `y` up to the next power, be the first point that `z` does not
reach. Then `q` is `y + (s + 1)` with `s + 1 < y`, or `y * 2 + (α + 2)` with `α + 2 < ε₀`. So nothing is lost at a power, at the point
`y * 2` or `y * 2 + 1`, or from position `ε₀` on. -/
theorem loss (h : ResP (Gr Label.Pow fun x y => y + lab x) R) (hl : ∀ x, lab x ≤ x) {a z q : O} (ha : 1 ≤ a) (hz : z ≤ ω ^ a)
    (h1 : ω ^ a ≤ q) (h2 : q < ω ^ (a + 1)) (H : ∀ p, z ≤ p → p < q → R z p) (n : ¬ R z q) :
    (∃ s, s + 1 < ω ^ a ∧ q = ω ^ a + (s + 1)) ∨ ∃ α, α + 2 < ε₀ ∧ q = ω ^ a * 2 + (α + 2) := by
  have a0 : 0 < a := zero_lt_one.trans_le ha
  have e2 : (ω : O) ^ a * 2 = ω ^ a + ω ^ a := by rw [← one_add_one_eq_two, mul_add, mul_one]
  have l2 : (ω : O) ^ a ≤ ω ^ a * 2 := by rw [e2]; exact le_self_add
  have zq : z < q := lt_of_le_of_ne (hz.trans h1) fun e => n (e ▸ refl h z)
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := by
    by_contra c
    push Not at c
    exact n (limit h (fun s hs => ⟨s + 1, lt_of_le_of_ne (Order.add_one_le_of_lt hs) (c s).symm, lt_add_one s⟩) zq fun p pq zp => H p zp pq)
  have o1 : (1 : O) < ω ^ a := by simpa using pow_lt a0
  have hp : ω ^ a ≤ p := not_lt.1 fun l => (add_pow l o1).not_ge h1
  have rp : R z p := H p (hz.trans hp) (lt_add_one p)
  have np : ¬ R p (p + 1) := fun k => n (trans h rp k)
  obtain ⟨r, rfl⟩ := exists_add_of_le hp
  rcases lt_or_ge r (ω ^ a) with l | l
  · exact .inl ⟨r, add_pow l o1, add_assoc _ _ _⟩
  · right
    obtain ⟨α, rfl⟩ := exists_add_of_le l
    rw [← add_assoc, ← e2] at rp np n h2
    have αb : α < ω ^ (a + 1) := le_add_self.trans_lt ((lt_add_one _).trans h2)
    have α1 : α + 1 < ω ^ (a + 1) := by rw [add_assoc] at h2; exact le_add_self.trans_lt h2
    have αε : α < ε₀ := by
      by_contra c
      have := power_far h hl ha (n := 2) le_rfl (z := z) ((hz.trans l2).trans (by simp)) (not_lt.1 c) αb (by simpa using rp)
      refine n (h.mid this ?_ h2.le)
      exact ((hz.trans l2).trans le_self_add).trans le_self_add
    have α0 : α ≠ 0 := by
      rintro rfl
      rw [add_zero] at np
      exact np (start_reach h hl ha)
    obtain ⟨β, rfl⟩ : ∃ β, α = β + 1 := by
      by_contra c
      push Not at c
      refine np ?_
      have := (free_two h hl ha (n := 2) le_rfl (pos_iff_ne_zero.2 α0) αb α1).2 (all_next αε α0 c)
      simpa [add_assoc] using this
    have e3 : β + 1 + 1 = β + 2 := by rw [add_assoc, one_add_one_eq_two]
    refine ⟨β, ?_, ?_⟩
    · rw [← e3]; exact RoadFoothillsPlaceMod.add_eps αε (by simpa using (natCast_lt_epsilon 1 0))
    · rw [← add_assoc (ω ^ a), ← e2, add_assoc, e3]

/-! ### Rule M -/

/-- **Codes reach one another as their labels do over the order alone.** -/
theorem code_rule (h : ResP (Gr Label.Pow fun x y => y + labM x) R) {a r r' : O} (ha : 1 ≤ a) (r0 : 0 < r) (hr : r < ω ^ a) (hr' : r' < ω ^ a) :
    R (ω ^ a * 2 + r) (ω ^ a * 2 + r') ↔ All 0 r r' := by
  have := free_two h labM_le ha (n := 2) le_rfl r0 (hr.trans (pow_lt (lt_add_one a))) (hr'.trans (pow_lt (lt_add_one a)))
  simpa using this

/-- **The code of `r` reaches the next power iff `r` is a multiple of `ε₀`.** -/
theorem code_end (h : ResP (Gr Label.Pow fun x y => y + labM x) R) {a r : O} (ha : 1 ≤ a) (r0 : 0 < r) (hr : r < ω ^ a) :
    R (ω ^ a * 2 + r) (ω ^ (a + 1)) ↔ r % ε₀ = 0 := by
  simpa using end_two h labM_le ha (n := 2) le_rfl r0 (hr.trans (pow_lt (lt_add_one a)))

/-- **Labels cannot be lowered freely in M:** if the codes of `s` in the block of `b` stand for the codes of `r` in the block of `a`, with the
next powers for the next powers, then `s` is a multiple of `ε₀` iff `r` is. -/
theorem no_exact_lowering (h : ResP (Gr Label.Pow fun x y => y + labM x) R) {a b r s : O} (ha : 1 ≤ a) (hb : 1 ≤ b) (r0 : 0 < r) (hr : r < ω ^ a)
    (s0 : 0 < s) (hs : s < ω ^ b) (k : R (ω ^ a * 2 + r) (ω ^ (a + 1)) ↔ R (ω ^ b * 2 + s) (ω ^ (b + 1))) : r % ε₀ = 0 ↔ s % ε₀ = 0 := by
  rwa [code_end h ha r0 hr, code_end h hb s0 hs] at k

/-- **Rule M, a limit block: `y * 2` reaches `y * 2 + 1` and no more.** The points `y + s`, `0 < s < y`, are values. -/
theorem start_rule (h : ResP (Gr Label.Pow fun x y => y + labM x) R) {a q : O} (hy : LimP (ω ^ a)) :
    R (ω ^ a * 2) q ↔ ω ^ a * 2 ≤ q ∧ q ≤ ω ^ a * 2 + 1 := by
  have a1 : 1 ≤ a := by
    obtain ⟨b, hb, e⟩ := hy.1
    rwa [(opow_right_inj one_lt_omega0).1 e]
  have e2 : (ω : O) ^ a * 2 = ω ^ a + ω ^ a := by rw [← one_add_one_eq_two, mul_add, mul_one]
  have l2 : (ω : O) ^ a < ω ^ a * 2 := by rw [e2]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  refine ⟨fun k => ⟨le h k, ?_⟩, fun k => h.mid (start_reach h labM_le a1) k.1 k.2⟩
  by_contra hq
  have hq := not_le.1 hq
  have l1 : ω ^ a * 2 < ω ^ a * 2 + 1 := lt_add_one _
  obtain ⟨f, f1, f2, f3⟩ := copy_on h k (G := {ω ^ a, ω ^ a * 2, ω ^ a * 2 + 1}) (by simp)
    (by rintro x (rfl | rfl | rfl); exacts [(l2.trans l1).trans hq, l1.trans hq, hq])
  have g1 := (f1.1 (ω ^ a) (by simp) (ω ^ a * 2) (by simp)).1 l2
  rw [f3 (ω ^ a) (by simp) l2] at g1
  have g2 := (f1.1 (ω ^ a * 2) (by simp) (ω ^ a * 2 + 1) (by simp)).1 l1
  have g3 := (f1.2.2 (ω ^ a * 2) (by simp) (ω ^ a * 2 + 1) (by simp)).1 (start_reach h labM_le a1)
  obtain ⟨r, hr⟩ := exists_add_of_le g1.le
  have r1 : r < ω ^ a := by
    have := f2 (ω ^ a * 2) (by simp)
    rw [hr, e2] at this
    exact (add_lt_add_iff_left _).1 this
  have r0 : 0 < r := by rw [hr] at g1; exact (lt_add_iff_pos_right _).1 g1
  -- the label `r` has a code below `ω ^ a`
  obtain ⟨g, ⟨c, hc, rfl⟩, g4, g5⟩ := hy.2 r r1
  have x1 : ω ^ c * 2 + r < ω ^ a := by
    have : (ω : O) ^ c * 2 = ω ^ c + ω ^ c := by rw [← one_add_one_eq_two, mul_add, mul_one]
    rw [this]
    exact add_pow (add_pow g5 g5) r1
  rw [hr] at g2 g3
  have := value_tied h (x := ω ^ c * 2 + r) hy.1 x1 (by rw [labM_code g4]; exact r0) (by rw [labM_code g4]; exact g3)
  rw [labM_code g4] at this
  exact g2.ne' this

end LogicUnity.CrossRepo.RoadFoothillBase.Free
