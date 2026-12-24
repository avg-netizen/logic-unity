import LogicUnity.CrossRepo.RoadCrossRootMainBenchCfxCeil

/-!
# A closure from moving maps that sees the next exponent

`Fst x y z` (module `CfxCeil`): z is the first point above x that can stay when x goes to y. `fst_iff`: for x < y it is x + ω^(ε+1), ω^ε the leading term of y − x; `fst_self`: for y = x it is x + 1.

`ClN S`, **the closure**: (1) the first point o is in S; (2) `Cl`; (3) if z is `Tight` over x, both in S, then the point that is as far from o is in S; (4) if p in S is the first point that can stay when
o goes to some y, then the least such y is in S. All of it is defined from movers and order.

* `clN_iff`: the closure in terms of powers of ω. `clN_tuple`: for increasing tuples: the exponents of the steps are first seen in increasing order, and go down to 0 or a limit.
* `clN_hull`: **finite sets have finite hulls.**
* `down_infinite`: with rule (4) from every point in place of o, no finite set that contains 0 and ω is closed.
-/

namespace LogicUnity.CrossRepo.MainBenchEnx
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp
open LogicUnity.CrossRepo.MainBenchCfx (Fst)
open LogicUnity.CrossRepo.MainMeasSum (pw_pos)

set_option autoImplicit false

universe u v

variable {α β : Ordinal.{u}}

/-! ### The relation -/

/-- d is absorbed by e iff e is at least the next power. -/
theorem absorb_iff {d e : Ordinal.{u}} (hd : d ≠ 0) : d + e ≤ e ↔ ω ^ (log ω d + 1) ≤ e := by
  constructor
  · intro h
    have n (n : ℕ) : ω ^ log ω d * n ≤ e := by
      induction n with
      | zero => simp
      | succ n ih =>
        have : ω ^ log ω d * ((n + 1 : ℕ) : Ordinal.{u}) = ω ^ log ω d + ω ^ log ω d * n := by rw [add_comm n 1, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        rw [this]; exact (add_le_add (opow_log_le_self ω hd) ih).trans h
    rw [opow_add, opow_one]
    exact (mul_le_iff_of_isSuccLimit isSuccLimit_omega0).mpr fun b hb => by obtain ⟨m, rfl⟩ := lt_omega0.mp hb; exact n m
  · intro h
    exact (add_of_omega0_opow_le (by rw [← Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 d) h).le

/-- **The first point that can stay when x goes to y > x.** -/
theorem fst_iff {x y z : Iio α} (h : x < y) : Fst x y z ↔ (z : Ordinal.{u}) = x + ω ^ (log ω (y - x) + 1) := by
  have ey : (x : Ordinal.{u}) + (y - x) = y := Ordinal.add_sub_cancel_of_le h.le
  have t (z : Iio α) : (x < z ∧ ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = y ∧ σ z = z) ↔ (x : Ordinal.{u}) + ω ^ (log ω (y - x) + 1) ≤ z := by
    constructor
    · rintro ⟨l, k⟩
      have k := ((move_two l).mp k).2
      have ez : (x : Ordinal.{u}) + (z - x) = z := Ordinal.add_sub_cancel_of_le l.le
      rw [← ez]
      refine (add_le_add_iff_left _).mpr ((absorb_iff (sub_pos' h)).mp ((add_le_add_iff_left (x : Ordinal.{u})).mp ?_))
      rw [← add_assoc, ey, ez]; exact k
    · intro k
      have l : x < z := Subtype.coe_lt_coe.mp ((lt_add_pw _ _).trans_le k)
      have ez : (x : Ordinal.{u}) + (z - x) = z := Ordinal.add_sub_cancel_of_le l.le
      refine ⟨l, (move_two l).mpr ⟨h.le, ?_⟩⟩
      have := (absorb_iff (e := (z : Ordinal.{u}) - x) (sub_pos' h)).mpr ((add_le_add_iff_left (x : Ordinal.{u})).mp (by rw [ez]; exact k))
      have := add_le_add_right this (x : Ordinal.{u})
      rwa [← add_assoc, ey, ez] at this
  constructor
  · rintro ⟨h1, h2⟩
    have k := (t z).mp h1
    exact le_antisymm (h2 (show (⟨x + ω ^ (log ω (y - x) + 1), k.trans_lt z.2⟩ : Iio α) ∈ _ from (t _).mpr le_rfl)) k
  · intro e
    exact ⟨(t z).mpr e.ge, fun w hw => Subtype.coe_le_coe.mp (e.trans_le ((t w).mp hw))⟩

/-- For y = x it is the next point. -/
theorem fst_self {x z : Iio α} : Fst x x z ↔ (z : Ordinal.{u}) = x + 1 := by
  have t (z : Iio α) : (x < z ∧ ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = x ∧ σ z = z) ↔ (x : Ordinal.{u}) + 1 ≤ z := by
    constructor
    · rintro ⟨l, -⟩; rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt l
    · intro k; exact ⟨Subtype.coe_lt_coe.mp ((lt_add_of_pos_right _ one_pos).trans_le k), fun w => w, fun _ _ l => l, rfl, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    have k := (t z).mp h1
    exact le_antisymm (h2 (show (⟨x + 1, k.trans_lt z.2⟩ : Iio α) ∈ _ from (t _).mpr le_rfl)) k
  · intro e
    exact ⟨(t z).mpr e.ge, fun w hw => Subtype.coe_le_coe.mp (e.trans_le ((t w).mp hw))⟩

theorem fst_le {x y z : Iio α} (h : Fst x y z) : x ≤ y := by
  obtain ⟨σ, hσ, e, -⟩ := h.1.2
  exact Subtype.coe_le_coe.mp (e ▸ mover_ge hσ x)

theorem sinj {a b : Ordinal.{u}} (h : a + 1 = b + 1) : a = b := Order.succ_injective (by rwa [Order.succ_eq_add_one, Order.succ_eq_add_one])

/-- Exponent 0 or a successor. -/
def Mk (ε : Ordinal.{u}) : Prop := ε = 0 ∨ ∃ δ, ε = δ + 1

/-- z = x + ω^ε is the first point that can stay when x goes to some y iff ε is 0 or a successor. -/
theorem mark_iff {x z : Iio α} {ε : Ordinal.{u}} (e : (z : Ordinal.{u}) = x + ω ^ ε) : (∃ y, Fst x y z) ↔ Mk ε := by
  constructor
  · rintro ⟨y, h⟩
    rcases (fst_le h).eq_or_lt with rfl | l
    · have := fst_self.mp h
      rw [e, add_right_inj, ← opow_zero ω] at this
      exact .inl ((opow_right_inj one_lt_omega0).mp this)
    · have := (fst_iff l).mp h
      rw [e, add_right_inj] at this
      exact .inr ⟨_, (opow_right_inj one_lt_omega0).mp this⟩
  · rintro (rfl | ⟨δ, rfl⟩)
    · exact ⟨x, fst_self.mpr (by rw [e, opow_zero])⟩
    · have l : (x : Ordinal.{u}) + ω ^ δ < z := by rw [e]; exact (add_lt_add_iff_left _).mpr ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_of_pos_right _ one_pos))
      refine ⟨⟨x + ω ^ δ, l.trans z.2⟩, (fst_iff (Subtype.mk_lt_mk.mpr (lt_add_pw _ _))).mpr ?_⟩
      change (z : Ordinal.{u}) = x + ω ^ (log ω ((x : Ordinal.{u}) + ω ^ δ - x) + 1)
      rw [Ordinal.add_sub_cancel, log_opow one_lt_omega0, e]

/-! ### The closure -/

/-- The first point. -/
def Low (o : Iio α) : Prop := ∀ w, o ≤ w

theorem low_iff {o : Iio α} : Low o ↔ (o : Ordinal.{u}) = 0 :=
  ⟨fun h => nonpos_iff_eq_zero.mp (h ⟨0, show (0 : Ordinal.{u}) < α from lt_of_le_of_lt zero_le o.2⟩), fun h w => Subtype.coe_le_coe.mp (by rw [h]; exact zero_le)⟩

/-- **The closure.** -/
def ClN (S : Set (Iio α)) : Prop := (∀ o, Low o → o ∈ S) ∧ Cl S ∧
  (∀ o, Low o → ∀ x ∈ S, ∀ z ∈ S, Tight x z → ∀ p, Tight o p → Easier o p x z → Easier x z o p → p ∈ S) ∧
  ∀ o, Low o → ∀ p ∈ S, ∀ y, IsLeast {y | Fst o y p} y → y ∈ S

/-- The least y for which p is the first point that can stay when o goes to y. -/
theorem down_iff {o p y : Iio α} (ho : (o : Ordinal.{u}) = 0) :
    IsLeast {y | Fst o y p} y ↔ ((p : Ordinal.{u}) = 1 ∧ y = o) ∨ ∃ δ : Ordinal.{u}, (p : Ordinal.{u}) = ω ^ (δ + 1) ∧ (y : Ordinal.{u}) = ω ^ δ := by
  have low (w : Iio α) : o ≤ w := low_iff.mpr ho w
  have get {y : Iio α} (l : o < y) (f : Fst o y p) : (p : Ordinal.{u}) = ω ^ (log ω y + 1) := by
    have := (fst_iff l).mp f; rwa [ho, zero_add, Ordinal.sub_zero] at this
  have ne {y : Iio α} (l : o < y) : (y : Ordinal.{u}) ≠ 0 := fun e => l.ne (Subtype.ext (ho.trans e.symm))
  have put {δ : Ordinal.{u}} (h : (p : Ordinal.{u}) = ω ^ (δ + 1)) {y : Iio α} (e : (y : Ordinal.{u}) = ω ^ δ) : Fst o y p := by
    have l : o < y := Subtype.coe_lt_coe.mp (by rw [ho, e]; exact pw_pos _)
    rw [fst_iff l, ho, zero_add, Ordinal.sub_zero, e, log_opow one_lt_omega0, h]
  constructor
  · rintro ⟨f, m⟩
    rcases (fst_le f).eq_or_lt with rfl | l
    · exact .inl ⟨by rw [fst_self.mp f, ho, zero_add], rfl⟩
    · have q := opow_log_le_self ω (ne l)
      have e := get l f
      exact .inr ⟨log ω y, e, le_antisymm (m (show (⟨ω ^ log ω y, q.trans_lt y.2⟩ : Iio α) ∈ _ from put e rfl)) q⟩
  · rintro (⟨h, rfl⟩ | ⟨δ, h, e⟩)
    · exact ⟨fst_self.mpr (by rw [h, ho, zero_add]), fun w _ => low w⟩
    · refine ⟨put h e, fun w f => ?_⟩
      rcases (fst_le f).eq_or_lt with rfl | l
      · have := fst_self.mp f
        rw [ho, zero_add, h] at this
        have : δ + 1 = 0 := (opow_right_inj one_lt_omega0).mp (this.trans (opow_zero ω).symm)
        exact absurd this (lt_of_lt_of_le one_pos le_add_self).ne'
      · have := get l f
        rw [h, opow_right_inj one_lt_omega0] at this
        exact Subtype.coe_le_coe.mp (by rw [e, sinj this]; exact opow_log_le_self ω (ne l))

/-- **The closure in terms of powers of ω.** -/
theorem clN_iff {S : Set (Iio α)} : ClN S ↔ (∀ o : Iio α, (o : Ordinal.{u}) = 0 → o ∈ S) ∧ Cl S ∧
    (∀ x ∈ S, ∀ z ∈ S, ∀ c : Ordinal.{u}, (z : Ordinal.{u}) = x + ω ^ c → ∀ p : Iio α, (p : Ordinal.{u}) = ω ^ c → p ∈ S) ∧
    ∀ δ : Ordinal.{u}, ∀ p ∈ S, (p : Ordinal.{u}) = ω ^ (δ + 1) → ∀ y : Iio α, (y : Ordinal.{u}) = ω ^ δ → y ∈ S := by
  have oo (z : Iio α) : ∃ o : Iio α, (o : Ordinal.{u}) = 0 := ⟨⟨0, show (0 : Ordinal.{u}) < α from lt_of_le_of_lt zero_le z.2⟩, rfl⟩
  refine (and_congr_right fun h0 => and_congr_right fun _ => and_congr ⟨fun H x hx z hz c e p ep => ?_, fun H o ho x hx z hz t p tp e1 e2 => ?_⟩
    ⟨fun H δ p hp ep y ey => ?_, fun H o ho p hp y hy => ?_⟩).trans (and_congr_left fun _ => forall_congr' fun o => by rw [low_iff])
  · have t : Tight x z := tight_iff.mpr ⟨c, e⟩
    obtain ⟨o, ho⟩ := oo p
    have tp : Tight o p := tight_iff.mpr ⟨c, by rw [ep, ho, zero_add]⟩
    refine H o (low_iff.mpr ho) x hx z hz t p tp ?_ ?_
    · rw [easier_iff tp.1.le t.1.le, e, ep, ho, Ordinal.sub_zero, Ordinal.add_sub_cancel]
    · rw [easier_iff t.1.le tp.1.le, e, ep, ho, Ordinal.sub_zero, Ordinal.add_sub_cancel]
  · obtain ⟨c, e⟩ := tight_iff.mp t
    obtain ⟨c', e'⟩ := tight_iff.mp tp
    rw [low_iff.mp ho, zero_add] at e'
    rw [easier_iff tp.1.le t.1.le, low_iff.mp ho, e, e', Ordinal.sub_zero, Ordinal.add_sub_cancel] at e1
    rw [easier_iff t.1.le tp.1.le, low_iff.mp ho, e, e', Ordinal.sub_zero, Ordinal.add_sub_cancel] at e2
    exact H x hx z hz c e p (by rw [e']; exact le_antisymm e1 e2)
  · obtain ⟨o, ho⟩ := oo p
    exact H o (low_iff.mpr ho) p hp y ((down_iff ho).mpr (.inr ⟨δ, ep, ey⟩))
  · rcases (down_iff (low_iff.mp ho)).mp hy with ⟨-, rfl⟩ | ⟨δ, h1, h2⟩
    · exact h0 _ ho
    · exact H δ p hp h1 y h2

/-- **Rule (4) from every point in place of o gives infinite sets.** -/
theorem down_infinite {S : Set (Iio α)} (H : ∀ x ∈ S, ∀ z ∈ S, ∀ y, IsLeast {y | Fst x y z} y → y ∈ S) {o w : Iio α} (ho : (o : Ordinal.{u}) = 0) (hw : (w : Ordinal.{u}) = ω)
    (h1 : o ∈ S) (h2 : w ∈ S) : S.Infinite := by
  have l (n : ℕ) : (n : Ordinal.{u}) < α := (natCast_lt_omega0 n).trans (hw ▸ w.2)
  have key (n : ℕ) : (⟨n, l n⟩ : Iio α) ∈ S := by
    induction n with
    | zero => have : (⟨((0 : ℕ) : Ordinal.{u}), l 0⟩ : Iio α) = o := Subtype.ext (by simp [ho]); rw [this]; exact h1
    | succ n ih =>
      have lt (m : ℕ) : (⟨n, l n⟩ : Iio α) < ⟨(n + 1 + m : ℕ), l _⟩ := Subtype.mk_lt_mk.mpr (by exact_mod_cast (by omega : n < n + 1 + m))
      have f : Fst (⟨n, l n⟩ : Iio α) ⟨(n + 1 : ℕ), l _⟩ w := by
        refine (fst_iff (lt 0)).mpr ?_
        change (w : Ordinal.{u}) = n + ω ^ (log ω (((n + 1 : ℕ) : Ordinal.{u}) - n) + 1)
        rw [Nat.cast_add, Ordinal.add_sub_cancel, Nat.cast_one, log_one_right, zero_add, opow_one, natCast_add_omega0, hw]
      refine H _ ih _ h2 _ ⟨f, fun y hy => ?_⟩
      rcases (fst_le hy).eq_or_lt with rfl | k
      · have := fst_self.mp hy
        rw [hw] at this
        exact absurd this (by have := natCast_lt_omega0 (n+1); rw [Nat.cast_add, Nat.cast_one] at this; exact this.ne')
      · refine Subtype.coe_le_coe.mp ?_
        have := Order.succ_le_of_lt (Subtype.coe_lt_coe.mpr k)
        rw [Order.succ_eq_add_one] at this
        change ((n + 1 : ℕ) : Ordinal.{u}) ≤ y
        rw [Nat.cast_add, Nat.cast_one]; exact this
  exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (⟨n, l n⟩ : Iio α)) (fun a b e => Nat.cast_injective (congrArg Subtype.val e)) key

/-! ### Tuples -/

theorem absorb_lt {a c : Ordinal.{u}} (h : a < ω ^ c) : a + ω ^ c = ω ^ c := add_of_omega0_opow_le h le_rfl

/-- The last summand of a power is the power. -/
theorem last_exp {d e c : Ordinal.{u}} (h : d + ω ^ e = ω ^ c) : e = c ∧ d < ω ^ c := by
  have k : d < ω ^ c := by rw [← h]; exact lt_add_pw _ _
  refine ⟨le_antisymm ((opow_le_opow_iff_right one_lt_omega0).mp (h ▸ le_add_self)) (not_lt.mp fun q => ?_), k⟩
  exact (isPrincipal_add_omega0_opow c k ((opow_lt_opow_iff_right one_lt_omega0).mpr q)).ne h

section
variable {n : ℕ} {x : Fin n → Iio α} {ε : ℕ → Ordinal.{u}}

theorem st_below (H : Steps x ε) (h0 : ∀ h : 0 < n, (x ⟨0, h⟩ : Ordinal.{u}) = 0) (c : Ordinal.{u}) : ∀ t (ht : t < n), (∀ r < t, ε r < c) → (x ⟨t, ht⟩ : Ordinal.{u}) < ω ^ c := by
  intro t
  induction t with
  | zero => intro ht _; rw [h0 ht]; exact pw_pos _
  | succ t ih =>
    intro ht k
    rw [H t ht]
    exact isPrincipal_add_omega0_opow c (ih (by omega) fun r hr => k r (by omega)) ((opow_lt_opow_iff_right one_lt_omega0).mpr (k t (by omega)))

/-- An exponent seen for the first time, above all before, is seen from 0. -/
theorem st_anchor (H : Steps x ε) (h0 : ∀ h : 0 < n, (x ⟨0, h⟩ : Ordinal.{u}) = 0) {t : ℕ} (ht : t + 1 < n) (k : ∀ r < t, ε r < ε t) : (x ⟨t+1, ht⟩ : Ordinal.{u}) = ω ^ ε t := by
  rw [H t ht]; exact absorb_lt (st_below H h0 _ t _ k)

theorem st_find (H : Steps x ε) (h0 : ∀ h : 0 < n, (x ⟨0, h⟩ : Ordinal.{u}) = 0) {c : Ordinal.{u}} : ∀ {i : ℕ} (hi : i < n), (x ⟨i, hi⟩ : Ordinal.{u}) = ω ^ c →
    ∃ r, r + 1 = i ∧ ε r = c ∧ ∀ q < r, ε q < c := by
  intro i hi e
  rcases i with _ | r
  · rw [h0 hi] at e; exact absurd e (pw_pos c).ne
  · rw [H r hi] at e
    obtain ⟨e1, e2⟩ := last_exp e
    refine ⟨r, rfl, e1, fun q hq => (opow_lt_opow_iff_right one_lt_omega0).mp (lt_of_le_of_lt ?_ e2)⟩
    refine le_trans ?_ (Subtype.coe_le_coe.mpr (H.mono.monotone (Fin.mk_le_mk.mpr hq : (⟨q+1, by omega⟩ : Fin n) ≤ ⟨r, by omega⟩)))
    rw [H q (by omega)]; exact le_add_self

theorem st_last (H : Steps x ε) {i j : ℕ} (hj : j + 1 < n) (ij : i ≤ j) {c : Ordinal.{u}} (e : (x ⟨j+1, hj⟩ : Ordinal.{u}) = x ⟨i, by omega⟩ + ω ^ c) : ε j = c := by
  have l : (x ⟨i, by omega⟩ : Ordinal.{u}) ≤ x ⟨j, by omega⟩ := H.mono.monotone (Fin.mk_le_mk.mpr ij)
  rw [H j hj, ← Ordinal.add_sub_cancel_of_le l, add_assoc, add_right_inj] at e
  exact (last_exp e).1

/-- **The closed tuples**: tight steps from 0; each exponent is first seen above all before; with δ + 1 also δ is an exponent. -/
theorem clN_tuple (hx : StrictMono x) (n0 : 0 < n) : ClN (Set.range x) ↔ (x ⟨0, n0⟩ : Ordinal.{u}) = 0 ∧ ∃ ε : ℕ → Ordinal.{u}, Steps x ε ∧
    (∀ s < n - 1, ∃ r ≤ s, ε r = ε s ∧ ∀ q < r, ε q < ε r) ∧ ∀ s < n - 1, ∀ δ, ε s = δ + 1 → ∃ t < n - 1, ε t = δ := by
  rw [clN_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have z : (x ⟨0, n0⟩ : Ordinal.{u}) = 0 := by
      obtain ⟨⟨i, hi⟩, e⟩ := h1 ⟨0, show (0 : Ordinal.{u}) < α from lt_of_le_of_lt zero_le (x ⟨0, n0⟩).2⟩ rfl
      have := hx.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i) : (⟨0, n0⟩ : Fin n) ≤ ⟨i, hi⟩)
      rw [e] at this; exact nonpos_iff_eq_zero.mp this
    have T : ∀ i, ∃ ε : Ordinal.{u}, ∀ h : i + 1 < n, (x ⟨i+1, h⟩ : Ordinal.{u}) = x ⟨i, by omega⟩ + ω ^ ε := fun i => by
      by_cases h : i + 1 < n
      · obtain ⟨ε, e⟩ := tight_iff.mp ((cl_tuple hx).mp h2 i h); exact ⟨ε, fun _ => e⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose ε H using T
    have H : Steps x ε := H
    have an (s : ℕ) (hs : s < n - 1) : ∃ r ≤ s, ε r = ε s ∧ ∀ q < r, ε q < ε r := by
      have e := H s (by omega)
      have le : ω ^ ε s ≤ (x ⟨s+1, by omega⟩ : Ordinal.{u}) := by rw [e]; exact le_add_self
      obtain ⟨⟨i, hi⟩, ei⟩ := h3 _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ _ e ⟨ω ^ ε s, le.trans_lt (x _).2⟩ rfl
      have ei := congrArg Subtype.val ei
      obtain ⟨r, rfl, e1, e2⟩ := st_find H (fun _ => z) hi ei
      refine ⟨r, ?_, e1, fun q hq => e1 ▸ e2 q hq⟩
      have := hx.le_iff_le.mp (Subtype.coe_le_coe.mp (ei.trans_le le))
      have := Fin.mk_le_mk.mp this
      omega
    refine ⟨z, ε, H, an, fun s hs δ e => ?_⟩
    obtain ⟨r, hr, e1, e2⟩ := an s hs
    have a := st_anchor H (fun _ => z) (show r + 1 < n by omega) e2
    rw [e1, e] at a
    have le : ω ^ δ ≤ (x ⟨r+1, by omega⟩ : Ordinal.{u}) := by rw [a]; exact (opow_le_opow_iff_right one_lt_omega0).mpr le_self_add
    obtain ⟨⟨i, hi⟩, ei⟩ := h4 δ _ ⟨_, rfl⟩ a ⟨ω ^ δ, le.trans_lt (x _).2⟩ rfl
    obtain ⟨t, rfl, e3, -⟩ := st_find H (fun _ => z) hi (congrArg Subtype.val ei)
    exact ⟨t, by omega, e3⟩
  · rintro ⟨z, ε, H, an, dn⟩
    have put (s : ℕ) (hs : s < n - 1) (p : Iio α) (ep : (p : Ordinal.{u}) = ω ^ ε s) : p ∈ Set.range x := by
      obtain ⟨r, hr, e1, e2⟩ := an s hs
      exact ⟨⟨r+1, by omega⟩, Subtype.ext (by rw [st_anchor H (fun _ => z) (show r + 1 < n by omega) e2, ep, e1])⟩
    refine ⟨fun o ho => ⟨_, Subtype.ext (z.trans ho.symm)⟩, (cl_tuple hx).mpr fun i hi => tight_iff.mpr ⟨_, H i hi⟩, ?_, ?_⟩
    · rintro _ ⟨⟨i, hi⟩, rfl⟩ _ ⟨⟨j, hj⟩, rfl⟩ c e p ep
      have ij : i < j := Fin.mk_lt_mk.mp (hx.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by rw [e]; exact lt_add_pw _ _)))
      obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact put j (by omega) p (by rw [ep, st_last H hj (by omega) e])
    · rintro δ _ ⟨⟨i, hi⟩, rfl⟩ e y ey
      obtain ⟨r, rfl, e1, -⟩ := st_find H (fun _ => z) hi e
      obtain ⟨t, ht, e2⟩ := dn r (by omega) δ e1
      exact put t ht y (by rw [ey, e2])
end

/-! ### Finite hulls -/

theorem log_of {a r : Ordinal.{u}} (h : r < ω ^ (a + 1)) (k : ω ^ a ≤ r) : log ω r = a := by
  have r0 : r ≠ 0 := ((pw_pos a).trans_le k).ne'
  refine le_antisymm ?_ ((opow_le_iff_le_log one_lt_omega0 r0).mp k)
  have := (lt_opow_iff_log_lt one_lt_omega0 r0).mp h
  rw [← Order.succ_eq_add_one] at this; exact Order.lt_succ_iff.mp this

/-- **Finite sets have finite hulls.** -/
theorem clN_hull (F : Set (Iio α)) (hF : F.Finite) : ∃ S : Set (Iio α), S.Finite ∧ ClN S ∧ F ⊆ S ∧ ∀ S', ClN S' → F ⊆ S' → S ⊆ S' := by
  have f0 : {o : Iio α | (o : Ordinal.{u}) = 0}.Finite := Set.Subsingleton.finite fun a ha b hb => Subtype.ext (ha.trans hb.symm)
  obtain ⟨S₁, s1, s2, s3, s4⟩ := exists_hull _ (hF.union f0)
  -- the exponents seen, and those below them
  let E₀ : Set Ordinal.{u} := {e | ∃ x ∈ S₁, ∃ z ∈ S₁, (z : Ordinal.{u}) = x + ω ^ e}
  have fE₀ : E₀.Finite := by
    refine ((s1.prod s1).image fun p : Iio α × Iio α => log ω ((p.2 : Ordinal.{u}) - p.1)).subset ?_
    rintro e ⟨x, hx, z, hz, h⟩
    exact ⟨(x, z), ⟨hx, hz⟩, by change log ω ((z : Ordinal.{u}) - x) = e; rw [h, Ordinal.add_sub_cancel, log_opow one_lt_omega0]⟩
  let E : Set Ordinal.{u} := {δ | ∃ n : ℕ, δ + n ∈ E₀}
  have fE : E.Finite := by
    refine (fE₀.biUnion fun y _ => MainBenchCfx.below_fin y).subset ?_
    rintro δ ⟨n, h⟩
    exact Set.mem_biUnion h ⟨n, rfl⟩
  have E₀E : E₀ ⊆ E := fun e h => ⟨0, by simpa using h⟩
  let A : Set (Iio α) := {p | ∃ e ∈ E, (p : Ordinal.{u}) = ω ^ e}
  have fA : A.Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ((fE.image fun e => ω ^ e).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨p, ⟨e, he, h⟩, rfl⟩; exact ⟨e, he, h.symm⟩
  have o1 {o : Iio α} (h : (o : Ordinal.{u}) = 0) : o ∈ S₁ := s3 (.inr h)
  -- leading powers of points of S₁
  have lead {y p : Iio α} (hy : y ∈ S₁) (y0 : (y : Ordinal.{u}) ≠ 0) (hp : (p : Ordinal.{u}) = ω ^ log ω y) : p ∈ S₁ := by
    have l0 : (0 : Ordinal.{u}) < α := lt_of_le_of_lt zero_le y.2
    have l : (⟨0, l0⟩ : Iio α) < y := Subtype.coe_lt_coe.mp (pos_iff_ne_zero.mpr y0)
    have := cl_iff.mp s2 _ (o1 (o := ⟨0, l0⟩) rfl) y hy l
    convert this using 1
    exact Subtype.ext (by rw [hp]; change _ = 0 + ω ^ log ω ((y : Ordinal.{u}) - 0); rw [zero_add, Ordinal.sub_zero])
  refine ⟨S₁ ∪ A, s1.union fA, clN_iff.mpr ⟨fun o h => .inl (o1 h), cl_iff.mpr ?_, ?_, ?_⟩, (Set.subset_union_left.trans s3).trans Set.subset_union_left, fun S' c' f' => ?_⟩
  · -- `Cl`
    intro x hx y hy l
    rcases hy with hy | ⟨e, he, ey⟩
    · rcases hx with hx | ⟨e, he, ex⟩
      · exact .inl (cl_iff.mp s2 x hx y hy l)
      · have y0 : (y : Ordinal.{u}) ≠ 0 := (lt_of_le_of_lt zero_le (Subtype.coe_lt_coe.mpr l)).ne'
        have P : ω ^ log ω (y : Ordinal.{u}) < α := (opow_log_le_self ω y0).trans_lt y.2
        have hP : (⟨_, P⟩ : Iio α) ∈ S₁ := lead hy y0 rfl
        have le : e ≤ log ω y := (opow_le_iff_le_log one_lt_omega0 y0).mp (by rw [← ex]; exact (Subtype.coe_lt_coe.mpr l).le)
        rcases le.eq_or_lt with q | q
        · have : x = ⟨_, P⟩ := Subtype.ext (by rw [ex, q])
          exact .inl (cl_iff.mp s2 x (this ▸ hP) y hy l)
        · have a : (x : Ordinal.{u}) + y = y := add_of_omega0_opow_le (by rw [ex]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr q) (opow_log_le_self ω y0)
          have b : (y : Ordinal.{u}) - x = y := by conv_lhs => rw [← a]
                                                   exact Ordinal.add_sub_cancel _ _
          left; convert hP using 1
          exact Subtype.ext (by change (x : Ordinal.{u}) + ω ^ log ω ((y : Ordinal.{u}) - x) = _; rw [b]; exact absorb_lt (by rw [ex]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr q))
    · right
      refine ⟨e, he, ?_⟩
      have l' : (x : Ordinal.{u}) < ω ^ e := ey ▸ Subtype.coe_lt_coe.mpr l
      have b : (y : Ordinal.{u}) - x = ω ^ e := by rw [ey]; conv_lhs => rw [← absorb_lt l']
                                                   exact Ordinal.add_sub_cancel _ _
      change (x : Ordinal.{u}) + ω ^ log ω ((y : Ordinal.{u}) - x) = _
      rw [b, log_opow one_lt_omega0, absorb_lt l']
  · -- sizes
    intro x hx z hz c e p ep
    rcases hz with hz | ⟨d, hd, ez⟩
    · have key (hx : x ∈ S₁) : p ∈ S₁ ∪ A := .inr ⟨c, E₀E ⟨x, hx, z, hz, e⟩, ep⟩
      rcases hx with hx | ⟨d, hd, ex⟩
      · exact key hx
      · rcases lt_or_ge d c with q | q
        · have : p = z := Subtype.ext (by rw [ep, e, ex]; exact (absorb_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr q)).symm)
          exact .inl (this ▸ hz)
        · refine key (lead hz (by rw [e]; exact ((pw_pos c).trans_le le_add_self).ne') ?_)
          rw [e, ex, log_of (a := d) ?_ le_self_add]
          have dd : d < d + 1 := lt_add_of_pos_right _ one_pos
          exact isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).mpr dd) ((opow_lt_opow_iff_right one_lt_omega0).mpr (q.trans_lt dd))
    · rw [ez] at e
      exact .inr ⟨d, hd, by rw [ep, (last_exp e.symm).1]⟩
  · -- one step down
    rintro δ p (hp | ⟨e, ⟨n, hn⟩, ep'⟩) ep y ey
    · refine .inr ⟨δ, ⟨1, ?_⟩, ey⟩
      exact ⟨⟨0, show (0 : Ordinal.{u}) < α from lt_of_le_of_lt zero_le p.2⟩, o1 rfl, p, hp, by change (p : Ordinal.{u}) = 0 + ω ^ (δ + ((1 : ℕ) : Ordinal.{u})); rw [ep, zero_add, Nat.cast_one]⟩
    · rw [ep, opow_right_inj one_lt_omega0] at ep'
      exact .inr ⟨δ, ⟨1 + n, by rw [Nat.cast_add, ← add_assoc, Nat.cast_one, ep']; exact hn⟩, ey⟩
  · obtain ⟨c0, c1, c2, c3⟩ := clN_iff.mp c'
    have sub := s4 S' c1 (Set.union_subset f' fun o h => c0 o h)
    refine Set.union_subset sub ?_
    rintro p ⟨e, ⟨n, hn⟩, ep⟩
    have down : ∀ (n : ℕ) (e : Ordinal.{u}), e + n ∈ E₀ → ∀ p : Iio α, (p : Ordinal.{u}) = ω ^ e → p ∈ S' := by
      intro n
      induction n with
      | zero => rintro e ⟨x, hx, z, hz, h⟩ p ep; exact c2 x (sub hx) z (sub hz) e (by simpa using h) p ep
      | succ n ih =>
        intro e hn p ep
        have hn : e + 1 + n ∈ E₀ := by rwa [Nat.cast_succ, ← Nat.cast_add_one, add_comm n 1, Nat.cast_add, Nat.cast_one, ← add_assoc] at hn
        have lt : ω ^ (e + 1) < α := by
          obtain ⟨x, hx, z, hz, h⟩ := hn
          refine lt_of_le_of_lt ?_ z.2
          rw [h]; exact ((opow_le_opow_iff_right one_lt_omega0).mpr le_self_add).trans le_add_self
        exact c3 e _ (ih (e + 1) hn ⟨_, lt⟩ rfl) rfl p ep
    exact down n e hn p ep

#print axioms clN_hull
#print axioms clN_tuple
#print axioms down_infinite

end LogicUnity.CrossRepo.MainBenchEnx
