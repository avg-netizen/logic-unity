import LogicUnity.CrossRepo.RoadFoothillsRule
import LogicUnity.CrossRepo.RoadFoothillsTypes
import LogicUnity.CrossRepo.RoadFoothillsSteady

/-!
# The structures `(ω ^ a, <, ≤₁)`: how they are built, and why their theories become constant

A foothill (region U, lane F, 26 December 2026). Order 1 only, over the order alone; nothing on orders 2 and 3, on labelled patterns, or
on the systems E and I.

`M a` is the structure on the points strictly between `0` and `ω ^ a`, `A a` that on the points from `1` to `ρ a`: a copy of the reach of
each `θ + ω ^ a`. `β c = M c + rt (A c)`: the points up to `ω ^ c`, then `ω ^ c` with its reach.

* `iso_succ`: `M (c + 1)` is `ω` copies of `β c`. `iso_lim`: for a limit `a ≤ ε₀`, `M a` is the sum of the `β (c i)` for each sequence
  `c i < a` that is unbounded in `a`. `iso_A`: `A (ω ^ l + a) = β l + A a`. `M 0` and `A 0` are empty. `built`: so everything is built
  from the empty structure by sums, `ω`-sums and `rt`.
* `constant`: for each `n` the type of depth `n` of `(ω ^ a, <, ≤₁)` is the same for all large `a ≤ ε₀`.
* `sentences`: **for each first-order sentence `φ` in `<` and `≤₁` there is `c < ε₀` such that `φ` has the same truth value in
  `(ω ^ a, <, ≤₁)` for all `a` with `c < a ≤ ε₀`.** Here `≤₁` is any relation with the defining property `ResP` over the order alone.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsTower
open Ordinal hiding add
open Set RoadFoothillsRule RoadFoothillsTypes RoadFoothillBase.Jump
open scoped Cardinal

/-- The structure on a set of ordinals. -/
def sub (s : Set O) : Str.{1} := ⟨s, fun x y => x.1 < y.1, fun x y => Rel x.1 y.1⟩

/-! ### Pieces of the ordinals -/

theorem rel_not_gt {x y : O} (h : x < y) : ¬ Rel y x := fun r => absurd r.le (not_le.2 h)

noncomputable def isoSplit {s t : Set O} (h : ∀ x ∈ s, ∀ y ∈ t, x < y ∧ ¬ Rel x y) : Iso (add (sub s) (sub t)) (sub (s ∪ t)) :=
  Iso.ofBij (fun | .inl x => ⟨x.1, .inl x.2⟩ | .inr x => ⟨x.1, .inr x.2⟩)
    ⟨by
      rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩) e <;> have e' : x = y := congrArg Subtype.val e
      · subst e'; rfl
      · exact absurd e' (h x hx y hy).1.ne
      · exact absurd e' (h y hy x hx).1.ne'
      · subst e'; rfl,
     by rintro ⟨x, hx | hx⟩; exacts [⟨.inl ⟨x, hx⟩, rfl⟩, ⟨.inr ⟨x, hx⟩, rfl⟩]⟩
    (by
      rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩)
      · simp [add, sub]
      · simp [add, sub, (h x hx y hy).1]
      · simp [add, sub, (h y hy x hx).1.le]
      · simp [add, sub])
    (by
      rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩)
      · simp [add, sub]
      · simp [add, sub, (h x hx y hy).2]
      · simp [add, sub, rel_not_gt (h y hy x hx).1]
      · simp [add, sub])

/-- **Lemma 1**: moving a set of points `> 0` behind `y` changes nothing. -/
noncomputable def isoShift {s : Set O} (y : O) (h : ∀ x ∈ s, x ≠ 0) : Iso (sub s) (sub ((y + ·) '' s)) :=
  Iso.ofBij (fun x => ⟨y + x.1, x.1, x.2, rfl⟩)
    ⟨fun x x' e => Subtype.ext (add_left_cancel (congrArg Subtype.val e : y + x.1 = y + x'.1)), by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
    (fun x x' => (add_lt_add_iff_left y).symm) (fun x x' => (rel_shift (h x.1 x.2)).symm)

noncomputable def isoRoot {s : Set O} (x : O) (h : ∀ y ∈ s, x < y ∧ Rel x y) : Iso (rt (sub s)) (sub (insert x s)) :=
  Iso.ofBij (fun | none => ⟨x, .inl rfl⟩ | some y => ⟨y.1, .inr y.2⟩)
    ⟨by
      rintro (_ | ⟨y, hy⟩) (_ | ⟨z, hz⟩) e
      · rfl
      · exact absurd (congrArg Subtype.val e : x = z) (h z hz).1.ne
      · exact absurd (congrArg Subtype.val e : y = x) (h y hy).1.ne'
      · have : y = z := congrArg Subtype.val e
        subst this; rfl,
     by rintro ⟨y, rfl | hy⟩; exacts [⟨none, rfl⟩, ⟨some ⟨y, hy⟩, rfl⟩]⟩
    (by
      rintro (_ | ⟨y, hy⟩) (_ | ⟨z, hz⟩)
      · simp [rt, sub]
      · simp [rt, sub, (h z hz).1]
      · simp [rt, sub, (h y hy).1.le]
      · simp [rt, sub])
    (by
      rintro (_ | ⟨y, hy⟩) (_ | ⟨z, hz⟩)
      · simp [rt, sub, show Rel x x from .inl rfl]
      · simp [rt, sub, (h z hz).2]
      · simp [rt, sub, rel_not_gt (h y hy).1]
      · simp [rt, sub])

noncomputable def isoUnion {s : ℕ → Set O} (h : ∀ i j, i < j → ∀ x ∈ s i, ∀ y ∈ s j, x < y ∧ ¬ Rel x y) :
    Iso (gsum (· < ·) fun i => sub (s i)) (sub (⋃ i, s i)) :=
  Iso.ofBij (fun x => ⟨x.2.1, mem_iUnion.2 ⟨x.1, x.2.2⟩⟩)
    ⟨by
      rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ e
      have e' : x = y := congrArg Subtype.val e
      subst e'
      rcases lt_trichotomy i j with k | rfl | k
      · exact absurd (h i j k x hx x hy).1 (lt_irrefl _)
      · rfl
      · exact absurd (h j i k x hy x hx).1 (lt_irrefl _),
     by rintro ⟨x, hx⟩; obtain ⟨i, hi⟩ := mem_iUnion.1 hx; exact ⟨⟨i, x, hi⟩, rfl⟩⟩
    (by
      rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩
      rcases lt_trichotomy i j with k | rfl | k
      · simp [gsum, sub, k, (h i j k x hx y hy).1]
      · simp [gsum, sub]
      · simp [gsum, sub, k.not_gt, k.ne', (h j i k y hy x hx).1.le])
    (by
      rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩
      rcases lt_trichotomy i j with k | rfl | k
      · simp [gsum, sub, k.ne, (h i j k x hx y hy).2]
      · simp [gsum, sub]
      · simp [gsum, sub, k.ne', rel_not_gt (h j i k y hy x hx).1])

/-! ### The building plan -/

noncomputable def M (a : O) : Str.{1} := sub (Ioo 0 (ω ^ a))
noncomputable def A (a : O) : Str.{1} := sub (Ioc 0 (ρ a))
/-- The points up to `ω ^ c`, then `ω ^ c` and its reach. -/
noncomputable def β (c : O) : Str.{1} := add (M c) (rt (A c))

theorem image_Ioc (y b : O) : (y + ·) '' Ioc 0 b = Ioc y (y + b) := by
  ext x; constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨lt_add_of_pos_right _ h1, add_le_add_right h2 _⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨z, rfl⟩ := exists_add_of_le h1.le
    exact ⟨z, ⟨pos_iff_ne_zero.2 (by rintro rfl; simp at h1), le_of_add_le_add_left h2⟩, rfl⟩

theorem no_cross {a x y : O} (ha : a < ε₀) (h0 : 0 < x) (h1 : x ≤ ρ a) (h2 : ρ a < y) : ¬ Rel x y := fun r => by
  obtain ⟨θ, e, he⟩ := last_exists x h0.ne'
  exact absurd (((rel_iff he).1 r).2.trans (closedA ha he h1)) (not_le.2 h2)

theorem no_cross_pow {a x y : O} (ha : a ≤ ε₀) (h0 : 0 < x) (h1 : x < ω ^ a) (h2 : ω ^ a ≤ y) : ¬ Rel x y := fun r => by
  obtain ⟨θ, e, he⟩ := last_exists x h0.ne'
  have : x < ε₀ := h1.trans_le ((pow_mono ha).trans (omega0_opow_epsilon 0).le)
  exact absurd (((rel_iff he).1 r).2.trans_lt (closedM he h1 this).2) (not_lt.2 h2)

theorem ρ_pow {l : O} (h : l < ε₀) : ρ (ω ^ l) = ω ^ l + ρ l := by
  have := dec_add (l := l) (a := 0) (opow_pos _ omega0_pos) (by rw [add_zero]; exact pow_eps h)
  rwa [add_zero, ρ_zero, add_zero] at this

/-- `β c` is the piece from `y` on, for every `y`. -/
theorem iso_β {c : O} (hc : c < ε₀) (y : O) : Nonempty (Iso (β c) (sub (Ioc y (y + ρ (ω ^ c))))) := by
  have p : (0 : O) < ω ^ c := opow_pos _ omega0_pos
  have r1 : Rel (ω ^ c) (ω ^ c + ρ c) := (rel_iff (zero_add _).symm).2 ⟨le_self_add, le_rfl⟩
  have i1 := isoShift (s := Ioc 0 (ρ c)) (ω ^ c) fun x hx => hx.1.ne'
  rw [image_Ioc] at i1
  have i2 := isoRoot (s := Ioc (ω ^ c) (ω ^ c + ρ c)) (ω ^ c) fun y hy => ⟨hy.1, (rel_iff (zero_add _).symm).2 ⟨hy.1.le, hy.2⟩⟩
  have i3 := isoSplit (s := Ioo 0 (ω ^ c)) (t := insert (ω ^ c) (Ioc (ω ^ c) (ω ^ c + ρ c))) (by
    intro x hx y hy
    have : ω ^ c ≤ y := by rcases hy with rfl | hy; exacts [le_rfl, hy.1.le]
    exact ⟨hx.2.trans_le this, no_cross_pow hc.le hx.1 hx.2 this⟩)
  have e : Ioo 0 (ω ^ c) ∪ insert (ω ^ c) (Ioc (ω ^ c) (ω ^ c + ρ c)) = Ioc 0 (ρ (ω ^ c)) := by
    rw [ρ_pow hc]; ext x; constructor
    · rintro (h | rfl | h)
      exacts [⟨h.1, h.2.le.trans le_self_add⟩, ⟨p, le_self_add⟩, ⟨p.trans h.1, h.2⟩]
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy x (ω ^ c) with h | h | h
      exacts [.inl ⟨h1, h⟩, .inr (.inl h), .inr (.inr ⟨h, h2⟩)]
  rw [e] at i3
  have i4 := isoShift (s := Ioc 0 (ρ (ω ^ c))) y fun x hx => hx.1.ne'
  rw [image_Ioc] at i4
  exact ⟨((isoAdd (Iso.refl _) ((isoRt i1).trans i2)).trans i3).trans i4⟩

/-- The end points of the pieces. -/
noncomputable def ys (c : ℕ → O) : ℕ → O
  | 0 => 0
  | i + 1 => ys c i + ρ (ω ^ c i)

/-- **Lemma 2 (1), (2)**: `M a` is the sum of the `β (c i)`, if the pieces exhaust `ω ^ a`. -/
theorem iso_sum {a : O} (ha : a ≤ ε₀) {c : ℕ → O} (hc : ∀ i, c i < a) (cof : ∀ x < ω ^ a, ∃ i, x ≤ ys c i) :
    Nonempty (Iso (M a) (gsum (· < ·) fun i => β (c i))) := by
  have hε : ∀ i, c i < ε₀ := fun i => (hc i).trans_le ha
  have up : Monotone (ys c) := monotone_nat_of_le_succ fun i => le_self_add
  have lt : ∀ i, ys c i < ω ^ a := fun i => by
    induction i with
    | zero => exact opow_pos _ omega0_pos
    | succ i ih =>
      refine add_pow ih ?_
      rw [ρ_pow (hε i)]
      exact add_pow (pow_lt (hc i)) ((ρ_lt' (hε i)).trans_le (pow_mono (Order.add_one_le_of_lt (hc i))))
  have e : (⋃ i, Ioc (ys c i) (ys c i + ρ (ω ^ c i))) = Ioo 0 (ω ^ a) := by
    classical
    ext x; simp only [mem_iUnion]; constructor
    · rintro ⟨i, h1, h2⟩; exact ⟨bot_le.trans_lt h1, h2.trans_lt (lt (i + 1))⟩
    · rintro ⟨h1, h2⟩
      have ex := cof x h2
      have k := Nat.find_spec ex
      obtain ⟨m, hm⟩ : ∃ m, Nat.find ex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
        rw [h] at k; exact absurd k (not_le.2 h1)
      exact ⟨m, not_le.1 (Nat.find_min ex (by omega)), by rw [hm] at k; exact k⟩
  have i := isoUnion (s := fun i => Ioc (ys c i) (ys c i + ρ (ω ^ c i))) (by
    intro i j hij x hx y hy
    have h1 : ys c i + ρ (ω ^ c i) < y := (up hij : ys c (i + 1) ≤ ys c j).trans_lt hy.1
    refine ⟨hx.2.trans_lt h1, ?_⟩
    obtain ⟨ξ, rfl⟩ := exists_add_of_le hx.1.le
    obtain ⟨η, rfl⟩ := exists_add_of_le ((le_self_add : ys c i ≤ _).trans h1.le)
    have ξ0 : ξ ≠ 0 := by rintro rfl; simpa using hx.1
    rw [rel_shift ξ0]
    exact no_cross (pow_eps (hε i)) (pos_iff_ne_zero.2 ξ0) (le_of_add_le_add_left hx.2) (lt_of_add_lt_add_left h1))
  rw [e] at i
  exact ⟨(Iso.symm i).trans (isoGsum fun k => Iso.symm (iso_β (hε k) (ys c k)).some)⟩

theorem iso_succ {c : O} (hc : c < ε₀) : Nonempty (Iso (M (c + 1)) (om (β c))) := by
  have le : c + 1 ≤ ε₀ := Order.add_one_le_of_lt hc
  refine iso_sum le (c := fun _ => c) (fun _ => lt_add_one c) fun x hx => ?_
  rw [opow_add, opow_one, lt_mul_iff_of_isSuccLimit isSuccLimit_omega0] at hx
  obtain ⟨d, hd, hx⟩ := hx
  obtain ⟨k, rfl⟩ := lt_omega0.1 hd
  refine ⟨k, hx.le.trans ?_⟩
  clear hx hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    refine add_le_add ih ?_
    rw [ρ_pow hc]; exact le_self_add

theorem iso_lim {a : O} (ha : a ≤ ε₀) (hl : ∀ c < a, c + 1 < a) (h0 : 0 < a) {c : ℕ → O} (hc : ∀ i, c i < a) (cof : ∀ b < a, ∃ i, b ≤ c i) :
    Nonempty (Iso (M a) (gsum (· < ·) fun i => β (c i))) := by
  refine iso_sum ha hc fun x hx => ?_
  have lim : Order.IsSuccLimit a := by
    refine ⟨fun h => ?_, fun b hb => ?_⟩
    · exact h0.not_ge (h bot_le)
    · exact absurd (hl b hb.1) fun h => hb.2 (lt_add_one b) h
  obtain ⟨b, hb, hx⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lim).1 hx
  obtain ⟨i, hi⟩ := cof b hb
  refine ⟨i + 1, hx.le.trans ((pow_mono hi).trans ?_)⟩
  rw [ys, ρ_pow ((hc i).trans_le ha)]
  exact le_self_add.trans le_add_self

/-- **Lemma 2 (4)**: the reach is a sum of the same pieces, along the normal form. -/
theorem iso_A {l a : O} (h : a < ω ^ (l + 1)) (hε : ω ^ l + a < ε₀) : Nonempty (Iso (A (ω ^ l + a)) (add (β l) (A a))) := by
  have lε : ω ^ l < ε₀ := le_self_add.trans_lt hε
  have l1 : l < ε₀ := (right_le_opow l one_lt_omega0).trans_lt lε
  have i1 := isoShift (s := Ioc 0 (ρ a)) (ρ (ω ^ l)) fun x hx => hx.1.ne'
  rw [image_Ioc] at i1
  have i2 := isoSplit (s := Ioc 0 (ρ (ω ^ l))) (t := Ioc (ρ (ω ^ l)) (ρ (ω ^ l) + ρ a)) fun x hx y hy =>
    ⟨hx.2.trans_lt hy.1, no_cross lε hx.1 hx.2 hy.1⟩
  rw [Ioc_union_Ioc_eq_Ioc (a := (0 : O)) bot_le le_self_add] at i2
  have i3 := (iso_β l1 0).some
  rw [zero_add] at i3
  have e : A (ω ^ l + a) = sub (Ioc 0 (ρ (ω ^ l) + ρ a)) := by rw [A, dec_add h hε, ρ_pow l1]
  rw [e]
  exact ⟨((isoAdd i3 i1).trans i2).symm⟩

/-- **Lemma 2 (3)**: `M c` is an initial piece of `M a`. -/
theorem iso_down {c a : O} (h : c ≤ a) (ha : a ≤ ε₀) : Nonempty (Iso (M a) (add (M c) (sub (Ico (ω ^ c) (ω ^ a))))) := by
  have i := isoSplit (s := Ioo 0 (ω ^ c)) (t := Ico (ω ^ c) (ω ^ a)) fun x hx y hy =>
    ⟨hx.2.trans_le hy.1, no_cross_pow (h.trans ha) hx.1 hx.2 hy.1⟩
  rw [Ioo_union_Ico_eq_Ioo (opow_pos _ omega0_pos) (pow_mono h)] at i
  exact ⟨i.symm⟩

/-! ### Limits below `ε₀` have unbounded sequences -/

theorem seq {a : O} (ha : a ≤ ε₀) (h0 : 0 < a) : ∃ g : ℕ → O, (∀ i, g i < a) ∧ ∀ b < a, ∃ i, b ≤ g i := by
  rcases ha.eq_or_lt with rfl | ha
  · refine ⟨fun n => (fun a ↦ ω ^ a)^[n] 0, iterate_omega0_opow_lt_epsilon_zero, fun b hb => ?_⟩
    obtain ⟨n, hn⟩ := lt_epsilon_zero.1 hb; exact ⟨n, hn.le⟩
  · have w1 : ∀ n : ℕ, (fun a : O ↦ ω ^ a)^[n] 0 < ω_ 1 := fun n => by
      induction n with
      | zero => exact omega_pos 1
      | succ n ih => rw [Function.iterate_succ_apply']; exact isPrincipal_opow_omega 1 omega0_lt_omega_one ih
    obtain ⟨n, hn⟩ := lt_epsilon_zero.1 ha
    have ha1 : a.card < ℵ_ 1 := by
      have := hn.trans (w1 n); rwa [Cardinal.lt_omega_iff_card_lt] at this
    have hc : Countable (Iio a) := by
      rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
      rw [← Cardinal.lt_aleph_one_iff]; exact ha1
    have : Nonempty (Iio a) := ⟨⟨0, h0⟩⟩
    obtain ⟨g, hg⟩ := exists_surjective_nat (Iio a)
    exact ⟨fun i => (g i).1, fun i => (g i).2, fun b hb => by obtain ⟨i, hi⟩ := hg ⟨b, hb⟩; exact ⟨i, (congrArg Subtype.val hi).ge⟩⟩

/-! ### Everything is built from nothing -/

/-- What can be built from the empty structure by sums, `ω`-sums, and "a new point that reaches all". -/
inductive Built : Str.{1} → Prop
  | nil : Built nil
  | iso {A B : Str.{1}} (i : Iso A B) (h : Built A) : Built B
  | add {A B : Str.{1}} (h : Built A) (k : Built B) : Built (add A B)
  | sum {F : ℕ → Str.{1}} (h : ∀ i, Built (F i)) : Built (gsum (· < ·) F)
  | rt {A : Str.{1}} (h : Built A) : Built (rt A)

theorem built_empty {s : Set O} (h : s = ∅) : Built (sub s) := by
  subst h
  exact .iso (A := RoadFoothillsTypes.nil) ⟨fun x => PEmpty.elim x, fun x => absurd x.2 (notMem_empty _), fun x => PEmpty.elim x, fun x => absurd x.2 (notMem_empty _),
    fun x => PEmpty.elim x, fun x => PEmpty.elim x⟩ .nil

/-- **The structures `M a` for `a ≤ ε₀`, and the reaches `A a` for `a < ε₀`, are built from the empty structure.** -/
theorem built (a : O) : (a < ε₀ → Built (A a)) ∧ (a ≤ ε₀ → Built (M a)) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have hβ : ∀ c < a, c < ε₀ → Built (β c) := fun c h k => .add ((ih c h).2 k.le) (.rt ((ih c h).1 k))
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · rcases eq_or_ne a 0 with rfl | a0
      · exact built_empty (by rw [ρ_zero]; exact Ioc_self _)
      · obtain ⟨l, a', l1, l2, e, -, hl⟩ := dec ha a0
        have := iso_A (l := l) (a := a') (l2.trans (by rw [← hl]; exact lt_opow_succ_log_self one_lt_omega0 a)) (by rwa [← e])
        rw [← e] at this
        exact .iso this.some.symm (.add (hβ l l1 (l1.trans ha)) ((ih a' l2).1 (l2.trans ha)))
    · rcases eq_or_ne a 0 with rfl | a0
      · refine built_empty (Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_)
        rw [opow_zero] at hx; exact absurd (Order.one_le_iff_pos.2 hx.1) (not_le.2 hx.2)
      by_cases hl : ∀ c < a, c + 1 < a
      · obtain ⟨g, g1, g2⟩ := seq ha (pos_iff_ne_zero.2 a0)
        exact .iso (iso_lim ha hl (pos_iff_ne_zero.2 a0) g1 g2).some.symm (.sum fun i => hβ _ (g1 i) ((g1 i).trans_le ha))
      · push Not at hl
        obtain ⟨c, c1, c2⟩ := hl
        have e : a = c + 1 := le_antisymm c2 (Order.add_one_le_of_lt c1)
        subst e
        have hc := c1.trans_le ha
        exact .iso (iso_succ hc).some.symm (.sum fun _ => hβ c c1 hc)

/-! ### The types are constant from some place on -/

theorem constant_M (n : ℕ) : ∃ c < (ε₀ : O), ∃ p, ∀ a, c < a → a ≤ ε₀ → cl n (M a) = p := by
  have ε0 : (0 : O) < ε₀ := epsilon_pos 0
  have εs : ∀ c < (ε₀ : O), c + 1 < ε₀ := fun c hc => by
    have h1 : (1 : O) < ω ^ (ε₀ : O) := by simpa using pow_lt ε0
    have := add_pow (c := ε₀) (a := c) (b := 1) (by rwa [omega0_opow_epsilon]) h1
    rwa [omega0_opow_epsilon] at this
  refine RoadFoothillsSteady.steady (w := w n) (w_mul n) ε0 εs (fun a => cl n (M a)) (fun a => cl n (rt (A a))) ?_ ?_ ?_
  · intro c hc; exact Iso.cl (iso_succ hc).some
  · intro a ha d hd hl
    have h0 : 0 < a := bot_le.trans_lt hd
    -- one type occurs again and again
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
    refine ⟨c 0, (le_max_left _ _).trans (c1 0), c2 0, ?_⟩
    refine (Iso.cl i).trans ?_
    exact cl_eq.2 (same_gsum (fun i => lt_irrefl i) fun j => cl_eq.1 ((c3 j).trans (c3 0).symm))
  · intro c a h ha; exact ⟨cl n (sub (Ico (ω ^ c) (ω ^ a))), Iso.cl (iso_down h ha.le).some⟩

/-- `(ω ^ a, <, R)`. -/
noncomputable def full (R : O → O → Prop) (a : O) : Str.{1} := ⟨Iio (ω ^ a), fun x y => x.1 < y.1, fun x y => R x.1 y.1⟩

theorem iso_full {R : O → O → Prop} (h : ResP (fun _ _ _ => False) R) {a : O} (ha : a ≤ ε₀) : Nonempty (Iso (full R a) (add (sub {0}) (M a))) := by
  have p : (0 : O) < ω ^ a := opow_pos _ omega0_pos
  have i := isoSplit (s := {0}) (t := Ioo 0 (ω ^ a)) (by rintro x rfl y hy; exact ⟨hy.1, not_rel_zero hy.1.ne'⟩)
  have e : ({0} ∪ Ioo 0 (ω ^ a) : Set O) = Iio (ω ^ a) := by
    ext x; constructor
    · rintro (rfl | h); exacts [p, h.2]
    · intro h; rcases eq_or_ne x 0 with h' | h'; exacts [.inl h', .inr ⟨pos_iff_ne_zero.2 h', h⟩]
  rw [e] at i
  have j : Iso (full R a) (sub (Iio (ω ^ a))) := ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun x y =>
    rule h ((y.2 : y.1 < ω ^ a).trans_le ((pow_mono ha).trans (omega0_opow_epsilon 0).le))⟩
  exact ⟨j.trans i.symm⟩

variable {R : O → O → Prop}

/-- **For each depth the type of `(ω ^ a, <, ≤₁)` is the same for all large `a ≤ ε₀`.** -/
theorem constant (h : ResP (fun _ _ _ => False) R) (n : ℕ) : ∃ c < (ε₀ : O), ∀ a, c < a → a ≤ ε₀ → Same n (full R a) (full R ε₀) := by
  obtain ⟨c, hc, p, hp⟩ := constant_M n
  refine ⟨c, hc, fun a h1 h2 => cl_eq.1 ?_⟩
  rw [Iso.cl (iso_full h h2).some, Iso.cl (iso_full h le_rfl).some, cl_add, cl_add, hp a h1 h2, hp ε₀ hc le_rfl]

open FirstOrder in
/-- **Each first-order sentence in `<` and `≤₁` has the same truth value in `(ω ^ a, <, ≤₁)` for all large `a ≤ ε₀`.** -/
theorem sentences (h : ResP (fun _ _ _ => False) R) (φ : L2.Sentence) :
    ∃ c < (ε₀ : O), ∀ a, c < a → a ≤ ε₀ → ((full R a).C ⊨ φ ↔ (full R ε₀).C ⊨ φ) := by
  obtain ⟨c, hc, hp⟩ := constant h (depth φ)
  exact ⟨c, hc, fun a h1 h2 => sentence_iff (hp a h1 h2) φ le_rfl⟩

/-- There is such a relation, so `sentences` is not empty. -/
theorem exists_le1 : ∃ R : O → O → Prop, ResP (fun _ _ _ => False) R := RoadFoothillsMinimal.exists_resP

/-- `(ω ^ ε₀, <, ≤₁)` is `(ε₀, <, ≤₁)`. -/
theorem top : ω ^ (ε₀ : O) = ε₀ := omega0_opow_epsilon 0

#print axioms built
#print axioms iso_lim
#print axioms sentences
end LogicUnity.CrossRepo.RoadFoothillsTower
