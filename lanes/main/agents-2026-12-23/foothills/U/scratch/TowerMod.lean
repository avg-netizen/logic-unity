import LogicUnity.CrossRepo.RoadFoothillsRuleMod
import LogicUnity.CrossRepo.RoadFoothillsTower

/-!
# The structures `(ω ^ (s + a), <, ≤₁)` over the order with the colours "remainder modulo `ω ^ s`"

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled patterns, or on the systems E and I.

The same plan as in `RoadFoothillsTower`, with a bare stretch at the start: `M s 0` is the bare order between `0` and `ω ^ s`, `M s (a + 1)` is `ω`
copies of `β s a = M s a + rt (A s a)`, and `M s a` for a limit `a` is a sum of the `β s (c i)`. So this is the recursion with the start `ω ^ s`.

* `sentences`: for each first-order sentence `φ` in `<` and `≤₁` there is `c < ε₀` such that `φ` has the same truth value in `(ω ^ (s + a), <, ≤₁)`
  for all `a` with `c < a ≤ ε₀`. The colours are used to define `≤₁`, and then forgotten.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsTowerMod
open Ordinal hiding add
open Set RoadFoothillBase RoadFoothillsRuleMod RoadFoothillsTypes
open RoadFoothillsRule (O lt_pow pow_eps add_pow pow_mono pow_lt below_add last_unique last_exists last_lt)
open RoadFoothillsTower (image_Ioc seq)

variable {s : O}

/-- The structure on a set of ordinals. -/
def sub (s : O) (t : Set O) : Str.{1} := ⟨t, fun x y => x.1 < y.1, fun x y => Rel s x.1 y.1⟩

/-! ### Pieces of the ordinals -/

theorem rel_not_gt {x y : O} (h : x < y) : ¬ Rel s y x := fun r => absurd r.le (not_le.2 h)

noncomputable def isoSplit {S T : Set O} (h : ∀ x ∈ S, ∀ y ∈ T, x < y ∧ ¬ Rel s x y) : Iso (add (sub s S) (sub s T)) (sub s (S ∪ T)) :=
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
noncomputable def isoShift {S : Set O} (y : O) (h : ∀ x ∈ S, x ≠ 0) : Iso (sub s S) (sub s ((y + ·) '' S)) :=
  Iso.ofBij (fun x => ⟨y + x.1, x.1, x.2, rfl⟩)
    ⟨fun x x' e => Subtype.ext (add_left_cancel (congrArg Subtype.val e : y + x.1 = y + x'.1)), by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
    (fun x x' => (add_lt_add_iff_left y).symm) (fun x x' => (rel_shift (h x.1 x.2)).symm)

noncomputable def isoRoot {S : Set O} (x : O) (h : ∀ y ∈ S, x < y ∧ Rel s x y) : Iso (rt (sub s S)) (sub s (insert x S)) :=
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
      · simp [rt, sub, show Rel s x x from .inl rfl]
      · simp [rt, sub, (h z hz).2]
      · simp [rt, sub, rel_not_gt (h y hy).1]
      · simp [rt, sub])

noncomputable def isoUnion {S : ℕ → Set O} (h : ∀ i j, i < j → ∀ x ∈ S i, ∀ y ∈ S j, x < y ∧ ¬ Rel s x y) :
    Iso (gsum (· < ·) fun i => sub s (S i)) (sub s (⋃ i, S i)) :=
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

noncomputable def M (s a : O) : Str.{1} := sub s (Ioo 0 (ω ^ (s + a)))
noncomputable def A (s a : O) : Str.{1} := sub s (Ioc 0 (ρ s a))
/-- The points up to `ω ^ (s + c)`, then this point and its reach. -/
noncomputable def β (s c : O) : Str.{1} := add (M s c) (rt (A s c))
/-- The length of `β s c`. -/
noncomputable def P (s c : O) : O := ω ^ (s + c) + ρ s c

theorem add_eps {a : O} (hs : s < ε₀) (h : a < ε₀) : s + a < ε₀ := by
  have := add_pow (c := ε₀) (a := s) (b := a) (by rwa [omega0_opow_epsilon]) (by rwa [omega0_opow_epsilon])
  rwa [omega0_opow_epsilon] at this

theorem add_le_eps {a : O} (hs : s < ε₀) (h : a ≤ ε₀) : s + a ≤ ε₀ := by
  rcases h.eq_or_lt with rfl | h
  · have := add_omega0_opow (a := s) (b := ε₀) (by rwa [omega0_opow_epsilon])
    rw [omega0_opow_epsilon] at this; exact this.le
  · exact (add_eps hs h).le

/-- A piece `β` is closed. -/
theorem no_cross {c x y : O} (hs : s < ε₀) (hc : c < ε₀) (h0 : 0 < x) (h1 : x ≤ P s c) (h2 : P s c < y) : ¬ Rel s x y := fun k => by
  obtain ⟨θ, e, he⟩ := last_exists x h0.ne'
  have hl := add_eps hs hc
  have e1 : ρ s (ω ^ (s + c)) = P s c := by
    have := dec_add (s := s) (l := s + c) (a := 0) (opow_pos _ omega0_pos) (by rw [add_zero]; exact pow_eps hl)
    rwa [add_zero, ρ_zero, add_zero, r_add] at this
  rw [← e1] at h1 h2
  exact absurd (((rel_iff he).1 k).2.trans (closedA (pow_eps hl) he h1)) (not_le.2 h2)

theorem no_cross_pow {a x y : O} (ha : a ≤ ε₀) (h0 : 0 < x) (h1 : x < ω ^ a) (h2 : ω ^ a ≤ y) : ¬ Rel s x y := fun k => by
  obtain ⟨θ, e, he⟩ := last_exists x h0.ne'
  have : x < ε₀ := h1.trans_le ((pow_mono ha).trans (omega0_opow_epsilon 0).le)
  exact absurd (((rel_iff he).1 k).2.trans_lt (closedM he h1 this).2) (not_lt.2 h2)

/-- `β c` is the piece from `y` on, for every `y`. -/
theorem iso_β {c : O} (hs : s < ε₀) (hc : c < ε₀) (y : O) : Nonempty (Iso (β s c) (sub s (Ioc y (y + P s c)))) := by
  have p : (0 : O) < ω ^ (s + c) := opow_pos _ omega0_pos
  have i1 := isoShift (s := s) (S := Ioc 0 (ρ s c)) (ω ^ (s + c)) fun x hx => hx.1.ne'
  rw [image_Ioc] at i1
  have i2 := isoRoot (s := s) (S := Ioc (ω ^ (s + c)) (ω ^ (s + c) + ρ s c)) (ω ^ (s + c)) fun y hy =>
    ⟨hy.1, (rel_iff (zero_add _).symm).2 ⟨hy.1.le, by rw [r_add]; exact hy.2⟩⟩
  have i3 := isoSplit (s := s) (S := Ioo 0 (ω ^ (s + c))) (T := insert (ω ^ (s + c)) (Ioc (ω ^ (s + c)) (ω ^ (s + c) + ρ s c))) (by
    intro x hx y hy
    have : ω ^ (s + c) ≤ y := by rcases hy with rfl | hy; exacts [le_rfl, hy.1.le]
    exact ⟨hx.2.trans_le this, no_cross_pow (add_eps hs hc).le hx.1 hx.2 this⟩)
  have e : Ioo 0 (ω ^ (s + c)) ∪ insert (ω ^ (s + c)) (Ioc (ω ^ (s + c)) (ω ^ (s + c) + ρ s c)) = Ioc 0 (P s c) := by
    ext x; constructor
    · rintro (h | rfl | h)
      exacts [⟨h.1, h.2.le.trans le_self_add⟩, ⟨p, le_self_add⟩, ⟨p.trans h.1, h.2⟩]
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy x (ω ^ (s + c)) with h | h | h
      exacts [.inl ⟨h1, h⟩, .inr (.inl h), .inr (.inr ⟨h, h2⟩)]
  rw [e] at i3
  have i4 := isoShift (s := s) (S := Ioc 0 (P s c)) y fun x hx => hx.1.ne'
  rw [image_Ioc] at i4
  exact ⟨((isoAdd (Iso.refl _) ((isoRt i1).trans i2)).trans i3).trans i4⟩

/-- The end points of the pieces. -/
noncomputable def ys (s : O) (c : ℕ → O) : ℕ → O
  | 0 => 0
  | i + 1 => ys s c i + P s (c i)

/-- **Lemma 2 (1), (2)**: `M a` is the sum of the `β s (c i)`, if the pieces exhaust `ω ^ a`. -/
theorem iso_sum {a : O} (hs : s < ε₀) (ha : a ≤ ε₀) {c : ℕ → O} (hc : ∀ i, c i < a) (cof : ∀ x < ω ^ (s + a), ∃ i, x ≤ ys s c i) :
    Nonempty (Iso (M s a) (gsum (· < ·) fun i => β s (c i))) := by
  have hε : ∀ i, c i < ε₀ := fun i => (hc i).trans_le ha
  have up : Monotone (ys s c) := monotone_nat_of_le_succ fun i => le_self_add
  have lt : ∀ i, ys s c i < ω ^ (s + a) := fun i => by
    induction i with
    | zero => exact opow_pos _ omega0_pos
    | succ i ih =>
      refine add_pow ih ?_
      exact add_pow (pow_lt ((add_lt_add_iff_left s).2 (hc i))) ((ρ_lt' (hε i)).trans_le (pow_mono ((Order.add_one_le_of_lt (hc i)).trans le_add_self)))
  have e : (⋃ i, Ioc (ys s c i) (ys s c i + P s (c i))) = Ioo 0 (ω ^ (s + a)) := by
    classical
    ext x; simp only [mem_iUnion]; constructor
    · rintro ⟨i, h1, h2⟩; exact ⟨bot_le.trans_lt h1, h2.trans_lt (lt (i + 1))⟩
    · rintro ⟨h1, h2⟩
      have ex := cof x h2
      have k := Nat.find_spec ex
      obtain ⟨m, hm⟩ : ∃ m, Nat.find ex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
        rw [h] at k; exact absurd k (not_le.2 h1)
      exact ⟨m, not_le.1 (Nat.find_min ex (by omega)), by rw [hm] at k; exact k⟩
  have i := isoUnion (s := s) (S := fun i => Ioc (ys s c i) (ys s c i + P s (c i))) (by
    intro i j hij x hx y hy
    have h1 : ys s c i + P s (c i) < y := (up hij : ys s c (i + 1) ≤ ys s c j).trans_lt hy.1
    refine ⟨hx.2.trans_lt h1, ?_⟩
    obtain ⟨ξ, rfl⟩ := exists_add_of_le hx.1.le
    obtain ⟨η, rfl⟩ := exists_add_of_le ((le_self_add : ys s c i ≤ _).trans h1.le)
    have ξ0 : ξ ≠ 0 := by rintro rfl; simpa using hx.1
    rw [rel_shift ξ0]
    exact no_cross hs (hε i) (pos_iff_ne_zero.2 ξ0) (le_of_add_le_add_left hx.2) (lt_of_add_lt_add_left h1))
  rw [e] at i
  exact ⟨(Iso.symm i).trans (isoGsum fun k => Iso.symm (iso_β hs (hε k) (ys s c k)).some)⟩

theorem iso_succ {c : O} (hs : s < ε₀) (hc : c < ε₀) : Nonempty (Iso (M s (c + 1)) (om (β s c))) := by
  have le : c + 1 ≤ ε₀ := Order.add_one_le_of_lt hc
  refine iso_sum hs le (c := fun _ => c) (fun _ => lt_add_one c) fun x hx => ?_
  rw [← add_assoc, opow_add, opow_one, lt_mul_iff_of_isSuccLimit isSuccLimit_omega0] at hx
  obtain ⟨d, hd, hx⟩ := hx
  obtain ⟨k, rfl⟩ := lt_omega0.1 hd
  refine ⟨k, hx.le.trans ?_⟩
  clear hx hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact add_le_add ih le_self_add

theorem iso_lim {a : O} (hs : s < ε₀) (ha : a ≤ ε₀) (hl : ∀ c < a, c + 1 < a) (h0 : 0 < a) {c : ℕ → O} (hc : ∀ i, c i < a) (cof : ∀ b < a, ∃ i, b ≤ c i) :
    Nonempty (Iso (M s a) (gsum (· < ·) fun i => β s (c i))) := by
  refine iso_sum hs ha hc fun x hx => ?_
  have lim' : Order.IsSuccLimit a := by
    refine ⟨fun h => ?_, fun b hb => ?_⟩
    · exact h0.not_ge (h bot_le)
    · exact absurd (hl b hb.1) fun h => hb.2 (lt_add_one b) h
  have lim := isSuccLimit_add s lim'
  obtain ⟨b, hb, hx⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lim).1 hx
  obtain ⟨b, hb, hx⟩ : ∃ b' < a, x < ω ^ (s + b') := by
    rcases le_total s b with h | h
    · obtain ⟨b', rfl⟩ := exists_add_of_le h; exact ⟨b', lt_of_add_lt_add_left hb, hx⟩
    · exact ⟨0, h0, by rw [add_zero]; exact hx.trans_le (pow_mono h)⟩
  obtain ⟨i, hi⟩ := cof b hb
  refine ⟨i + 1, hx.le.trans ((pow_mono (add_le_add_right hi s)).trans ?_)⟩
  exact le_self_add.trans le_add_self

/-- **Lemma 2 (3)**: `M c` is an initial piece of `M a`. -/
theorem iso_down {c a : O} (hs : s < ε₀) (h : c ≤ a) (ha : a ≤ ε₀) : Nonempty (Iso (M s a) (add (M s c) (sub s (Ico (ω ^ (s + c)) (ω ^ (s + a)))))) := by
  have i := isoSplit (s := s) (S := Ioo 0 (ω ^ (s + c))) (T := Ico (ω ^ (s + c)) (ω ^ (s + a))) fun x hx y hy =>
    ⟨hx.2.trans_le hy.1, no_cross_pow (add_le_eps hs (h.trans ha)) hx.1 hx.2 hy.1⟩
  rw [Ioo_union_Ico_eq_Ioo (opow_pos _ omega0_pos) (pow_mono (add_le_add_right h s))] at i
  exact ⟨i.symm⟩

/-! ### The types are constant from some place on -/

theorem constant_M (hs : s < ε₀) (n : ℕ) : ∃ c < (ε₀ : O), ∃ p, ∀ a, c < a → a ≤ ε₀ → cl n (M s a) = p := by
  have ε0 : (0 : O) < ε₀ := epsilon_pos 0
  have εs : ∀ c < (ε₀ : O), c + 1 < ε₀ := fun c hc => by
    have h1 : (1 : O) < ω ^ (ε₀ : O) := by simpa using pow_lt ε0
    have := add_pow (c := ε₀) (a := c) (b := 1) (by rwa [omega0_opow_epsilon]) h1
    rwa [omega0_opow_epsilon] at this
  refine RoadFoothillsSteady.steady (w := w n) (w_mul n) ε0 εs (fun a => cl n (M s a)) (fun a => cl n (rt (A s a))) ?_ ?_ ?_
  · intro c hc; exact Iso.cl (iso_succ hs hc).some
  · intro a ha d hd hl
    have h0 : 0 < a := bot_le.trans_lt hd
    -- one type occurs again and again
    obtain ⟨f, hf⟩ : ∃ f : Cl.{1} n, ∀ b < a, ∃ c, b ≤ c ∧ c < a ∧ cl n (β s c) = f := by
      by_contra k
      push Not at k
      choose b hb1 hb2 using k
      cases nonempty_fintype (Cl.{1} n)
      obtain ⟨g, -, hg⟩ := Finset.univ.exists_max_image b ⟨cl n nil, Finset.mem_univ _⟩
      exact hb2 (cl n (β s (b g))) (b g) (hg _ (Finset.mem_univ _)) (hb1 g) rfl
    obtain ⟨g, g1, g2⟩ := seq ha h0
    choose c c1 c2 c3 using fun i => hf (max d (g i)) (max_lt hd (g1 i))
    obtain ⟨i⟩ := iso_lim hs ha hl h0 c2 fun b hb => by
      obtain ⟨i, hi⟩ := g2 b hb; exact ⟨i, hi.trans ((le_max_right _ _).trans (c1 i))⟩
    refine ⟨c 0, (le_max_left _ _).trans (c1 0), c2 0, ?_⟩
    refine (Iso.cl i).trans ?_
    exact cl_eq.2 (same_gsum (fun i => lt_irrefl i) fun j => cl_eq.1 ((c3 j).trans (c3 0).symm))
  · intro c a h ha; exact ⟨cl n (sub s (Ico (ω ^ (s + c)) (ω ^ (s + a)))), Iso.cl (iso_down hs h ha.le).some⟩

/-- `(ω ^ (s + a), <, R)`. -/
noncomputable def full (R : O → O → Prop) (s a : O) : Str.{1} := ⟨Iio (ω ^ (s + a)), fun x y => x.1 < y.1, fun x y => R x.1 y.1⟩

theorem iso_full {R : O → O → Prop} (hs : s < ε₀) (h : Res (fun x : O => x % ω ^ s) R) {a : O} (ha : a ≤ ε₀) : Nonempty (Iso (full R s a) (add (sub s {0}) (M s a))) := by
  have p : (0 : O) < ω ^ (s + a) := opow_pos _ omega0_pos
  have i := isoSplit (s := s) (S := {0}) (T := Ioo 0 (ω ^ (s + a))) (by rintro x rfl y hy; exact ⟨hy.1, not_rel_zero hy.1.ne'⟩)
  have e : ({0} ∪ Ioo 0 (ω ^ (s + a)) : Set O) = Iio (ω ^ (s + a)) := by
    ext x; constructor
    · rintro (rfl | h); exacts [p, h.2]
    · intro h; rcases eq_or_ne x 0 with h' | h'; exacts [.inl h', .inr ⟨pos_iff_ne_zero.2 h', h⟩]
  rw [e] at i
  have j : Iso (full R s a) (sub s (Iio (ω ^ (s + a)))) := ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun x y =>
    rule h ((y.2 : y.1 < ω ^ (s + a)).trans_le ((pow_mono (add_le_eps hs ha)).trans (omega0_opow_epsilon 0).le))⟩
  exact ⟨j.trans i.symm⟩

variable {R : O → O → Prop}

/-- **For each depth the type of `(ω ^ (s + a), <, ≤₁)` is the same for all large `a ≤ ε₀`.** -/
theorem constant (hs : s < ε₀) (h : Res (fun x : O => x % ω ^ s) R) (n : ℕ) : ∃ c < (ε₀ : O), ∀ a, c < a → a ≤ ε₀ → Same n (full R s a) (full R s ε₀) := by
  obtain ⟨c, hc, p, hp⟩ := constant_M hs n
  refine ⟨c, hc, fun a h1 h2 => cl_eq.1 ?_⟩
  rw [Iso.cl (iso_full hs h h2).some, Iso.cl (iso_full hs h le_rfl).some, cl_add, cl_add, hp a h1 h2, hp ε₀ hc le_rfl]

open FirstOrder in
/-- **Each first-order sentence in `<` and `≤₁` has the same truth value in `(ω ^ (s + a), <, ≤₁)` for all large `a ≤ ε₀`.** -/
theorem sentences (hs : s < ε₀) (h : Res (fun x : O => x % ω ^ s) R) (φ : L2.Sentence) :
    ∃ c < (ε₀ : O), ∀ a, c < a → a ≤ ε₀ → ((full R s a).C ⊨ φ ↔ (full R s ε₀).C ⊨ φ) := by
  obtain ⟨c, hc, hp⟩ := constant hs h (depth φ)
  exact ⟨c, hc, fun a h1 h2 => sentence_iff (hp a h1 h2) φ le_rfl⟩

/-- The case of the note: colours modulo `ω ^ ω`, and `(ε₀, <, ≤₁)` at the end. -/
theorem sentences_omega (h : Res (fun x : O => x % ω ^ (ω : O)) R) (φ : L2.Sentence) :
    ∃ c < (ε₀ : O), ∀ a, c < a → a ≤ ε₀ → ((full R ω a).C ⊨ φ ↔ (full R ω ε₀).C ⊨ φ) :=
  sentences (omega0_lt_epsilon 0) h φ

/-- `ω ^ (s + ε₀) = ε₀`. -/
theorem top (hs : s < ε₀) : ω ^ (s + ε₀ : O) = ε₀ := by
  have := add_omega0_opow (a := s) (b := ε₀) (by rwa [omega0_opow_epsilon])
  rw [omega0_opow_epsilon] at this; rw [this, omega0_opow_epsilon]

#print axioms iso_lim
#print axioms sentences_omega
end LogicUnity.CrossRepo.RoadFoothillsTowerMod
