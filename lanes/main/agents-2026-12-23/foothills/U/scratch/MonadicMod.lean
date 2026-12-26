import LogicUnity.CrossRepo.RoadFoothillsTowerMod
import LogicUnity.CrossRepo.RoadFoothillsMonadic

/-!
# The finite check over the order with the colours "remainder modulo `ω ^ s`", also with quantifiers over sets

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled patterns, or on the systems E and I.

`≤₁` is taken over the order with the colours `x % ω ^ s`, `s < ε₀`. `Q` is a relation that is `≤₁` for different points, and on the diagonal either `True`
(the colours are forgotten) or "`ω ^ s` divides `x`" (`mark s`: the colour `0` is kept). `Mark s Q` says what is needed of it.

* `iso_succ`, `iso_lim`, `iso_down`, `iso_A`: the recursion for both.
* `constant_M`, `cert_iff`, `exists_cert`: as in `RoadFoothillsFamily`, for every `Cong`. The data at `c` are now the types of `A x` for `x < ω ^ (s + c)`.
* `certificate`: **for each depth `n` a finite check at some step `c` of the tower `0, 1, ω, ω ^ ω, …` succeeds, and then each monadic sentence of depth
  `≤ n` in `<` and `≤₁` is true in `(ε₀, <, ≤₁)` iff it is true in `(ω ^ (s + c), <, ≤₁)`.** `certificate_mark`: the same with the colour `0` kept.

Not in Lean: that the operations on types and the finite data can be computed; colours other than `0` as part of the language.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsMonadicMod
open Ordinal hiding add
open Set RoadFoothillBase RoadFoothillsRuleMod RoadFoothillsTypes RoadFoothillsFamily
open RoadFoothillsRule (O lt_pow pow_eps add_pow pow_mono pow_lt below_add last_unique last_exists last_lt)
open RoadFoothillsTower (image_Ioc seq)
open RoadFoothillsTowerMod (P ys add_eps add_le_eps no_cross no_cross_pow top)
open RoadFoothillsCertificate (succ_eps tower tower_succ tower_lt tower_mono upto)
open RoadFoothillsMonadic (MF Holds dep monadic holds_iff)

variable {s : O} {Q : O → O → Prop}

/-- `Q` is `≤₁` for different points; on the diagonal it is a mark that does not change behind another point, and that the points `ω ^ (s + c)` have. -/
structure Mark (s : O) (Q : O → O → Prop) : Prop where
  off : ∀ {x y}, x ≠ y → (Q x y ↔ Rel s x y)
  diag : ∀ {y x}, x ≠ 0 → (Q (y + x) (y + x) ↔ Q x x)
  root : ∀ c, Q (ω ^ (s + c)) (ω ^ (s + c))

theorem Mark.not_gt (H : Mark s Q) {x y : O} (h : x < y) : ¬ Q y x := fun r => absurd ((H.off h.ne').1 r).le (not_le.2 h)
theorem Mark.not (H : Mark s Q) {x y : O} (h : x < y ∧ ¬ Rel s x y) : ¬ Q x y := fun r => h.2 ((H.off h.1.ne).1 r)
theorem Mark.yes (H : Mark s Q) {x y : O} (h : x < y ∧ Rel s x y) : Q x y := (H.off h.1.ne).2 h.2
theorem Mark.shift (H : Mark s Q) {y x x' : O} (h : x ≠ 0) : Q (y + x) (y + x') ↔ Q x x' := by
  rcases eq_or_ne x x' with rfl | k
  · exact H.diag h
  · rw [H.off k, H.off fun e => k (add_left_cancel e)]; exact rel_shift h

/-- The colours are forgotten. -/
theorem mark_rel (s : O) : Mark s (Rel s) := ⟨fun _ => Iff.rfl, fun h => rel_shift h, fun _ => .inl rfl⟩

/-- `≤₁` for different points, "colour `0`" on the diagonal. -/
def mark (s : O) (R : O → O → Prop) (x y : O) : Prop := (x ≠ y ∧ R x y) ∨ (x = y ∧ ω ^ s ∣ x)

theorem mark_mark (s : O) : Mark s (mark s (Rel s)) where
  off h := ⟨fun k => k.elim (·.2) fun k => absurd k.1 h, fun k => .inl ⟨h, k⟩⟩
  root c := .inr ⟨rfl, opow_dvd_opow _ le_self_add⟩
  diag {y x} h := by
    have e : ω ^ s ∣ y + x ↔ ω ^ s ∣ x := by
      rcases lt_or_ge x (ω ^ s) with k | k
      · have n1 : ¬ ω ^ s ∣ x := fun d => (le_of_dvd h d).not_gt k
        refine ⟨fun d => ?_, fun d => absurd d n1⟩
        have p : (0 : O) < ω ^ s := opow_pos _ omega0_pos
        have e1 : y + x = ω ^ s * (y / ω ^ s) + (y % ω ^ s + x) := by rw [← add_assoc, div_add_mod]
        have e2 : (y + x) % ω ^ s = y % ω ^ s + x := by
          rw [e1, mul_add_mod_self, mod_eq_of_lt (add_pow (mod_lt _ p.ne') k)]
        have := (dvd_iff_mod_eq_zero).1 d
        rw [e2] at this
        exact absurd (le_bot_iff.1 ((le_add_self : x ≤ y % ω ^ s + x).trans this.le)) h
      · obtain ⟨z, rfl⟩ := exists_add_of_le k
        have e1 : y + (ω ^ s + z) = ω ^ s * (y / ω ^ s) + (ω ^ s + z) := by
          conv_lhs => rw [← div_add_mod y (ω ^ s), add_assoc, ← add_assoc (y % ω ^ s), add_omega0_opow (mod_lt _ (opow_pos _ omega0_pos).ne')]
        rw [e1, Ordinal.dvd_add_iff (dvd_mul_right _ _)]
    simp only [mark, ne_eq, not_true_eq_false, false_and, true_and, false_or, e]

/-- The structure on a set of ordinals. -/
def sub (Q : O → O → Prop) (t : Set O) : Str.{1} := ⟨t, fun x y => x.1 < y.1, fun x y => Q x.1 y.1⟩

/-! ### Pieces of the ordinals -/

noncomputable def isoSplit (H : Mark s Q) {S T : Set O} (h : ∀ x ∈ S, ∀ y ∈ T, x < y ∧ ¬ Rel s x y) : Iso (add (sub Q S) (sub Q T)) (sub Q (S ∪ T)) :=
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
      · simp [add, sub, H.not (h x hx y hy)]
      · simp [add, sub, H.not_gt (h y hy x hx).1]
      · simp [add, sub])

/-- **Lemma 1**: moving a set of points `> 0` behind `y` changes nothing. -/
noncomputable def isoShift (H : Mark s Q) {S : Set O} (y : O) (h : ∀ x ∈ S, x ≠ 0) : Iso (sub Q S) (sub Q ((y + ·) '' S)) :=
  Iso.ofBij (fun x => ⟨y + x.1, x.1, x.2, rfl⟩)
    ⟨fun x x' e => Subtype.ext (add_left_cancel (congrArg Subtype.val e : y + x.1 = y + x'.1)), by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
    (fun x x' => (add_lt_add_iff_left y).symm) (fun x x' => (H.shift (h x.1 x.2)).symm)

noncomputable def isoRoot (H : Mark s Q) {S : Set O} (x : O) (q : Q x x) (h : ∀ y ∈ S, x < y ∧ Rel s x y) : Iso (rt (sub Q S)) (sub Q (insert x S)) :=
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
      · simp [rt, sub, q]
      · simp [rt, sub, H.yes (h z hz)]
      · simp [rt, sub, H.not_gt (h y hy).1]
      · simp [rt, sub])

noncomputable def isoUnion (H : Mark s Q) {S : ℕ → Set O} (h : ∀ i j, i < j → ∀ x ∈ S i, ∀ y ∈ S j, x < y ∧ ¬ Rel s x y) :
    Iso (gsum (· < ·) fun i => sub Q (S i)) (sub Q (⋃ i, S i)) :=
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
      · simp [gsum, sub, k.ne, H.not (h i j k x hx y hy)]
      · simp [gsum, sub]
      · simp [gsum, sub, k.ne', H.not_gt (h j i k y hy x hx).1])

/-! ### The building plan -/

noncomputable def M (s : O) (Q : O → O → Prop) (a : O) : Str.{1} := sub Q (Ioo 0 (ω ^ (s + a)))
noncomputable def A (s : O) (Q : O → O → Prop) (a : O) : Str.{1} := sub Q (Ioc 0 (ρ s a))
/-- The points up to `ω ^ (s + c)`, then this point and its reach. -/
noncomputable def β (s : O) (Q : O → O → Prop) (c : O) : Str.{1} := add (M s Q c) (rt (A s Q c))

/-- `β c` is the piece from `y` on, for every `y`. -/
theorem iso_β {c : O} (H : Mark s Q) (hs : s < ε₀) (hc : c < ε₀) (y : O) : Nonempty (Iso (β s Q c) (sub Q (Ioc y (y + P s c)))) := by
  have p : (0 : O) < ω ^ (s + c) := opow_pos _ omega0_pos
  have i1 := isoShift H (S := Ioc 0 (ρ s c)) (ω ^ (s + c)) fun x hx => hx.1.ne'
  rw [image_Ioc] at i1
  have i2 := isoRoot H (S := Ioc (ω ^ (s + c)) (ω ^ (s + c) + ρ s c)) (ω ^ (s + c)) (H.root c) fun y hy =>
    ⟨hy.1, (rel_iff (zero_add _).symm).2 ⟨hy.1.le, by rw [r_add]; exact hy.2⟩⟩
  have i3 := isoSplit H (S := Ioo 0 (ω ^ (s + c))) (T := insert (ω ^ (s + c)) (Ioc (ω ^ (s + c)) (ω ^ (s + c) + ρ s c))) (by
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
  have i4 := isoShift H (S := Ioc 0 (P s c)) y fun x hx => hx.1.ne'
  rw [image_Ioc] at i4
  exact ⟨((isoAdd (Iso.refl _) ((isoRt i1).trans i2)).trans i3).trans i4⟩

/-- **Lemma 2 (1), (2)**: `M a` is the sum of the `β s (c i)`, if the pieces exhaust `ω ^ a`. -/
theorem iso_sum {a : O} (H : Mark s Q) (hs : s < ε₀) (ha : a ≤ ε₀) {c : ℕ → O} (hc : ∀ i, c i < a) (cof : ∀ x < ω ^ (s + a), ∃ i, x ≤ ys s c i) :
    Nonempty (Iso (M s Q a) (gsum (· < ·) fun i => β s Q (c i))) := by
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
  have i := isoUnion H (S := fun i => Ioc (ys s c i) (ys s c i + P s (c i))) (by
    intro i j hij x hx y hy
    have h1 : ys s c i + P s (c i) < y := (up hij : ys s c (i + 1) ≤ ys s c j).trans_lt hy.1
    refine ⟨hx.2.trans_lt h1, ?_⟩
    obtain ⟨ξ, rfl⟩ := exists_add_of_le hx.1.le
    obtain ⟨η, rfl⟩ := exists_add_of_le ((le_self_add : ys s c i ≤ _).trans h1.le)
    have ξ0 : ξ ≠ 0 := by rintro rfl; simpa using hx.1
    rw [rel_shift ξ0]
    exact no_cross hs (hε i) (pos_iff_ne_zero.2 ξ0) (le_of_add_le_add_left hx.2) (lt_of_add_lt_add_left h1))
  rw [e] at i
  exact ⟨(Iso.symm i).trans (isoGsum fun k => Iso.symm (iso_β H hs (hε k) (ys s c k)).some)⟩

theorem iso_succ {c : O} (H : Mark s Q) (hs : s < ε₀) (hc : c < ε₀) : Nonempty (Iso (M s Q (c + 1)) (om (β s Q c))) := by
  have le : c + 1 ≤ ε₀ := Order.add_one_le_of_lt hc
  refine iso_sum H hs le (c := fun _ => c) (fun _ => lt_add_one c) fun x hx => ?_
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

theorem iso_lim {a : O} (H : Mark s Q) (hs : s < ε₀) (ha : a ≤ ε₀) (hl : ∀ c < a, c + 1 < a) (h0 : 0 < a) {c : ℕ → O} (hc : ∀ i, c i < a) (cof : ∀ b < a, ∃ i, b ≤ c i) :
    Nonempty (Iso (M s Q a) (gsum (· < ·) fun i => β s Q (c i))) := by
  refine iso_sum H hs ha hc fun x hx => ?_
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
theorem iso_down {c a : O} (H : Mark s Q) (hs : s < ε₀) (h : c ≤ a) (ha : a ≤ ε₀) : Nonempty (Iso (M s Q a) (add (M s Q c) (sub Q (Ico (ω ^ (s + c)) (ω ^ (s + a)))))) := by
  have i := isoSplit H (S := Ioo 0 (ω ^ (s + c))) (T := Ico (ω ^ (s + c)) (ω ^ (s + a))) fun x hx y hy =>
    ⟨hx.2.trans_le hy.1, no_cross_pow (add_le_eps hs (h.trans ha)) hx.1 hx.2 hy.1⟩
  rw [Ioo_union_Ico_eq_Ioo (opow_pos _ omega0_pos) (pow_mono (add_le_add_right h s))] at i
  exact ⟨i.symm⟩

/-- **Lemma 2 (4)**: the reach is a sum of the same pieces, along the normal form. -/
theorem iso_A (H : Mark s Q) (hs : s < ε₀) {l a : O} (h : a < ω ^ (s + l + 1)) (hε : ω ^ (s + l) + a < ε₀) :
    Nonempty (Iso (A s Q (ω ^ (s + l) + a)) (add (β s Q l) (A s Q a))) := by
  have lε : ω ^ (s + l) < ε₀ := le_self_add.trans_lt hε
  have l1 : l < ε₀ := (le_add_self.trans (right_le_opow (s + l) one_lt_omega0)).trans_lt lε
  have i1 := isoShift H (S := Ioc 0 (ρ s a)) (P s l) fun x hx => hx.1.ne'
  rw [image_Ioc] at i1
  have i2 := isoSplit H (S := Ioc 0 (P s l)) (T := Ioc (P s l) (P s l + ρ s a)) fun x hx y hy =>
    ⟨hx.2.trans_lt hy.1, no_cross hs l1 hx.1 hx.2 hy.1⟩
  rw [Ioc_union_Ioc_eq_Ioc (a := (0 : O)) bot_le le_self_add] at i2
  have i3 := (iso_β H hs l1 0).some
  rw [zero_add] at i3
  have e : A s Q (ω ^ (s + l) + a) = sub Q (Ioc 0 (P s l + ρ s a)) := by rw [A, dec_add h hε, r_add]; rfl
  rw [e]
  exact ⟨((isoAdd i3 i1).trans i2).symm⟩

/-! ### The check, for every `Cong` -/

section
variable (K : Cong)

/-- The class of `M a`, the points strictly between `0` and `ω ^ (s + a)`. -/
noncomputable def m (s : O) (Q : O → O → Prop) (a : O) : K.T := K.cl (M s Q a)
/-- The class of `A x`, the reach of a point `θ + ω ^ (s + x)`. -/
noncomputable def t (s : O) (Q : O → O → Prop) (x : O) : K.T := K.cl (A s Q x)

/-- The check at `c`, with the data `m c`, the `t x` for `x < ω ^ (s + c)`, and those with `c ≤ x < ω ^ (s + c)`. -/
def Cert (s : O) (Q : O → O → Prop) (c : O) : Prop := K.Check (m K s Q c) (t K s Q '' Iio (ω ^ (s + c))) (t K s Q '' Ico c (ω ^ (s + c)))

variable {K} (J : Mark s Q) (hs : s < ε₀)
include J hs

theorem m_succ {c : O} (hc : c < ε₀) : m K s Q (c + 1) = K.w (m K s Q c * K.R (t K s Q c)) := K.isoCl (iso_succ J hs hc).some

theorem t_add {l a : O} (h : a < ω ^ (s + l + 1)) (hε : ω ^ (s + l) + a < ε₀) : t K s Q (ω ^ (s + l) + a) = m K s Q l * K.R (t K s Q l) * t K s Q a :=
  K.isoCl (iso_A J hs h hε).some

theorem m_lim {a d : O} (ha : a ≤ ε₀) (hd : d < a) (hl : ∀ c < a, c + 1 < a) :
    ∃ c, d ≤ c ∧ c < a ∧ m K s Q a = K.w (m K s Q c * K.R (t K s Q c)) := by
  have h0 : 0 < a := bot_le.trans_lt hd
  obtain ⟨f, hf⟩ : ∃ f : K.T, ∀ b < a, ∃ c, b ≤ c ∧ c < a ∧ K.cl (β s Q c) = f := by
    by_contra k
    push Not at k
    choose b hb1 hb2 using k
    cases nonempty_fintype (K.T)
    obtain ⟨g, -, hg⟩ := Finset.univ.exists_max_image b ⟨K.cl nil, Finset.mem_univ _⟩
    exact hb2 (K.cl (β s Q (b g))) (b g) (hg _ (Finset.mem_univ _)) (hb1 g) rfl
  obtain ⟨g, g1, g2⟩ := seq ha h0
  choose c c1 c2 c3 using fun i => hf (max d (g i)) (max_lt hd (g1 i))
  obtain ⟨i⟩ := iso_lim J hs ha hl h0 c2 fun b hb => by
    obtain ⟨i, hi⟩ := g2 b hb; exact ⟨i, hi.trans ((le_max_right _ _).trans (c1 i))⟩
  refine ⟨c 0, (le_max_left _ _).trans (c1 0), c2 0, (K.isoCl i).trans ?_⟩
  exact Cong.cl_eq.2 (K.sum' (G := fun _ => β s Q (c 0)) fun j => Cong.cl_eq.1 ((c3 j).trans (c3 0).symm))

/-- From some place on the class of `M a` does not change. -/
theorem constant_M : ∃ c < (ε₀ : O), ∃ p, ∀ a, c < a → a ≤ ε₀ → m K s Q a = p :=
  RoadFoothillsSteady.steady (w := K.w) K.w_mul (epsilon_pos 0) (fun _ => succ_eps) (m K s Q) (fun a => K.R (t K s Q a)) (fun _ hc => m_succ J hs hc)
    (fun _ ha _ hd hl => m_lim J hs ha hd hl) (fun c a h ha => ⟨K.cl (sub Q (Ico (ω ^ (s + c)) (ω ^ (s + a)))), K.isoCl (iso_down J hs h ha.le).some⟩)

theorem sound {c : O} (C : Cert K s Q c) (x : O) (cx : c ≤ x) :
    (x ≤ ε₀ → m K s Q x = m K s Q c) ∧ (x < ε₀ → K.Clo (m K s Q c) (t K s Q '' Iio (ω ^ (s + c))) (t K s Q '' Ico c (ω ^ (s + c))) (t K s Q x)) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases cx.eq_or_lt with rfl | cx'
      · rfl
      have step : ∀ d, c ≤ d → d < x → K.w (m K s Q d * K.R (t K s Q d)) = m K s Q c := fun d h1 h2 => by
        have := ih d h2 h1
        rw [this.1 (h2.le.trans hx)]; exact C _ (this.2 (h2.trans_le hx))
      by_cases hl : ∀ d < x, d + 1 < x
      · obtain ⟨d, d1, d2, d3⟩ := m_lim (K := K) J hs hx cx' hl
        rw [d3]; exact step d d1 d2
      · push Not at hl
        obtain ⟨d, d1, d2⟩ := hl
        have e : x = d + 1 := le_antisymm d2 (Order.add_one_le_of_lt d1)
        subst e
        rw [m_succ J hs (d1.trans_le hx)]; exact step d (Order.lt_add_one_iff.1 cx') d1
    · rcases lt_or_ge x (ω ^ (s + c)) with h | h
      · exact .base ⟨x, ⟨cx, h⟩, rfl⟩
      have x0 : x ≠ 0 := ((opow_pos _ omega0_pos).trans_le h).ne'
      obtain ⟨l, a, l1, l2, e, h1, hl⟩ := RoadFoothillsCertificate.split hx x0
      have sl : s + c ≤ l := by rw [← hl]; exact (opow_le_iff_le_log one_lt_omega0 x0).1 h
      obtain ⟨i, rfl⟩ := exists_add_of_le (le_self_add.trans sl)
      have ci : c ≤ i := le_of_add_le_add_left sl
      have i1 : i < x := (le_add_self : i ≤ s + i).trans_lt l1
      have e1 : t K s Q x = m K s Q c * K.R (t K s Q i) * t K s Q a := by
        conv_lhs => rw [e]
        rw [t_add J hs h1 (by rwa [← e]), (ih i i1 ci).1 (i1.trans hx).le]
      rw [e1]
      rcases lt_or_ge a c with k | k
      · exact .old ((ih i i1 ci).2 (i1.trans hx)) ⟨a, k.trans_le ((le_add_self : c ≤ s + c).trans (right_le_opow _ one_lt_omega0)), rfl⟩
      · exact .new ((ih i i1 ci).2 (i1.trans hx)) ((ih a l2 k).2 (l2.trans hx))

theorem complete_aux {c : O} (hc : c < ε₀) (H : ∀ a, c ≤ a → a ≤ ε₀ → m K s Q a = m K s Q c) {y : K.T}
    (h : K.Clo (m K s Q c) (t K s Q '' Iio (ω ^ (s + c))) (t K s Q '' Ico c (ω ^ (s + c))) y) : ∃ x, c ≤ x ∧ x < ε₀ ∧ t K s Q x = y := by
  have key : ∀ δ, c ≤ δ → δ < ε₀ → ∀ ε < (ε₀ : O), ∃ x, c ≤ x ∧ x < ε₀ ∧ t K s Q x = m K s Q c * K.R (t K s Q δ) * t K s Q ε := by
    intro δ h1 h2 ε h3
    have h2' := add_eps hs h2
    rcases lt_or_ge ε (ω ^ (s + δ + 1)) with k | k
    · have lt : ω ^ (s + δ) + ε < ε₀ := by
        have := add_pow (c := ε₀) (a := ω ^ (s + δ)) (b := ε) (pow_lt h2') (by rwa [omega0_opow_epsilon])
        rwa [omega0_opow_epsilon] at this
      refine ⟨ω ^ (s + δ) + ε, h1.trans ((le_add_self : δ ≤ s + δ).trans ((right_le_opow _ one_lt_omega0).trans le_self_add)), lt, ?_⟩
      rw [t_add J hs k lt, H δ h1 h2.le]
    · have x0 : ε ≠ 0 := ((opow_pos _ omega0_pos).trans_le k).ne'
      obtain ⟨l, a, l1, -, e, h4, hl⟩ := RoadFoothillsCertificate.split h3 x0
      have dl : s + δ + 1 ≤ l := by rw [← hl]; exact (opow_le_iff_le_log one_lt_omega0 x0).1 k
      have dl' : s + δ ≤ l := le_self_add.trans dl
      obtain ⟨i, rfl⟩ := exists_add_of_le (le_self_add.trans dl')
      have ci : c ≤ i := h1.trans (le_of_add_le_add_left dl')
      have i1 : i < ε := (le_add_self : i ≤ s + i).trans_lt l1
      refine ⟨ε, ci.trans i1.le, h3, ?_⟩
      have e1 : t K s Q ε = m K s Q c * (K.R (t K s Q i) * t K s Q a) := by
        conv_lhs => rw [e]
        rw [t_add J hs h4 (by rwa [← e]), H i ci (i1.trans h3).le, mul_assoc]
      have e2 : m K s Q c = K.w (m K s Q c * K.R (t K s Q δ)) := by
        have := m_succ (K := K) J hs h2
        rwa [H (δ + 1) (h1.trans le_self_add) (succ_eps h2).le, H δ h1 h2.le] at this
      have e3 : m K s Q c * K.R (t K s Q δ) * m K s Q c = m K s Q c := by
        have := K.w_mul (m K s Q c * K.R (t K s Q δ)) 1
        rw [mul_one, one_mul, ← e2] at this
        exact this.symm
      rw [e1, ← mul_assoc (m K s Q c * K.R (t K s Q δ)), e3]
  have low : ω ^ (s + c) < ε₀ := pow_eps (add_eps hs hc)
  induction h with
  | base h => obtain ⟨x, hx, rfl⟩ := h; exact ⟨x, hx.1, lt_trans hx.2 low, rfl⟩
  | old _ k ih =>
    obtain ⟨δ, h1, h2, rfl⟩ := ih; obtain ⟨ε, h3, rfl⟩ := k
    exact key δ h1 h2 ε (lt_trans h3 low)
  | new _ _ ih1 ih2 =>
    obtain ⟨δ, h1, h2, rfl⟩ := ih1; obtain ⟨ε, -, h3, rfl⟩ := ih2
    exact key δ h1 h2 ε h3

/-- **The check succeeds at `c` exactly if nothing changes after `c`.** -/
theorem cert_iff {c : O} (hc : c < ε₀) : Cert K s Q c ↔ ∀ a, c ≤ a → a ≤ ε₀ → m K s Q a = m K s Q c := by
  refine ⟨fun C a h1 h2 => (sound J hs C a h1).1 h2, fun H y hy => ?_⟩
  obtain ⟨x, h1, h2, rfl⟩ := complete_aux J hs hc H hy
  have := m_succ (K := K) J hs h2
  rwa [H (x + 1) (h1.trans le_self_add) (succ_eps h2).le, H x h1 h2.le, eq_comm] at this

/-- **The check succeeds from some step of the tower on.** -/
theorem exists_cert : ∃ k, ∀ j, k ≤ j → Cert K s Q (tower j) := by
  obtain ⟨c, hc, p, hp⟩ := constant_M (K := K) J hs
  obtain ⟨k, hk⟩ := lt_epsilon_zero.1 hc
  refine ⟨k, fun j hj => (cert_iff J hs (tower_lt j)).2 fun a h1 h2 => ?_⟩
  have h3 : c < tower j := lt_of_lt_of_le hk (tower_mono hj)
  exact (hp a (h3.trans_le h1) h2).trans (hp _ h3 (tower_lt j).le).symm

omit hs in
theorem iso_upto (a : O) : Nonempty (Iso (upto Q (ω ^ (s + a))) (add (sub Q {0}) (M s Q a))) := by
  have p : (0 : O) < ω ^ (s + a) := opow_pos _ omega0_pos
  have i := isoSplit J (S := {0}) (T := Ioo 0 (ω ^ (s + a))) (by rintro x rfl y hy; exact ⟨hy.1, not_rel_zero hy.1.ne'⟩)
  have e : ({0} ∪ Ioo 0 (ω ^ (s + a)) : Set O) = Iio (ω ^ (s + a)) := by
    ext x; constructor
    · rintro (rfl | h); exacts [p, h.2]
    · intro h; rcases eq_or_ne x 0 with h' | h'; exacts [.inl h', .inr ⟨pos_iff_ne_zero.2 h', h⟩]
  rw [e] at i
  exact ⟨i.symm⟩

/-- After a successful check at `c` all `(ω ^ (s + a), <, Q)` with `c ≤ a ≤ ε₀` are equivalent to `(ε₀, <, Q)`. -/
theorem same_of_cert {c : O} (hc : c < ε₀) (C : Cert K s Q c) {a : O} (h1 : c ≤ a) (h2 : a ≤ ε₀) : K.E.r (upto Q (ω ^ (s + a))) (upto Q ε₀) := by
  have k : ∀ b, c ≤ b → b ≤ ε₀ → K.cl (upto Q (ω ^ (s + b))) = K.cl (sub Q {0}) * m K s Q c := fun b h3 h4 => by
    rw [← (cert_iff J hs hc).1 C b h3 h4]; exact K.isoCl (iso_upto J b).some
  have e := (k a h1 h2).trans (k ε₀ hc.le le_rfl).symm
  rw [top hs] at e
  exact Cong.cl_eq.1 e
end

/-! ### Sentences with quantifiers over sets -/

/-- Relations that agree below `e` give the same structure. -/
theorem holds_congr {Q Q' : O → O → Prop} {e : O} (h : ∀ x y, y < e → (Q x y ↔ Q' x y)) (φ : MF 0) : Holds (upto Q e) φ ↔ Holds (upto Q' e) φ := by
  have i : Iso (upto Q e) (upto Q' e) := ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun x y => h x.1 y.1 y.2⟩
  exact holds_iff ((monadic (dep φ)).iso' i) φ le_rfl

variable {R : O → O → Prop}

theorem certificate_aux (J : Mark s Q) (hs : s < ε₀) {Q' : O → O → Prop} (h : ∀ x y, y < (ε₀ : O) → (Q' x y ↔ Q x y)) (n : ℕ) :
    (∃ k, Cert (monadic n) s Q (tower k)) ∧ ∀ k, Cert (monadic n) s Q (tower k) → ∀ φ : MF 0, dep φ ≤ n →
      ∀ a, tower k ≤ a → a ≤ ε₀ → (Holds (upto Q' ε₀) φ ↔ Holds (upto Q' (ω ^ (s + a))) φ) := by
  refine ⟨(exists_cert J hs).imp fun k hk => hk k le_rfl, fun k C φ hφ a h1 h2 => ?_⟩
  have le : ω ^ (s + a) ≤ ε₀ := (pow_mono (add_le_eps hs h2)).trans (omega0_opow_epsilon 0).le
  rw [holds_congr h φ, holds_congr (fun _ _ hy => h _ _ (hy.trans_le le)) φ]
  exact (holds_iff (same_of_cert J hs (tower_lt k) C h1 h2) φ hφ).symm

/-- **The finite check for `≤₁` over the order with the colours modulo `ω ^ s`; the colours are then forgotten.** For each depth `n` the check succeeds at some
step `c = tower k` of the tower `0, 1, ω, ω ^ ω, …`; and wherever it succeeds, each sentence in `<` and `≤₁` with quantifiers over points and sets, of depth
at most `n`, is true in `(ε₀, <, ≤₁)` iff it is true in `(ω ^ (s + a), <, ≤₁)`, for each `a` with `c ≤ a ≤ ε₀`. -/
theorem certificate (hs : s < ε₀) (h : Res (fun x : O => x % ω ^ s) R) (n : ℕ) :
    (∃ k, Cert (monadic n) s (Rel s) (tower k)) ∧ ∀ k, Cert (monadic n) s (Rel s) (tower k) → ∀ φ : MF 0, dep φ ≤ n →
      ∀ a, tower k ≤ a → a ≤ ε₀ → (Holds (upto R ε₀) φ ↔ Holds (upto R (ω ^ (s + a))) φ) :=
  certificate_aux (mark_rel s) hs (fun _ _ hy => rule h hy) n

/-- The same with the colour `0` in the language: `mark s R` is `≤₁` for different points, and `x` is related to itself iff `ω ^ s` divides `x`. -/
theorem certificate_mark (hs : s < ε₀) (h : Res (fun x : O => x % ω ^ s) R) (n : ℕ) :
    (∃ k, Cert (monadic n) s (mark s (Rel s)) (tower k)) ∧ ∀ k, Cert (monadic n) s (mark s (Rel s)) (tower k) → ∀ φ : MF 0, dep φ ≤ n →
      ∀ a, tower k ≤ a → a ≤ ε₀ → (Holds (upto (mark s R) ε₀) φ ↔ Holds (upto (mark s R) (ω ^ (s + a))) φ) :=
  certificate_aux (mark_mark s) hs (fun _ _ hy => or_congr (and_congr_right fun _ => rule h hy) Iff.rfl) n

/-- **Each monadic sentence in `<` and `≤₁` has the same truth value in `(ω ^ (s + a), <, ≤₁)` for all large `a ≤ ε₀`.** -/
theorem sentences (hs : s < ε₀) (h : Res (fun x : O => x % ω ^ s) R) (φ : MF 0) :
    ∃ c < (ε₀ : O), ∀ a, c ≤ a → a ≤ ε₀ → (Holds (upto R (ω ^ (s + a))) φ ↔ Holds (upto R ε₀) φ) := by
  obtain ⟨⟨k, hk⟩, H⟩ := certificate hs h (dep φ)
  exact ⟨tower k, tower_lt k, fun a h1 h2 => (H k hk φ le_rfl a h1 h2).symm⟩

/-- What the relation of `certificate_mark` says about points. -/
theorem mark_iff {x y : O} : (x ≠ y → (mark s R x y ↔ R x y)) ∧ (mark s R x x ↔ x % ω ^ s = 0) := by
  refine ⟨fun h => ⟨fun k => k.elim (·.2) fun k => absurd k.1 h, fun k => .inl ⟨h, k⟩⟩, ?_⟩
  rw [← dvd_iff_mod_eq_zero]; simp [mark]

#print axioms certificate
#print axioms certificate_mark
#print axioms cert_iff
end LogicUnity.CrossRepo.RoadFoothillsMonadicMod
