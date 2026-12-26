import LogicUnity.CrossRepo.RoadFootIndexRank

/-!
# The size of the hydra as a function of its label

`size κ`: the order type of the normal sums of terms `D_0 a` with all indices below `κ` (`RoadFootIndexRank.rank_leaf`), for `κ` in any well-order.

* `size_lt`: strictly increasing. `le_size`: at least the place of `κ`. `size_lim`: at a limit the supremum of the sizes before.
* `size_countable`: countable, if `κ` has only countably many labels below it.
* `size_map`: it depends only on the order below `κ`.
* `ex_fix`: among the countable labels, above each label there is a fixed point: **the hydra with labels below `κ` has size `κ`.** The first one is the
  supremum of the sizes taken again and again.
-/

namespace LogicUnity.CrossRepo.RoadFootIndexRank
open RoadFootIndex Ordinal
universe u
section
variable {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι]
noncomputable def size (κ : ι) : Ordinal.{u} := typeLT {s : Sums ι // Lab κ s.1}
/-- The least normal sum that needs `κ` or something greater. -/
noncomputable def lm (κ : ι) : Sums ι := if κ = ⊥ then ⟨one ⊥ .nil, ⟨trivial, fun _ h => h.elim, trivial, trivial⟩, rfl, trivial⟩ else ⟨lf κ, lf_sum⟩
omit [WellFoundedLT ι] in
theorem lt_lm {κ : ι} {s : Sums ι} : s < lm κ ↔ Lab κ s.1 := by
  by_cases h : κ = ⊥
  · rw [lm, if_pos h, h]
    obtain ⟨s, n, g⟩ := s
    cases s with
    | nil => exact ⟨fun _ => trivial, fun _ => nil_lt⟩
    | cons k X R =>
      refine ⟨fun q => ?_, fun q => absurd q.1 not_lt_bot⟩
      rcases cons_lt.1 (show T.cons k X R < T.cons ⊥ .nil .nil from q) with q | ⟨_, q | ⟨_, q⟩⟩
      exacts [absurd q not_lt_bot, absurd q (not_lt_nil _), absurd q (not_lt_nil _)]
  · rw [lm, if_neg h]
    exact lt_leaf (bot_lt_iff_ne_bot.2 h) s.2.1 s.2.2
theorem size_eq (κ : ι) : size κ = pos (lm κ) :=
  (type_eq.2 ⟨⟨Equiv.subtypeEquivRight fun _ => lt_lm.symm, Iff.rfl⟩⟩ : size κ = typeLT {s : Sums ι // s < lm κ}).trans (pos_eq _).symm
theorem lt_size {κ : ι} {o : Ordinal.{u}} : o < size κ ↔ ∃ s : Sums ι, Lab κ s.1 ∧ pos s = o := by
  rw [size_eq]
  constructor
  · intro h; obtain ⟨s, rfl⟩ := pos_surj h; exact ⟨s, lt_lm.1 (pos_lt.1 h), rfl⟩
  · rintro ⟨s, h, rfl⟩; exact pos_lt.2 (lt_lm.2 h)
omit [WellFoundedLT ι] [OrderBot ι] in
theorem lab_mono {a b : ι} (h : a ≤ b) : ∀ {t : T ι}, Lab a t → Lab b t
  | .nil, _ => trivial
  | .cons _ _ _, g => ⟨g.1.trans_le h, lab_mono h g.2.1, lab_mono h g.2.2⟩
/-- **Greater labels, greater sizes.** -/
theorem size_lt {κ μ : ι} (h : κ < μ) : size κ < size μ := by
  rw [size_eq κ]
  refine lt_size.2 ⟨lm κ, ?_, rfl⟩
  by_cases q : κ = ⊥
  · rw [lm, if_pos q]; exact ⟨bot_le.trans_lt h, trivial, trivial⟩
  · rw [lm, if_neg q]; exact ⟨bot_le.trans_lt h, ⟨h, trivial, trivial⟩, trivial⟩
theorem size_mono {κ μ : ι} (h : κ ≤ μ) : size κ ≤ size μ := by
  rcases h.eq_or_lt with rfl | h
  exacts [le_rfl, (size_lt h).le]
/-- **The size is at least the label.** -/
theorem le_size (κ : ι) : typein (α := ι) (· < ·) κ ≤ size κ := by
  induction κ using WellFoundedLT.induction with
  | _ κ ih =>
    refine le_of_forall_lt fun o ho => ?_
    obtain ⟨μ, rfl⟩ := typein_surj (α := ι) (· < ·) (ho.trans (typein_lt_type _ κ))
    have h := (typein_lt_typein (α := ι) (· < ·)).1 ho
    exact (ih μ h).trans_lt (size_lt h)
omit [WellFoundedLT ι] [OrderBot ι] in
theorem lab_lim {κ : ι} (h0 : ∃ i, i < κ) (h : ∀ i < κ, ∃ j < κ, i < j) : ∀ {t : T ι}, Lab κ t → ∃ μ < κ, Lab μ t
  | .nil, _ => let ⟨i, hi⟩ := h0; ⟨i, hi, trivial⟩
  | .cons k X R, g => by
    obtain ⟨a, ha, h1⟩ := lab_lim h0 h g.2.1
    obtain ⟨b, hb, h2⟩ := lab_lim h0 h g.2.2
    obtain ⟨c, hc, h3⟩ := h k g.1
    exact ⟨max c (max a b), max_lt hc (max_lt ha hb), h3.trans_le (le_max_left _ _),
      lab_mono ((le_max_left _ _).trans (le_max_right _ _)) h1, lab_mono ((le_max_right _ _).trans (le_max_right _ _)) h2⟩
/-- **At a limit nothing new:** the size is the supremum of the sizes before. -/
theorem size_lim {κ : ι} (h0 : ∃ i, i < κ) (h : ∀ i < κ, ∃ j < κ, i < j) {o : Ordinal.{u}} : o < size κ ↔ ∃ μ < κ, o < size μ := by
  refine ⟨fun g => ?_, fun ⟨μ, hμ, g⟩ => g.trans (size_lt hμ)⟩
  obtain ⟨s, hs, rfl⟩ := lt_size.1 g
  obtain ⟨μ, hμ, hs⟩ := lab_lim h0 h hs
  exact ⟨μ, hμ, lt_size.2 ⟨s, hs, rfl⟩⟩
omit [WellFoundedLT ι] [OrderBot ι] in
theorem lab_countable {κ : ι} (h : (Set.Iio κ).Countable) : {t : T ι | Lab κ t}.Countable := by
  have : ∀ n, {t : T ι | Lab κ t ∧ sz t < n}.Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_empty.mono fun t ht => absurd ht.2 (Nat.not_lt_zero _)
    | succ n ih =>
      refine (((h.prod (ih.prod ih)).image fun p => T.cons p.1 p.2.1 p.2.2).insert .nil).mono ?_
      rintro t ⟨a, b⟩
      cases t with
      | nil => exact .inl rfl
      | cons k X R =>
        simp only [sz] at b
        have h1 : sz X < n := by omega
        have h2 : sz R < n := by omega
        exact .inr ⟨(k, X, R), ⟨a.1, ⟨a.2.1, h1⟩, ⟨a.2.2, h2⟩⟩, rfl⟩
  refine (Set.countable_iUnion this).mono fun t (ht : Lab κ t) => Set.mem_iUnion.2 ⟨sz t + 1, ?_⟩
  exact ⟨ht, Nat.lt_succ_self _⟩
/-- **Countably many labels, countable size.** -/
theorem size_countable {κ : ι} (h : (Set.Iio κ).Countable) : (size κ).card ≤ Cardinal.aleph0 := by
  rw [size, card_type, Cardinal.mk_le_aleph0_iff]
  have := (lab_countable h).to_subtype
  refine Function.Injective.countable (f := fun s : {s : Sums ι // Lab κ s.1} => (⟨s.1.1, s.2⟩ : {t : T ι | Lab κ t})) fun a b e => ?_
  have e' : a.1.1 = b.1.1 := (Subtype.mk.injEq _ _ _ _).mp e
  exact Subtype.ext (Subtype.ext e')
end

/-! ### Only the order below the label counts -/

section map
variable {ι ι' : Type u}
def mp (e : ι → ι') : T ι → T ι' | .nil => .nil | .cons k X R => .cons (e k) (mp e X) (mp e R)
variable [LinearOrder ι] [LinearOrder ι'] {e : ι → ι'}
theorem mp_lt (he : StrictMono e) : ∀ {x y : T ι}, x < y → mp e x < mp e y
  | _, .nil, h => absurd h (not_lt_nil _)
  | .nil, .cons _ _ _, _ => nil_lt
  | .cons _ _ _, .cons _ _ _, h => by
    rcases cons_lt.1 h with q | ⟨rfl, q | ⟨rfl, q⟩⟩
    · exact cons_lt.2 (.inl (he q))
    · exact cons_lt.2 (.inr ⟨rfl, .inl (mp_lt he q)⟩)
    · exact cons_lt.2 (.inr ⟨rfl, .inr ⟨rfl, mp_lt he q⟩⟩)
theorem mp_mono (he : StrictMono e) : StrictMono (mp e) := fun _ _ => mp_lt he
theorem mp_gb (he : StrictMono e) {k : ι} {g'} : ∀ {x : T ι}, g' ∈ Gb (e k) (mp e x) ↔ ∃ g ∈ Gb k x, mp e g = g'
  | .nil => ⟨fun h => h.elim, fun ⟨_, h, _⟩ => h.elim⟩
  | .cons j X R => by
    rw [mp, gb_cons, mp_gb he, mp_gb he, he.le_iff_le]
    constructor
    · rintro (⟨a, rfl | ⟨g, h, rfl⟩⟩ | ⟨g, h, rfl⟩)
      exacts [⟨X, .inl ⟨a, .inl rfl⟩, rfl⟩, ⟨g, .inl ⟨a, .inr h⟩, rfl⟩, ⟨g, .inr h, rfl⟩]
    · rintro ⟨g, ⟨a, rfl | h⟩ | h, rfl⟩
      exacts [.inl ⟨a, .inl rfl⟩, .inl ⟨a, .inr ⟨g, h, rfl⟩⟩, .inr ⟨g, h, rfl⟩]
theorem mp_nrm (he : StrictMono e) : ∀ {x : T ι}, Nrm (mp e x) ↔ Nrm x
  | .nil => Iff.rfl
  | .cons k X R => by
    have h1 : (∀ g ∈ Gb (e k) (mp e X), g < mp e X) ↔ ∀ g ∈ Gb k X, g < X :=
      ⟨fun h g hg => (mp_mono he).lt_iff_lt.1 (h _ ((mp_gb he).2 ⟨g, hg, rfl⟩)), fun h g hg => by
        obtain ⟨g₁, hg₁, rfl⟩ := (mp_gb he).1 hg; exact mp_lt he (h g₁ hg₁)⟩
    have h2 : Hd (e k) (mp e X) (mp e R) ↔ Hd k X R := by
      cases R with
      | nil => exact Iff.rfl
      | cons j Y Z => simp only [mp, Hd, he.lt_iff_lt, he.injective.eq_iff, (mp_mono he).le_iff_le]
    simp only [mp, Nrm, mp_nrm he, h1, h2]
theorem mp_lab (he : StrictMono e) {κ : ι} : ∀ {x : T ι}, Lab κ x → Lab (e κ) (mp e x)
  | .nil, _ => trivial
  | .cons _ _ _, h => ⟨he h.1, mp_lab he h.2.1, mp_lab he h.2.2⟩
theorem mp_onto {κ : ι} (he : StrictMono e) (hs : ∀ j < e κ, ∃ i, e i = j) : ∀ {y : T ι'}, Lab (e κ) y → ∃ x, Lab κ x ∧ mp e x = y
  | .nil, _ => ⟨.nil, trivial, rfl⟩
  | .cons k X R, h => by
    obtain ⟨X, h1, rfl⟩ := mp_onto he hs h.2.1
    obtain ⟨R, h2, rfl⟩ := mp_onto he hs h.2.2
    obtain ⟨i, rfl⟩ := hs k h.1
    exact ⟨.cons i X R, ⟨he.lt_iff_lt.1 h.1, h1, h2⟩, rfl⟩
variable [OrderBot ι] [OrderBot ι']
theorem mp_gr (he : StrictMono e) (hb : e ⊥ = ⊥) : ∀ {x : T ι}, Gr (mp e x) ↔ Gr x
  | .nil => Iff.rfl
  | .cons k X R => by rw [mp, Gr, Gr, mp_gr he hb, ← hb, he.injective.eq_iff]
/-- **The size depends only on the order of the labels below `κ`.** -/
theorem size_map [WellFoundedLT ι] [WellFoundedLT ι'] (he : StrictMono e) {κ : ι} (hs : ∀ j < e κ, ∃ i, e i = j) : size (e κ) = size κ := by
  have hb : e ⊥ = ⊥ := by
    rcases (bot_le : ⊥ ≤ e ⊥).eq_or_lt with h | h
    · exact h.symm
    · obtain ⟨i, hi⟩ := hs ⊥ (h.trans_le (he.monotone bot_le))
      exact le_bot_iff.1 (hi ▸ he.monotone bot_le)
  let f : {s : Sums ι // Lab κ s.1} → {s : Sums ι' // Lab (e κ) s.1} := fun s =>
    ⟨⟨mp e s.1.1, (mp_nrm he).2 s.1.2.1, (mp_gr he hb).2 s.1.2.2⟩, mp_lab he s.2⟩
  have fm : StrictMono f := fun a b h => mp_lt he h
  have fs : Function.Surjective f := by
    rintro ⟨⟨y, n, g⟩, l⟩
    obtain ⟨x, hx, rfl⟩ := mp_onto he hs l
    exact ⟨⟨⟨x, (mp_nrm he).1 n, (mp_gr he hb).1 g⟩, hx⟩, rfl⟩
  exact (type_eq.2 ⟨(StrictMono.orderIsoOfSurjective f fm fs).toRelIsoLT⟩).symm
end map

/-! ### Fixed points -/

/-- **Countable labels.** Let `ι` be a well-order in which every label has countably many below it and countably many labels have an upper bound, and in
which each countable size is a place (`hp`). Above each `κ₀` there is a least `κ` that is its own size, and it is the supremum of
`κ₀, size κ₀, size (size κ₀), …`. -/
theorem ex_fix {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι] (up : ∀ a : ℕ → ι, ∃ b, ∀ n, a n ≤ b)
    (hp : ∀ κ : ι, ∃ μ : ι, typein (α := ι) (· < ·) μ = size κ) (κ₀ : ι) :
    ∃ a : ℕ → ι, a 0 = κ₀ ∧ (∀ n, typein (α := ι) (· < ·) (a (n + 1)) = size (a n)) ∧
      ∃ κ, IsLUB (Set.range a) κ ∧ typein (α := ι) (· < ·) κ = size κ ∧ ∀ μ, κ₀ ≤ μ → typein (α := ι) (· < ·) μ = size μ → κ ≤ μ := by
  choose s hs using hp
  let a : ℕ → ι := fun n => s^[n] κ₀
  have as : ∀ n, a (n + 1) = s (a n) := fun n => Function.iterate_succ_apply' s n κ₀
  have ha : ∀ n, typein (α := ι) (· < ·) (a (n + 1)) = size (a n) := fun n => by rw [as, hs]
  have tl : ∀ {x y : ι}, typein (α := ι) (· < ·) x ≤ typein (α := ι) (· < ·) y ↔ x ≤ y := typein_le_typein (α := ι) (· < ·) |>.trans not_lt
  have am : Monotone a := monotone_nat_of_le_succ fun n => tl.1 ((le_size _).trans (ha n).ge)
  refine ⟨a, rfl, ha, ?_⟩
  obtain ⟨κ, hκ, hm⟩ := WellFounded.has_min (wellFounded_lt (α := ι)) {b | ∀ n, a n ≤ b} (up a)
  have lub : IsLUB (Set.range a) κ := ⟨by rintro _ ⟨n, rfl⟩; exact hκ n, fun b hb => not_lt.1 (hm b fun n => hb ⟨n, rfl⟩)⟩
  refine ⟨κ, lub, (le_size κ).antisymm ?_, fun μ h0 hμ => lub.2 ?_⟩
  · by_cases c : ∃ n, a n = κ
    · obtain ⟨n, rfl⟩ := c
      rw [← ha]; exact tl.2 (hκ (n + 1))
    · have lt : ∀ n, a n < κ := fun n => (hκ n).lt_of_ne fun h => c ⟨n, h⟩
      have ex : ∀ i < κ, ∃ n, i < a n := fun i hi => by
        by_contra q
        exact hm i (fun n => not_lt.1 fun h => q ⟨n, h⟩) hi
      refine le_of_forall_lt fun o ho => ?_
      obtain ⟨μ, hμ, ho⟩ := (size_lim ⟨_, lt 0⟩ fun i hi => let ⟨n, hn⟩ := ex i hi; ⟨a n, lt n, hn⟩).1 ho
      obtain ⟨n, hn⟩ := ex μ hμ
      exact ho.trans_le ((size_mono hn.le).trans ((ha n).ge.trans (tl.2 (hκ (n + 1)))))
  · rintro _ ⟨n, rfl⟩
    induction n with
    | zero => exact h0
    | succ n ih => exact tl.1 ((ha n).le.trans ((size_mono ih).trans hμ.ge))

/-- The countable labels. -/
abbrev Ct : Type := (ω_ 1 : Ordinal.{0}).ToType
noncomputable instance : OrderBot Ct where
  bot := ToType.mk ⟨0, omega_pos 1⟩
  bot_le a := by
    rw [← ToType.mk.apply_symm_apply a, OrderIso.le_iff_le]
    exact Subtype.mk_le_mk.2 (zero_le (a := (ToType.mk.symm a).1))
/-- The countable ordinal that a label stands for. -/
noncomputable def of (a : Ct) : Ordinal.{0} := (ToType.mk.symm a).1
theorem of_lt {a b : Ct} : of a < of b ↔ a < b := ToType.mk.symm.lt_iff_lt
theorem of_c (a : Ct) : of a < ω_ 1 := (ToType.mk.symm a).2
theorem of_ex {o : Ordinal.{0}} (h : o < ω_ 1) : ∃ a : Ct, of a = o := ⟨ToType.mk ⟨o, h⟩, by unfold of; rw [OrderIso.symm_apply_apply]⟩
theorem ty_of (a : Ct) : typein (α := Ct) (· < ·) a = of a := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    refine le_antisymm (le_of_forall_lt fun o ho => ?_) (le_of_forall_lt fun o ho => ?_)
    · obtain ⟨b, rfl⟩ := typein_surj (α := Ct) (· < ·) (ho.trans (typein_lt_type _ a))
      have h := (typein_lt_typein (α := Ct) (· < ·)).1 ho
      rw [ih b h]; exact of_lt.2 h
    · obtain ⟨b, rfl⟩ := of_ex (ho.trans (of_c a))
      have h := of_lt.1 ho
      rw [← ih b h]; exact (typein_lt_typein (α := Ct) (· < ·)).2 h
theorem size_ct (κ : Ct) : size κ < ω_ 1 := by
  rw [Cardinal.lt_omega_iff_card_lt]
  refine (size_countable ?_).trans_lt Cardinal.aleph0_lt_aleph_one
  have : (Set.Iio (of κ)).Countable := by
    rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
    exact Cardinal.lt_aleph_one_iff.1 (Cardinal.lt_omega_iff_card_lt.1 (of_c κ))
  exact (this.preimage (f := of) fun a b h => ToType.mk.symm.injective (Subtype.ext h)).mono fun a ha => of_lt.2 ha
/-- **The sizes for countable labels are countable, and above each countable label there is a first countable `κ` such that the hydra with labels
below `κ` has size `κ`:** the supremum of `κ₀`, the size for `κ₀`, the size for that, and so on. -/
theorem fix_ct (κ₀ : Ct) : ∃ a : ℕ → Ct, a 0 = κ₀ ∧ (∀ n, of (a (n + 1)) = size (a n)) ∧
    ∃ κ, IsLUB (Set.range a) κ ∧ of κ = size κ ∧ ∀ μ, κ₀ ≤ μ → of μ = size μ → κ ≤ μ := by
  have := ex_fix (ι := Ct) (fun a => ?_) (fun κ => ?_) κ₀
  · simpa only [ty_of] using this
  · obtain ⟨b, hb⟩ := of_ex (o := ⨆ n, of (a n)) (Ordinal.iSup_lt_omega_one fun n => of_c _)
    exact ⟨b, fun n => not_lt.1 fun h => (of_lt.2 h).not_ge (hb ▸ Ordinal.le_iSup (fun n => of (a n)) n)⟩
  · obtain ⟨μ, h⟩ := of_ex (size_ct κ)
    exact ⟨μ, (ty_of μ).trans h⟩
end LogicUnity.CrossRepo.RoadFootIndexRank
