import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdPat

/-!
# The numbers of the marks in a minimal copy

`LT D t`: the letters given by the terms t have the facts of the pattern D on letters.
* `first`: if there are facts on powers then the first letter is ω.
* `exists_min`: along a well-order there is a minimal choice of letters below every choice.
* `red`: in a minimal choice the numbers j of the letters ω^(ω^j), j < ω, have no gaps but those that the pattern asks for by "x^ω is not y".
* `min_kv`: so these numbers are those that the pattern fixes.
-/

namespace LogicUnity.CrossRepo.MainMeasPrd
open Ordinal Set
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff nlt_iff le_foldr_max)
open LogicUnity.CrossRepo.MainMeasCalc (val val_inj norm_dec Nm nf nf_idem nf_iff nlt)
open LogicUnity.CrossRepo.MainMeasFin (Lt oe oe_right cl foldr_max_le)

set_option autoImplicit false

universe v

variable {I : Type v} [LinearOrder I]

/-! ### The order of the terms -/

theorem nlt_irrefl (t : Nm I) : nlt t t = false := by
  rw [← Bool.not_eq_true, nlt_iff]
  obtain ⟨_ | i, l⟩ := t
  · exact lt_irrefl _
  · rintro (c | ⟨-, c⟩)
    exacts [lt_irrefl _ c, lt_irrefl _ c]

theorem nlt_tri {t t' : Nm I} (n : nf t = t) (n' : nf t' = t') : nlt t t' = true ∨ t = t' ∨ nlt t' t = true := by
  have e {l l' : List ℕ} (d : l.Pairwise (· ≥ ·)) (d' : l'.Pairwise (· ≥ ·)) (h : val.{0} l = val l') : l = l' := val_inj d d' h
  have d := (nf_iff t).mp n
  have d' := (nf_iff t').mp n'
  rw [nlt_iff, nlt_iff]
  obtain ⟨_ | i, l⟩ := t <;> obtain ⟨_ | i', l'⟩ := t'
  · rcases lt_trichotomy (val.{0} l) (val l') with c | c | c
    exacts [.inl c, .inr (.inl (Prod.ext rfl (e d d' c))), .inr (.inr c)]
  · exact .inl trivial
  · exact .inr (.inr trivial)
  · rcases lt_trichotomy i i' with c | rfl | c
    · exact .inl (.inl c)
    · rcases lt_trichotomy (val.{0} l) (val l') with c | c | c
      exacts [.inl (.inr ⟨rfl, c⟩), .inr (.inl (Prod.ext rfl (e d d' c))), .inr (.inr (.inr ⟨rfl, c⟩))]
    · exact .inr (.inr (.inl c))

theorem nlt_trans {a b c : Nm I} (h : nlt a b = true) (h' : nlt b c = true) : nlt a c = true := by
  rw [nlt_iff] at *
  obtain ⟨_ | i, l⟩ := a <;> obtain ⟨_ | j, l'⟩ := b <;> obtain ⟨_ | k, l''⟩ := c <;> simp only at h h' ⊢
  · exact h.trans h'
  · rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
    exacts [.inl (h.trans h'), .inl h, .inl h', .inr ⟨rfl, h.trans h'⟩]

theorem nlt_asymm {a b : Nm I} (h : nlt a b = true) : nlt b a = false := by
  rw [← Bool.not_eq_true]; intro h'
  exact Bool.false_ne_true ((nlt_irrefl a).symm.trans (nlt_trans h h'))

theorem fn_nlt (i j : ℕ) : nlt (fn (I := I) i) (fn j) = true ↔ i < j := by
  rw [nlt_iff]
  change val.{0} (fn (I := I) _).2 < val (fn (I := I) _).2 ↔ _
  rw [fn_val, fn_val, Nat.cast_lt]

/-- What is below one of the first letters is one of them. -/
theorem below_fn {t : Nm I} (n : nf t = t) {j : ℕ} (l : nlt t (fn j) = true) : ∃ i < j, t = fn i := by
  have H : IsF t := by
    by_contra H
    rw [nlt_iff] at l
    obtain ⟨_ | i, l'⟩ := t
    · change val.{0} l' < val (fn (I := I) j).2 at l
      rw [fn_val] at l
      exact absurd (l.trans (natCast_lt_omega0 _)) (not_lt.mpr (big_val n H rfl))
    · exact l
  rw [H.eq] at l ⊢
  exact ⟨_, (fn_nlt _ _).mp l, rfl⟩

/-- ω^(ω^i)^ω = ω^(ω^(i+1)). -/
theorem mj_zero (i : ℕ) : mj 0 (fn (I := I) i) = fn (i+1) := by
  refine Eq.symm (a := fn (I := I) (i+1)) ((mj_iff (fn_nf _)).mpr ⟨rfl, ?_⟩)
  rw [fn_val, fn_val, W0, Nat.cast_add, Nat.cast_one]

theorem mj_fin {i j k : ℕ} (e : fn (I := I) k = mj j (fn i)) : j = 0 ∧ k = i + 1 := by
  have := ((mj_iff (fn_nf _)).mp e).2
  rw [fn_val, fn_val] at this
  rcases Nat.eq_zero_or_pos j with rfl | j1
  · rw [W0, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at this
    exact ⟨rfl, this.symm⟩
  · exact absurd this (fin_absurd j1)

/-! ### Letters with the facts of a pattern -/

/-- y is x to the power m, for a mark m. -/
def Em (t m t' : Nm I) : Prop := ∃ j, m = fn j ∧ t' = mj j t

/-- **The terms t have the facts of D on letters.** -/
def LT (D : Dat) (t : ℕ → Nm I) : Prop := (∀ a, nf (t a) = t a) ∧ ∀ f ∈ D.2,
  (f.1.1 = 0 → Lr D f.1.2.1 → Lr D f.1.2.2.1 → (nlt (t f.1.2.1) (t f.1.2.2.1) = true ↔ f.2 = true)) ∧
  (f.1.1 = 5 → ((t f.1.2.1).2 = [] ↔ f.2 = true)) ∧ (f.1.1 = 6 → (Em (t f.1.2.1) (t f.1.2.2.1) (t f.1.2.2.2) ↔ f.2 = true))

variable {D : Dat} {t : ℕ → Nm I}

theorem Good.lr_lt (G : Good D) {a : ℕ} (l : Lr D a) : a < D.1 := (G.2.2 _ l.1).2.1.1

theorem Good.mk_lr (G : Good D) {a : ℕ} (m : Mk D a) : Lr D a := by
  obtain ⟨f, hf, -, f1, rfl⟩ := m
  exact ((G.2.2 f hf).2.2.2 f1).1.2.1

/-- The order of the letters is that of the facts. -/
theorem LT.lt_iff (G : Good D) (H : LT D t) {a b : ℕ} (ha : Lr D a) (hb : Lr D b) : Lt D a b ↔ nlt (t a) (t b) = true := by
  constructor
  · rintro ⟨f, hf, f1, f2, rfl, rfl⟩
    exact (((H.2 f hf).1 f2 ha hb).mpr f1)
  · intro l
    have ne : a ≠ b := by rintro rfl; exact Bool.false_ne_true ((nlt_irrefl _).symm.trans l)
    obtain ⟨f, hf, f1, rfl, rfl⟩ := G.2.1 a (G.lr_lt ha) b (G.lr_lt hb) ha hb ne
    exact ⟨f, hf, ((H.2 f hf).1 f1 ha hb).mp l, f1, rfl, rfl⟩

theorem LT.eq_iff (G : Good D) (H : LT D t) {a b : ℕ} (ha : Lr D a) (hb : Lr D b) : Eqq D a b ↔ t a = t b := by
  rw [Eqq, H.lt_iff G ha hb, H.lt_iff G hb ha]
  constructor
  · rintro ⟨h1, h2⟩
    exact ((nlt_tri (H.1 a) (H.1 b)).resolve_left h1).resolve_right h2
  · intro e
    rw [e, nlt_irrefl]; exact ⟨Bool.false_ne_true, Bool.false_ne_true⟩

/-- Given marks are marks. -/
theorem LT.mark (H : LT D t) {m : ℕ} (hm : Mk D m) : ∃ j, t m = fn j := by
  obtain ⟨f, hf, f1, f2, rfl⟩ := hm
  obtain ⟨j, e, -⟩ := ((H.2 f hf).2.2 f2).mpr f1
  exact ⟨j, e⟩

/-- **If the pattern has facts on powers then its first letter is ω.** -/
theorem LT.first (H : LT D t) (m1 : ((6, 0, 0, 1), true) ∈ D.2) (m2 : ((6, 0, 1, 2), true) ∈ D.2) : t 0 = fn 0 := by
  obtain ⟨j, e, e'⟩ : Em (t 0) (t 0) (t 1) := ((H.2 _ m1).2.2 rfl).mpr rfl
  obtain ⟨k, f, -⟩ : Em (t 0) (t 1) (t 2) := ((H.2 _ m2).2.2 rfl).mpr rfl
  rw [f, e] at e'
  rw [e, (mj_fin e').1]

theorem Good.pow (G : Good D) {m : ℕ} (hm : Mk D m) : ((6, 0, 0, 1), true) ∈ D.2 ∧ ((6, 0, 1, 2), true) ∈ D.2 := by
  obtain ⟨f, hf, -, f2, -⟩ := hm
  exact ((G.2.2 f hf).2.2.2 f2).2.2

theorem Good.zero (G : Good D) {m : ℕ} (hm : Mk D m) : Lr D 0 := ((G.2.2 _ (G.pow hm).1).2.2.2 rfl).1.1

/-! ### Minimal choices -/

/-- **A minimal choice of letters.** -/
def Mn (D : Dat) (t : ℕ → Nm I) : Prop := LT D t ∧ ∀ t', LT D t' → (∀ a, Lr D a → nlt (t a) (t' a) = false) → ∀ a, Lr D a → t' a = t a

theorem exists_min [WellFoundedLT I] (G : Good D) (H : LT D t) : ∃ t0, Mn D t0 ∧ ∀ a, Lr D a → nlt (t a) (t0 a) = false := by
  classical
  let o (t : ℕ → Nm I) (a : Fin D.1) : Ordinal.{v} := if Lr D a then oe (t a) else 0
  have R (t t' : Nm I) : nlt t t' = false ↔ oe t' ≤ oe t := by
    rw [← not_lt, ← oe_right t t' trivial trivial, Bool.not_eq_true]
  obtain ⟨v, le, M⟩ := exists_minimal_le_of_wellFoundedLT (α := Fin D.1 → Ordinal.{v}) (fun v => ∃ t, LT D t ∧ v = o t) (o t) ⟨t, H, rfl⟩
  obtain ⟨t0, H0, rfl⟩ := M.prop
  have back {t t' : ℕ → Nm I} (l : o t ≤ o t') {a : ℕ} (ha : Lr D a) : nlt (t' a) (t a) = false := by
    have := l ⟨a, G.lr_lt ha⟩
    simp only [o, if_pos ha] at this
    exact (R _ _).mpr this
  refine ⟨t0, ⟨H0, fun t' H' l a ha => ?_⟩, fun a ha => back le ha⟩
  have le' : o t' ≤ o t0 := fun a => by
    by_cases c : Lr D a
    · simp only [o, if_pos c]; exact (R _ _).mp (l a c)
    · simp only [o, if_neg c]; exact le_rfl
  have a1 := back (M.le_of_le ⟨t', H', rfl⟩ le') ha
  have a2 := l a ha
  rcases nlt_tri (H'.1 a) (H0.1 a) with c | c | c
  · exact absurd a1 (by rw [c]; exact Bool.noConfusion)
  · exact c
  · exact absurd a2 (by rw [c]; exact Bool.noConfusion)

/-- **No unnecessary gaps**: below the number j ≥ 1 of a letter, j - 1 is used, or j - 2 and the pattern says that some x^ω = y fails there. -/
theorem red (G : Good D) (M : Mn D t) (z : Lr D 0) (t0 : t 0 = fn 0) {b j : ℕ} (hb : Lr D b) (e : t b = fn j) (j1 : 1 ≤ j) :
    (∃ a, Lr D a ∧ t a = fn (j-1)) ∨ (2 ≤ j ∧ ∃ f ∈ D.2, f.2 = false ∧ f.1.1 = 6 ∧ t f.1.2.1 = fn (j-2) ∧ t f.1.2.2.1 = fn 0 ∧ t f.1.2.2.2 = fn j) := by
  by_contra no
  push Not at no
  obtain ⟨no1, no2⟩ := no
  have H := M.1
  have j2 : 2 ≤ j := by
    by_contra c
    obtain rfl : j = 1 := by omega
    exact no1 0 z t0
  have hD : 1 ≤ j - 1 := by omega
  let N := ((List.range D.1).map fun a => (t a).2.length).foldr max 0 + 2
  have cN {a : ℕ} (ha : Lr D a) : (t a).2.length + 1 < N := by
    have := le_foldr_max (List.mem_map_of_mem (f := fun a => (t a).2.length) (List.mem_range.mpr (G.lr_lt ha)))
    simp only [N]; omega
  let t' := fun a => cc (j-1) N (t a)
  have lt {a b : ℕ} (ha : Lr D a) (hb : Lr D b) (l : nlt (t a) (t b) = true) : nlt (t' a) (t' b) = true :=
    cc_nlt hD (H.1 a) (H.1 b) (no1 a ha) (no1 b hb) (lt_of_le_of_lt List.count_le_length (by have := cN ha; omega)) (by have := cN ha; omega) l
  have H' : LT D t' := by
    refine ⟨fun a => cc_nf hD (H.1 a), fun f hf => ⟨fun k ha hb => ?_, fun k => ?_, fun k => ?_⟩⟩
    · rw [← (H.2 f hf).1 k ha hb]
      refine ⟨fun l => ?_, lt ha hb⟩
      rcases nlt_tri (H.1 f.1.2.1) (H.1 f.1.2.2.1) with c | c | c
      · exact c
      · have : t' f.1.2.1 = t' f.1.2.2.1 := by simp only [t', c]
        rw [this, nlt_irrefl] at l; exact absurd l Bool.false_ne_true
      · rw [nlt_asymm (lt hb ha c)] at l; exact absurd l Bool.false_ne_true
    · rw [← (H.2 f hf).2.1 k]
      exact cc_nil hD (by simp only [N]; omega) (no1 _ ((G.2.2 f hf).2.2.1 k))
    · obtain ⟨⟨la, lm, lc⟩, mk, -⟩ := (G.2.2 f hf).2.2.2 k
      obtain ⟨i, hi⟩ := H.mark mk
      have hi' : t' f.1.2.2.1 = fn (cl (j-1) i) := by simp only [t', hi, cc_fn]
      have i0 : i ≠ j - 1 := fun e => no1 _ lm (e ▸ hi)
      have em {x m y : Nm I} {i : ℕ} (h : m = fn i) : Em x m y ↔ y = mj i x := by
        constructor
        · rintro ⟨i', e, e'⟩; rw [fn_inj (h.symm.trans e)]; exact e'
        · intro e; exact ⟨i, h, e⟩
      have F := (H.2 f hf).2.2 k
      rw [← F, em hi, em hi']
      refine (cc_mj hD i0 (H.1 _) (H.1 _) (no1 _ la) (no1 _ lc) (cN la) (cN lc) ?_).symm
      rintro ⟨rfl, ea, ec⟩
      have ea : t f.1.2.1 = fn (j-2) := by rw [ea]; congr 1
      have ec : t f.1.2.2.2 = fn j := by rw [ec]; congr 1; omega
      refine no2 j2 f hf ?_ k ea hi ec
      rw [← Bool.not_eq_true, ← F, em hi, ea, ec]
      intro e
      have := (mj_fin e).2
      omega
  have := M.2 t' H' (fun a _ => cc_le hD _) b hb
  simp only [t'] at this
  rw [e, cc_fn] at this
  have := fn_inj this
  unfold cl at this
  split_ifs at this <;> omega

theorem rd_get (D : Dat) (v : List ℕ) {b : ℕ} (hb : b < D.1) :
    (rd D v).getD b 0 = ((List.range D.1).map fun a => wt D (v.getD a 0) a b).foldr max 0 := by
  simp [rd, List.getD, hb]

/-- **The numbers in a minimal choice are those that the pattern fixes.** -/
theorem min_kv (G : Good D) (M : Mn D t) {m : ℕ} (hm : Mk D m) {b j : ℕ} (hb : Lr D b) (e : t b = fn j) : kv D b = j := by
  have H := M.1
  have z := G.zero hm
  have t0 := H.first (G.pow hm).1 (G.pow hm).2
  -- the rounds stay below the numbers
  have up : ∀ s b j, Lr D b → t b = fn j → (vt D s).getD b 0 ≤ j := by
    intro s
    induction s with
    | zero => intro b j _ _; simp [vt]
    | succ s ih =>
      intro b j hb e
      rw [vt, rd_get D _ (G.lr_lt hb)]
      refine foldr_max_le fun k hk => ?_
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hk
      unfold wt
      split_ifs with c1 c2
      · have l := (H.lt_iff G c1.1 hb).mp c1.2
        rw [e] at l
        obtain ⟨i, hi, ea⟩ := below_fn (H.1 a) l
        have := ih a i c1.1 ea
        obtain ⟨f, hf, f1, f2, q1, q2, q3⟩ := c2
        obtain ⟨⟨la, lm, lc⟩, -⟩ := (G.2.2 f hf).2.2.2 f2
        have q1 := (H.eq_iff G la c1.1).mp q1
        have q2 := (H.eq_iff G lm z).mp q2
        have q3 := (H.eq_iff G lc hb).mp q3
        have ne : j ≠ i + 1 := by
          rintro rfl
          have : f.2 = true := ((H.2 f hf).2.2 f2).mp ⟨0, q2.trans t0, by rw [q3, q1, ea, e, mj_zero]⟩
          rw [f1] at this; exact Bool.false_ne_true this
        omega
      · have l := (H.lt_iff G c1.1 hb).mp c1.2
        rw [e] at l
        obtain ⟨i, hi, ea⟩ := below_fn (H.1 a) l
        have := ih a i c1.1 ea
        omega
      · omega
  -- the rounds reach the numbers
  let C (j : ℕ) : Finset ℕ := (Finset.range D.1).filter fun a => Lr D a ∧ nlt (t a) (fn j) = true
  have dn : ∀ j b s, Lr D b → t b = fn j → (C j).card ≤ s → j ≤ (vt D s).getD b 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro b s hb e hs
      by_cases j0 : j = 0
      · omega
      have step (a i : ℕ) (ha : Lr D a) (ea : t a = fn i) (l : i < j) (w : j ≤ i + 1 ∨ (j ≤ i + 2 ∧ Nx D a b)) : j ≤ (vt D s).getD b 0 := by
        have mem : a ∈ C j := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (G.lr_lt ha), ha, by rw [ea]; exact (fn_nlt _ _).mpr l⟩
        have sub : C i ⊂ C j := by
          refine (Finset.ssubset_iff_of_subset fun x hx => ?_).mpr ⟨a, mem, fun hx => ?_⟩
          · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨h1, h2, nlt_trans h3 ((fn_nlt _ _).mpr l)⟩
          · have := (Finset.mem_filter.mp hx).2.2
            rw [ea, nlt_irrefl] at this; exact Bool.false_ne_true this
        have := Finset.card_lt_card sub
        obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        have r := ih i l a s ha ea (by omega)
        rw [vt, rd_get D _ (G.lr_lt hb)]
        refine le_trans ?_ (le_foldr_max (List.mem_map.mpr ⟨a, List.mem_range.mpr (G.lr_lt ha), rfl⟩))
        have lab : Lt D a b := (H.lt_iff G ha hb).mpr (by rw [ea, e]; exact (fn_nlt _ _).mpr l)
        rw [wt, if_pos ⟨ha, lab⟩]
        split_ifs with c
        · rcases w with w | w <;> omega
        · rcases w with w | w
          · omega
          · exact absurd w.2 c
      rcases red G M z t0 hb e (by omega) with ⟨a, ha, ea⟩ | ⟨j2, f, hf, f1, f2, e1, e2, e3⟩
      · exact step a (j-1) ha ea (by omega) (.inl (by omega))
      · obtain ⟨⟨la, lm, lc⟩, -⟩ := (G.2.2 f hf).2.2.2 f2
        exact step f.1.2.1 (j-2) la e1 (by omega) (.inr ⟨by omega, f, hf, f1, f2, (H.eq_iff G la la).mpr rfl,
          (H.eq_iff G lm z).mpr (e2.trans t0.symm), (H.eq_iff G lc hb).mpr (e3.trans e.symm)⟩)
  refine le_antisymm (up _ b j hb e) (dn j b _ hb e ?_)
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

end LogicUnity.CrossRepo.MainMeasPrd
