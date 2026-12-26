import LogicUnity.CrossRepo.RoadFoothillsCalculus
import LogicUnity.CrossRepo.RoadFoothillsSimplicial

/-!
# What the list proves about entries

In a structure that satisfies the list `Base` a point need not have a "part from `ω ^ p` on", so
the entry of a point at `p` is not defined there. But differences of entries are. `numbers` gives
finitely many points entries in the natural numbers that behave as they should.
-/

set_option linter.unusedSectionVars false

namespace LogicUnity.CrossRepo.RoadFoothillsEntries

open RoadFoothillsCalculus Base

variable {N : Type*} [Base N]

/-! ### First consequences -/

theorem nn (x : N) : 0 ≤ x := zero_le' x
theorem add_lt {x y z : N} (h : y < z) : x + y < x + z := add_lt' x y z h
theorem add_mono {x y z : N} (h : y ≤ z) : x + y ≤ x + z := by
  rcases eq_or_lt_of_le h with rfl | h
  · exact le_rfl
  · exact (add_lt h).le
theorem lt_of_add {x y z : N} (h : x + y < x + z) : y < z :=
  not_le.1 fun h' => absurd h (not_lt.2 (add_mono h'))
theorem le_of_add {x y z : N} (h : x + y ≤ x + z) : y ≤ z :=
  not_lt.1 fun h' => absurd h (not_le.2 (add_lt h'))
theorem cancel {x y z : N} (h : x + y = x + z) : y = z :=
  le_antisymm (le_of_add h.le) (le_of_add h.ge)
theorem le_right (x y : N) : x ≤ x + y := by
  have := add_mono (x := x) (nn y); rwa [add_zero'] at this
theorem lt_right {x y : N} (h : 0 < y) : x < x + y := by
  have := add_lt (x := x) h; rwa [add_zero'] at this
theorem e_pos (p : N) : 0 < e p := e_pos' p
theorem e_mono {p q : N} (h : p ≤ q) : e p ≤ e q := by
  rcases eq_or_lt_of_le h with rfl | h
  · exact le_rfl
  · exact (e_lt _ _ h).le
theorem one_le {x : N} (h : 0 < x) : e 0 ≤ x := (e_mono (nn _)).trans (lead_spec x h).1
theorem lt_succ (p : N) : p < p + e 0 := lt_right (e_pos 0)
theorem diff {p q : N} (h : p < q) : ∃ k, 0 < k ∧ q = p + k := by
  have h1 := add_sub' p q h.le
  refine ⟨sub q p, lt_of_le_of_ne (nn _) fun h3 => ?_, h1.symm⟩
  rw [← h3, add_zero'] at h1; exact h.ne h1
theorem diff_le {p q : N} (h : p ≤ q) : ∃ k, q = p + k := ⟨_, (add_sub' p q h).symm⟩
theorem succ_le {p q : N} (h : p < q) : p + e 0 ≤ q := by
  obtain ⟨k, hk, rfl⟩ := diff h
  exact add_mono (one_le hk)
theorem princ {x y p : N} (hx : x < e p) (hy : y < e p) : x + y < e p := by
  have := add_lt (x := x) hy; rwa [absorb _ _ hx] at this
theorem absorb_le {x y p : N} (hx : x < e p) (hy : e p ≤ y) : x + y = y := by
  obtain ⟨s, rfl⟩ := diff_le hy
  rw [← add_assoc', absorb _ _ hx]

theorem lead_unique {x p : N} (h : e p ≤ x) (h' : x < e (p + e 0)) : lead x = p := by
  have h0 : 0 < x := (e_pos p).trans_le h
  obtain ⟨g, g'⟩ := lead_spec x h0
  rcases lt_trichotomy (lead x) p with k | k | k
  · exact absurd (g'.trans_le ((e_mono (succ_le k)).trans h)) (lt_irrefl _)
  · exact k
  · exact absurd (h'.trans_le ((e_mono (succ_le k)).trans g)) (lt_irrefl _)

theorem lead_e (x : N) : lead (e x) = x := lead_unique le_rfl (e_lt _ _ (lt_succ x))

theorem lead_le {x : N} (h : 0 < x) : lead x ≤ x := (le_e _).trans (lead_spec x h).1

theorem e_le_of_lead {x : N} (h : 0 < x) (h' : lead x = x) : e x = x :=
  le_antisymm (by have := (lead_spec x h).1; rwa [h'] at this) (le_e x)

/-- Summands on the left do not make smaller. -/
theorem le_left (d z : N) : z ≤ d + z := by
  rcases eq_or_lt_of_le (nn z) with h | hz
  · rw [← h]; exact nn _
  rcases eq_or_lt_of_le (nn d) with h | hd
  · rw [← h, zero_add']
  obtain ⟨z1, z2⟩ := lead_spec z hz
  obtain ⟨d1, d2⟩ := lead_spec d hd
  rcases lt_trichotomy (lead d) (lead z) with k | k | k
  · rw [absorb_le (d2.trans_le (e_mono (succ_le k))) z1]
  · by_contra hlt
    set q := lead z
    rw [k] at d1 d2
    obtain ⟨k', hk', hz'⟩ := diff (not_le.1 hlt)
    have h1 := comm d z q d2 z2
    have h2 : z + d + e q = d + z + (k' + (d + e q)) := by
      conv_lhs => rw [hz']
      simp only [add_assoc']
    rw [h2] at h1
    have h3 := cancel h1
    have h4 : e q < d + e q := d1.trans_lt (lt_right (e_pos q))
    rcases lt_or_ge k' (e q) with h5 | h5
    · rw [absorb_le h5 h4.le] at h3; exact h4.ne h3
    · exact absurd (h5.trans_lt (lt_right ((e_pos q).trans h4))) (h3 ▸ lt_irrefl _)
  · exact ((z2.trans_le (e_mono (succ_le k))).le.trans d1).trans (le_right d z)

theorem add_le {x y : N} (z : N) (h : x ≤ y) : x + z ≤ y + z := by
  obtain ⟨k, rfl⟩ := diff_le h
  rw [add_assoc']; exact add_mono (le_left k z)

/-! ### The possible entries at `p` -/

/-- `d < ω ^ (p + 1)` up to a rest below `ω ^ p`, written as `d + ω ^ p`. -/
def D (p : N) : Type _ := {w : N // ∃ d, d < e (p + e 0) ∧ w = d + e p}

noncomputable instance (p : N) : LinearOrder (D p) :=
  inferInstanceAs (LinearOrder {w : N // ∃ d, d < e (p + e 0) ∧ w = d + e p})

open Classical in
/-- The entry of `d < ω ^ (p + 1)`. -/
noncomputable def mk (p d : N) : D p :=
  if h : d < e (p + e 0) then ⟨d + e p, d, h, rfl⟩ else ⟨0 + e p, 0, e_pos _, rfl⟩

theorem mk_val {p d : N} (h : d < e (p + e 0)) : (mk p d).1 = d + e p := by
  unfold mk; rw [dif_pos h]

theorem exists_mk {p : N} (w : D p) : ∃ d, d < e (p + e 0) ∧ w = mk p d := by
  obtain ⟨w, d, h, rfl⟩ := w
  exact ⟨d, h, Subtype.ext (mk_val h).symm⟩

theorem mk_eq {p c d : N} (hc : c < e (p + e 0)) (hd : d < e (p + e 0))
    (h : c + e p = d + e p) : mk p c = mk p d := Subtype.ext (by rw [mk_val hc, mk_val hd, h])

noncomputable instance (p : N) : Add (D p) :=
  ⟨fun a b => mk p (Classical.choose (exists_mk a) + Classical.choose (exists_mk b))⟩
noncomputable instance (p : N) : Zero (D p) := ⟨mk p 0⟩

theorem congr_left {p c d s : N} (h : c + e p = d + e p) : c + (s + e p) = d + (s + e p) := by
  obtain ⟨r, hr⟩ := diff_le (le_left s (e p))
  rw [hr, ← add_assoc', ← add_assoc', h]

theorem mk_add {p c d : N} (hc : c < e (p + e 0)) (hd : d < e (p + e 0)) :
    mk p (c + d) = mk p c + mk p d := by
  obtain ⟨h1, h2⟩ := Classical.choose_spec (exists_mk (mk p c))
  obtain ⟨h3, h4⟩ := Classical.choose_spec (exists_mk (mk p d))
  change _ = mk p (Classical.choose (exists_mk (mk p c)) + Classical.choose (exists_mk (mk p d)))
  have h2 := congrArg Subtype.val h2
  have h4 := congrArg Subtype.val h4
  rw [mk_val hc, mk_val h1] at h2
  rw [mk_val hd, mk_val h3] at h4
  refine mk_eq (princ hc hd) (princ h1 h3) ?_
  rw [add_assoc', add_assoc', congr_left h2, h4]

theorem mk_zero {p d : N} (h : d < e p) : mk p d = 0 :=
  mk_eq (h.trans (e_lt _ _ (lt_succ p))) (e_pos _) (by rw [absorb _ _ h, zero_add'])

theorem mk_mono {p c d : N} (hd : d < e (p + e 0)) (h : c ≤ d) : mk p c ≤ mk p d := by
  change (mk p c).1 ≤ (mk p d).1
  rw [mk_val (h.trans_lt hd), mk_val hd]; exact add_le _ h

noncomputable instance (p : N) : AddCancelCommMonoid (D p) where
  add_assoc a b c := by
    obtain ⟨a, ha, rfl⟩ := exists_mk a
    obtain ⟨b, hb, rfl⟩ := exists_mk b
    obtain ⟨c, hc, rfl⟩ := exists_mk c
    rw [← mk_add ha hb, ← mk_add hb hc, ← mk_add (princ ha hb) hc, ← mk_add ha (princ hb hc),
      add_assoc']
  zero_add a := by
    obtain ⟨a, ha, rfl⟩ := exists_mk a
    change mk p 0 + _ = _
    rw [← mk_add (e_pos _) ha, zero_add']
  add_zero a := by
    obtain ⟨a, ha, rfl⟩ := exists_mk a
    change _ + mk p 0 = _
    rw [← mk_add ha (e_pos _), add_zero']
  add_comm a b := by
    obtain ⟨a, ha, rfl⟩ := exists_mk a
    obtain ⟨b, hb, rfl⟩ := exists_mk b
    rw [← mk_add ha hb, ← mk_add hb ha]
    exact mk_eq (princ ha hb) (princ hb ha) (comm _ _ _ ha hb)
  add_left_cancel a b c h := by
    obtain ⟨a, ha, rfl⟩ := exists_mk a
    obtain ⟨b, hb, rfl⟩ := exists_mk b
    obtain ⟨c, hc, rfl⟩ := exists_mk c
    beta_reduce at h
    rw [← mk_add ha hb, ← mk_add ha hc] at h
    have h := congrArg Subtype.val h
    rw [mk_val (princ ha hb), mk_val (princ ha hc), add_assoc', add_assoc'] at h
    exact mk_eq hb hc (cancel h)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

theorem D_nonneg {p : N} (a : D p) : 0 ≤ a := by
  obtain ⟨a, ha, rfl⟩ := exists_mk a
  exact mk_mono ha (nn a)

theorem D_diff {p : N} (a b : D p) (h : a ≤ b) : ∃ c, b = a + c := by
  obtain ⟨a, ha, rfl⟩ := exists_mk a
  obtain ⟨b, hb, rfl⟩ := exists_mk b
  rcases le_total a b with k | k
  · obtain ⟨c, rfl⟩ := diff_le k
    have hc := (le_left a c).trans_lt hb
    exact ⟨mk p c, mk_add ha hc⟩
  · exact ⟨0, by rw [add_zero]; exact le_antisymm (mk_mono ha k) h⟩

noncomputable instance (p : N) : IsOrderedAddMonoid (D p) where
  add_le_add_left a b h c := by
    obtain ⟨d, rfl⟩ := D_diff a b h
    obtain ⟨a, ha, rfl⟩ := exists_mk a
    obtain ⟨c, hc, rfl⟩ := exists_mk c
    obtain ⟨d, hd, rfl⟩ := exists_mk d
    rw [← mk_add ha hd, ← mk_add ha hc, ← mk_add (princ ha hd) hc]
    exact mk_mono (princ (princ ha hd) hc) (add_le _ (le_right _ _))

theorem e_mem (p : N) : e p < e (p + e 0) := e_lt _ _ (lt_succ p)

theorem un_pos (p : N) : 0 < mk p (e p) := by
  change (mk p 0).1 < (mk p (e p)).1
  rw [mk_val (e_pos _), mk_val (e_mem p), zero_add']
  exact lt_right (e_pos p)

theorem D_min {p : N} (a : D p) (h : 0 < a) : mk p (e p) ≤ a := by
  obtain ⟨a, ha, rfl⟩ := exists_mk a
  refine mk_mono ha (not_lt.1 fun h1 => ?_)
  rw [mk_zero h1] at h; exact lt_irrefl _ h

theorem mk_pos {p d : N} (h : d < e (p + e 0)) (h' : e p ≤ d) : 0 < mk p d :=
  (un_pos p).trans_le (mk_mono h h')

/-! ### Differences of entries -/

section level
variable {p : N}

/-- The group of differences. -/
abbrev Gr (p : N) := Algebra.GrothendieckAddGroup (D p)

/-- The inclusion. -/
noncomputable abbrev io : D p →+ Gr p := RoadFoothillsSimplicial.of

theorem io_inj {a b : D p} (h : io a = io b) : a = b := RoadFoothillsSimplicial.of_inj h

/-- The entry of `x` at `p` minus that of `y` is `g`, for `x, y ≥ ω ^ (p + 1)`: the points `x` and
`y` have a common tail `t`, up to parts below `ω ^ (p + 1)`. -/
def Df (x y : N) (g : Gr p) : Prop := ∃ a b t c d : N, e (p + e 0) ≤ t ∧ c < e (p + e 0) ∧
  d < e (p + e 0) ∧ x = a + (t + c) ∧ y = b + (t + d) ∧ g = io (mk p c) - io (mk p d)

theorem Df.symm {x y : N} {g : Gr p} (h : Df x y g) : Df y x (-g) := by
  obtain ⟨a, b, t, c, d, ht, hc, hd, h1, h2, h3⟩ := h
  exact ⟨b, a, t, d, c, ht, hd, hc, h2, h1, by rw [h3]; abel⟩

theorem Df_refl {x : N} (h : e (p + e 0) ≤ x) : Df x x (0 : Gr p) :=
  ⟨0, 0, x, 0, 0, h, e_pos _, e_pos _, by rw [zero_add', add_zero'], by rw [zero_add', add_zero'],
    by abel⟩

theorem Df_add {x v : N} (h : e (p + e 0) ≤ x) (hv : v < e (p + e 0)) :
    Df (x + v) x (io (mk p v)) :=
  ⟨0, 0, x, v, 0, h, hv, e_pos _, by rw [zero_add'], by rw [zero_add', add_zero'], by
    rw [mk_zero (e_pos p), map_zero, sub_zero]⟩

theorem Df_tail {u v : N} (h : e (p + e 0) ≤ v) : Df (u + v) v (0 : Gr p) :=
  ⟨u, 0, v, 0, 0, h, e_pos _, e_pos _, by rw [add_zero'], by rw [zero_add', add_zero'], by abel⟩

theorem small_right {t r k : N} (h : r + k = t) (ht : t < e (p + e 0)) :
    r < e (p + e 0) ∧ k < e (p + e 0) :=
  ⟨(le_right r k).trans_lt (h ▸ ht), (le_left r k).trans_lt (h ▸ ht)⟩

/-- Two descriptions of one point. -/
theorem overlap {b c t s d k : N} (ht : e (p + e 0) ≤ t) (hs : e (p + e 0) ≤ s)
    (hd : d < e (p + e 0)) (hk : k < e (p + e 0)) (hbc : b ≤ c)
    (h : b + (t + d) = c + (s + k)) :
    ∃ w m r r' : N, e (p + e 0) ≤ m ∧ r < e (p + e 0) ∧ r' < e (p + e 0) ∧ c = b + w ∧
      t = w + (m + r) ∧ s = m + r' ∧ mk p r + mk p d = mk p r' + mk p k := by
  obtain ⟨w, rfl⟩ := diff_le hbc
  rw [add_assoc'] at h
  have h := cancel h
  have hwt : w < t := by
    by_contra h1
    obtain ⟨w', rfl⟩ := diff_le (not_lt.1 h1)
    rw [add_assoc'] at h
    have h2 := cancel h
    have h3 : s ≤ d := by
      rw [h2]; exact (le_right s k).trans (le_left _ _)
    exact absurd (hs.trans h3) (not_le.2 hd)
  obtain ⟨t', ht', rfl⟩ := diff hwt
  rw [add_assoc'] at h
  have h := cancel h
  rcases le_total t' s with h1 | h1
  · obtain ⟨r, rfl⟩ := diff_le h1
    rw [add_assoc'] at h
    have h2 := cancel h
    have hr := (small_right h2.symm hd).1
    refine ⟨w, t', 0, r, ?_, e_pos _, hr, rfl, by rw [add_zero'], rfl, ?_⟩
    · by_contra h3
      exact absurd (princ (not_le.1 h3) hr) (not_lt.2 hs)
    · rw [← mk_add hr hk, ← h2, mk_zero (e_pos p), zero_add]
  · obtain ⟨r, rfl⟩ := diff_le h1
    rw [add_assoc'] at h
    have h2 := cancel h
    have hr := (small_right h2 hk).1
    refine ⟨w, s, r, 0, hs, hr, e_pos _, rfl, rfl, by rw [add_zero'], ?_⟩
    rw [← mk_add hr hd, h2, mk_zero (e_pos p), zero_add]

theorem trans_aux {a b c f t s d d' k k' : N} (ht : e (p + e 0) ≤ t) (hs : e (p + e 0) ≤ s)
    (hd : d < e (p + e 0)) (hd' : d' < e (p + e 0)) (hk : k < e (p + e 0))
    (hk' : k' < e (p + e 0)) (hbc : b ≤ c) (h : b + (t + d') = c + (s + k)) :
    Df (a + (t + d)) (f + (s + k'))
      (io (mk p d) - io (mk p d') + (io (mk p k) - io (mk p k'))) := by
  obtain ⟨w, m, r, r', hm, hr, hr', -, rfl, rfl, h4⟩ := overlap ht hs hd' hk hbc h
  refine ⟨a + w, f, m, r + d, r' + k', hm, princ hr hd, princ hr' hk', by simp only [add_assoc'],
    by simp only [add_assoc'], ?_⟩
  rw [mk_add hr hd, mk_add hr' hk', map_add, map_add]
  have h5 := congrArg io h4
  rw [map_add, map_add] at h5
  have h6 : io (mk p k) = io (mk p r) + io (mk p d') - io (mk p r') := by rw [h5]; abel
  rw [h6]; abel

theorem Df.trans {x y z : N} {g h : Gr p} (h1 : Df x y g) (h2 : Df y z h) : Df x z (g + h) := by
  obtain ⟨a, b, t, d, d', ht, hd, hd', rfl, h3, rfl⟩ := h1
  obtain ⟨c, f, s, k, k', hs, hk, hk', h4, rfl, rfl⟩ := h2
  rcases le_total b c with hbc | hbc
  · exact trans_aux ht hs hd hd' hk hk' hbc (h3.symm.trans h4)
  · have := (trans_aux (a := f) (f := a) hs ht hk' hk hd' hd hbc (h4.symm.trans h3)).symm
    convert! this using 1

theorem Df_self {x : N} {g : Gr p} (h : Df x x g) : g = 0 := by
  have key : ∀ {a b t c d : N}, e (p + e 0) ≤ t → c < e (p + e 0) → d < e (p + e 0) → a ≤ b →
      a + (t + c) = b + (t + d) → c = d := by
    intro a b t c d ht hc hd hab h
    obtain ⟨w, rfl⟩ := diff_le hab
    rw [add_assoc'] at h
    have h := cancel h
    have ht0 : 0 < t := (e_pos _).trans_le ht
    obtain ⟨t1, t2⟩ := lead_spec t ht0
    set q := lead t
    have hpq : e (p + e 0) ≤ e q := by
      refine e_mono (not_lt.1 fun h1 => ?_)
      exact absurd (ht.trans_lt t2) (not_lt.2 (e_mono (succ_le h1)))
    rcases lt_or_ge w (e q) with hw | hw
    · rw [← add_assoc', absorb_le hw t1] at h
      exact cancel h
    · exfalso
      rcases lt_or_ge w (e (q + e 0)) with hw' | hw'
      · have h1 := comm w t q hw' t2
        have h2 : w + t + e q = t + e q := by
          have h5 : t + c + e q = w + (t + d) + e q := by rw [h]
          rw [add_assoc', add_assoc', add_assoc', absorb _ _ (hc.trans_le hpq),
            absorb _ _ (hd.trans_le hpq)] at h5
          exact (add_assoc' _ _ _).trans h5.symm
        rw [h2, add_assoc'] at h1
        have h3 := cancel h1
        exact absurd (hw.trans_lt (lt_right (e_pos q))) (h3 ▸ lt_irrefl _)
      · have h1 : t + c < e (q + e 0) := princ t2 (hc.trans_le (hpq.trans (e_mem q).le))
        exact absurd (hw'.trans (le_right w _)) (not_le.2 (h ▸ h1))
  obtain ⟨a, b, t, c, d, ht, hc, hd, h1, h2, rfl⟩ := h
  rcases le_total a b with hab | hab
  · rw [key ht hc hd hab (h1.symm.trans h2)]; abel
  · rw [key ht hd hc hab (h2.symm.trans h1)]; abel

/-- The difference is `≥ 0`. -/
def Pg (g : Gr p) : Prop := ∃ a : D p, g = io a

theorem Pg_total (a b : D p) : Pg (io a - io b) ∨ Pg (-(io a - io b)) := by
  rcases le_total a b with h | h
  · obtain ⟨c, rfl⟩ := D_diff _ _ h
    exact Or.inr ⟨c, by rw [map_add]; abel⟩
  · obtain ⟨c, rfl⟩ := D_diff _ _ h
    exact Or.inl ⟨c, by rw [map_add]; abel⟩

theorem Pg_zero {g : Gr p} (h : Pg g) (h' : Pg (-g)) : g = 0 := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, hb⟩ := h'
  have h1 : a + b = 0 := io_inj (by rw [map_add, ← hb, map_zero]; abel)
  have h2 : a = 0 := le_antisymm (h1 ▸ le_add_of_nonneg_right (D_nonneg b)) (D_nonneg a)
  rw [h2, map_zero]

theorem Pg_add {g h : Gr p} (h1 : Pg g) (h2 : Pg h) : Pg (g + h) := by
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, rfl⟩ := h2
  exact ⟨a + b, (map_add _ _ _).symm⟩

/-- Among finitely many points there is one with the least entry. -/
theorem exists_low (F : Finset N) (x : N) (hx : e (p + e 0) ≤ x) :
    ∃ b, (b = x ∨ b ∈ F) ∧ (∃ g : Gr p, Df x b g ∧ Pg g) ∧ ∀ y ∈ F, ∀ g : Gr p, Df y b g → Pg g := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨x, Or.inl rfl, ⟨0, Df_refl hx, 0, (map_zero _).symm⟩, by simp⟩
  | insert z F _ ih =>
    obtain ⟨b, hb, ⟨g, h1, h2⟩, h3⟩ := ih
    by_cases hz : ∃ h : Gr p, Df z b h ∧ ¬ Pg h
    · obtain ⟨h, h4, h5⟩ := hz
      have h6 : Pg (-h) := by
        obtain ⟨_, _, _, c, d, _, _, _, _, _, rfl⟩ := h4
        exact (Pg_total _ _).resolve_left h5
      refine ⟨z, Or.inr (Finset.mem_insert_self _ _), ⟨g + -h, h1.trans h4.symm, Pg_add h2 h6⟩, fun y hy k hk => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨0, by rw [Df_self hk, map_zero]⟩
      · have := Pg_add (h3 y hy _ (hk.trans h4)) h6
        rwa [add_neg_cancel_right] at this
    · refine ⟨b, hb.imp_right Finset.mem_insert_of_mem, ⟨g, h1, h2⟩, fun y hy k hk => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · by_contra h; exact hz ⟨k, hk, h⟩
      · exact h3 y hy k hk

/-- Nothing lies below a power. -/
theorem power_low {q y : N} (hq : p < q) {g : Gr p} (h : Df y (e q) g) : Pg g := by
  obtain ⟨a, b, t, c, d, ht, hc, hd, h1, h2, rfl⟩ := h
  have hle : e (p + e 0) ≤ e q := e_mono (succ_le hq)
  have h3 : t + d = e q := by
    have h4 : t + d ≤ e q := h2 ▸ le_left _ _
    refine le_antisymm h4 (not_lt.1 fun h5 => ?_)
    have h6 : b < e q := by
      refine lt_of_lt_of_eq (lt_right ?_) h2.symm
      exact (e_pos _).trans_le (ht.trans (le_right _ _))
    exact absurd (princ h6 h5) (h2 ▸ lt_irrefl _)
  have h7 : d = 0 := by
    have h8 : t = e q := by
      refine le_antisymm (h3 ▸ le_right _ _) (not_lt.1 fun h5 => ?_)
      exact absurd (princ h5 (hd.trans_le hle)) (h3 ▸ lt_irrefl _)
    rw [h8] at h3
    exact cancel (h3.trans (add_zero' _).symm)
  exact ⟨mk p c, by rw [h7, mk_zero (e_pos p), map_zero, sub_zero]⟩

/-- Entries at `p` for finitely many points. -/
theorem level (p : N) (F : Finset N) : ∃ f : N → D p, (∀ x, x < e (p + e 0) → f x = mk p x) ∧
    (∀ q, p < q → e q ∈ F → f (e q) = 0) ∧
    (∀ x ∈ F, ∀ v, x + v ∈ F → v < e (p + e 0) → f (x + v) = f x + mk p v) ∧
    ∀ u, ∀ v ∈ F, u + v ∈ F → e (p + e 0) ≤ v → f (u + v) = f v := by
  classical
  have h : ∀ x : N, ∃ a : D p, (x < e (p + e 0) → a = mk p x) ∧ (e (p + e 0) ≤ x →
      ∃ b, (b = x ∨ b ∈ F) ∧ Df x b (io a) ∧ ∀ y ∈ F, ∀ g : Gr p, Df y b g → Pg g) := by
    intro x
    rcases lt_or_ge x (e (p + e 0)) with hx | hx
    · exact ⟨mk p x, fun _ => rfl, fun h => absurd hx (not_lt.2 h)⟩
    · obtain ⟨b, hb, ⟨g, h1, a, rfl⟩, h3⟩ := exists_low F x hx
      exact ⟨a, fun h => absurd h (not_lt.2 hx), fun _ => ⟨b, hb, h1, h3⟩⟩
  choose f f1 f2 using h
  have key : ∀ x ∈ F, ∀ y ∈ F, e (p + e 0) ≤ x → e (p + e 0) ≤ y → ∀ g : Gr p, Df x y g →
      io (f x) = io (f y) + g := by
    intro x hx y hy hx' hy' g hg
    obtain ⟨b, hb, h1, h2⟩ := f2 x hx'
    obtain ⟨b', hb', h3, h4⟩ := f2 y hy'
    have hb : b ∈ F := hb.elim (fun h => h ▸ hx) id
    have hb' : b' ∈ F := hb'.elim (fun h => h ▸ hy) id
    -- the two lowest points agree
    have h5 := (h1.symm.trans hg).trans h3
    have h6 := Pg_zero (h4 b hb _ h5) (h2 b' hb' _ h5.symm)
    have h7 : g + io (f y) = io (f x) := by
      rw [add_assoc] at h6; exact (neg_add_eq_zero.1 h6).symm
    rw [← h7, add_comm]
  refine ⟨f, f1, fun q hq hF => ?_, fun x hx v hxv hv => ?_, fun u v hv huv h => ?_⟩
  · obtain ⟨b, hb, h1, _⟩ := f2 (e q) (e_mono (succ_le hq))
    have hb : b ∈ F := hb.elim (fun h => h ▸ hF) id
    have h2 := Pg_zero ⟨_, rfl⟩ (power_low hq h1.symm)
    exact io_inj (h2.trans (map_zero _).symm)
  · rcases lt_or_ge x (e (p + e 0)) with h | h
    · rw [f1 _ (princ h hv), f1 _ h, mk_add h hv]
    · refine io_inj ?_
      rw [key _ hxv x hx (h.trans (le_right _ _)) h _ (Df_add h hv), map_add]
  · refine io_inj ?_
    rw [key _ huv v hv (h.trans (le_left _ _)) h _ (Df_tail h), add_zero]

end level

/-! ### Entries as natural numbers -/

/-- The point `k`. -/
def num : ℕ → N
  | 0 => 0
  | k + 1 => num k + e 0

theorem num_lt (k : ℕ) : (num k : N) < e (0 + e 0) := by
  induction k with
  | zero => exact e_pos _
  | succ k ih => exact princ ih (e_mem 0)

theorem mk_num (k : ℕ) : mk (0 : N) (num k) = k • mk 0 (e 0) := by
  induction k with
  | zero => rw [zero_nsmul]; rfl
  | succ k ih =>
    rw [succ_nsmul, ← ih]; exact mk_add (num_lt k) (e_mem 0)

/-- **Entries of finitely many points as natural numbers.** -/
theorem numbers (F : Finset N) (K : ℕ) : ∃ n : N → N → ℕ,
    (∀ x p, x < e p → n x p = 0) ∧
    (∀ x, e x ∈ F → n (e x) x = 1 ∧ ∀ q, q ≠ x → n (e x) q = 0) ∧
    (∀ x ∈ F, ∀ v, x + v ∈ F → 0 < v → (∀ q, lead v < q → n (x + v) q = n x q) ∧
      n x (lead v) < n (x + v) (lead v) ∧
      ∀ k ≤ K, lead v = 0 → num k ≤ v → n x 0 + k ≤ n (x + v) 0) ∧
    ∀ x ∈ F, ∀ v ∈ F, x + v ∈ F → 0 < v → n (x + v) (lead v) = n x (lead v) + n v (lead v) ∧
      ∀ q, q < lead v → n (x + v) q = n v q := by
  classical
  choose f f1 f2 f3 f4 using fun p => level p F
  let S : (p : N) → Finset (D p) := fun p => F.image (f p) ∪
    ((Finset.range (K + 2)).image (fun k => k • mk p (e p)) ∪
      (F ×ˢ Finset.range (K + 2)).image fun q => f p q.1 + q.2 • mk p (e p))
  have hF : ∀ p, ∀ x ∈ F, f p x ∈ S p := fun p x hx =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have hU : ∀ p, ∀ k ≤ K + 1, k • mk p (e p) ∈ S p := fun p k hk => Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩))
  have hS : ∀ p, ∀ x ∈ F, ∀ k ≤ K + 1, f p x + k • mk p (e p) ∈ S p := fun p x hx k hk =>
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨(x, k), Finset.mem_product.2 ⟨hx, Finset.mem_range.2 (by omega)⟩, rfl⟩))
  choose n n0 n1 nlt nadd using fun p => RoadFoothillsSimplicial.approx (D := D p) D_nonneg
    D_diff (un_pos p) D_min (S p)
  have nU : ∀ p, ∀ k ≤ K + 1, n p (k • mk p (e p)) = k := by
    intro p k
    induction k with
    | zero => intro _; rw [zero_nsmul]; exact n0 p
    | succ k ih =>
      intro hk
      have h1 := nadd p _ (hU p k (by omega)) _ (hU p 1 (by omega)) _ (hU p (k + 1) hk)
        (by rw [one_nsmul, succ_nsmul])
      rw [ih (by omega), one_nsmul, n1 p] at h1
      exact h1.symm
  have small : ∀ x p, x < e p → f p x = 0 := fun x p h => by
    rw [f1 p x (h.trans (e_mem p)), mk_zero h]
  refine ⟨fun x p => n p (f p x), fun x p h => ?_, fun x hx => ⟨?_, fun q hq => ?_⟩,
    fun x hx v hxv hv => ⟨fun q hq => ?_, ?_, fun k hk hl hkv => ?_⟩,
    fun x hx v hvF hxv hv => ⟨?_, fun q hq => ?_⟩⟩
  · beta_reduce; rw [small x p h]; exact n0 p
  · beta_reduce; rw [f1 x _ (e_mem x)]; exact n1 x
  · beta_reduce
    rcases lt_or_gt_of_ne hq with h | h
    · rw [f2 q x h hx]; exact n0 q
    · rw [small _ q (e_lt _ _ h)]; exact n0 q
  · have h1 : v < e q := (lead_spec v hv).2.trans_le (e_mono (succ_le hq))
    beta_reduce; rw [f3 q x hx v hxv (h1.trans (e_mem q)), mk_zero h1, add_zero]
  · obtain ⟨h1, h2⟩ := lead_spec v hv
    refine nlt _ _ (hF _ x hx) _ (hF _ _ hxv) ?_
    rw [f3 _ x hx v hxv h2]
    exact lt_add_of_pos_right _ (mk_pos h2 h1)
  · obtain ⟨-, h2⟩ := lead_spec v hv
    rw [hl] at h2
    have h3 : f 0 x + k • mk 0 (e 0) ≤ f 0 (x + v) := by
      rw [f3 0 x hx v hxv h2, ← mk_num]
      exact add_le_add_right (mk_mono h2 hkv) _
    have h1 := nadd 0 _ (hF 0 x hx) _ (hU 0 k (by omega)) _ (hS 0 x hx k (by omega)) rfl
    rw [nU 0 k (by omega)] at h1
    beta_reduce
    rw [h1]
    rcases eq_or_lt_of_le h3 with h3 | h3
    · rw [h3]
    · exact (nlt 0 _ (hS 0 x hx k (by omega)) _ (hF 0 _ hxv) h3).le
  · have h2 := (lead_spec v hv).2
    refine (nadd _ _ (hF _ x hx) _ (hF _ v hvF) _ (hF _ _ hxv) ?_).symm
    rw [f3 _ x hx v hxv h2, f1 _ v h2]
  · beta_reduce
    rw [f4 q x v hvF hxv ((e_mono (succ_le hq)).trans (lead_spec v hv).1)]

end LogicUnity.CrossRepo.RoadFoothillsEntries

