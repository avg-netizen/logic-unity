import LogicUnity.CrossRepo.RoadFoothillBaseMove

/-!
# Rule M over the ordinals: values and free positions of a block, limit or not

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

`Lb a` is the least upper bound of the powers `ω ^ c`, `c < a`: the labels `x < Lb a` are those that have a code below `ω ^ a`. `St a = ω ^ a + Lb a`
is the first point behind the values of the block `a` (`y * 2` if `y = ω ^ a` is a limit of powers).

* `val_tied`: the points `ω ^ a + x`, `0 < x < Lb a`, reach nothing.
* `st_next`: `St a` reaches the next point. So a pair `u < u'` with `u ≤₁ u'` in the block shows that `u` lies behind the values (`behind`).
* `pos_iff`: `≤₁` between positions `St a + d`, `d > 0`, is that of the order alone.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Zone

open Ordinal
open Jump (Cp ResP Gr)
open Region (refl le trans)
open Label (LimP labM labM_le labM_code copy_on)
open Free
open Move (pt pt_lt pt_eq pt_pow lab_pt exists_name pt_ge)
open RoadFoothillsPlaceMod (All)
open RoadFoothillsRule (O add_pow pow_mono pow_lt)

noncomputable def Lb (a : O) : O := ⨆ c : Set.Iio a, ω ^ c.1

noncomputable def St (a : O) : O := ω ^ a + Lb a

variable {a b x : O} {R : O → O → Prop}

theorem lt_Lb : x < Lb a ↔ ∃ c < a, x < ω ^ c := by
  rw [Lb, Ordinal.lt_iSup_iff]
  exact ⟨fun ⟨c, h⟩ => ⟨c.1, c.2, h⟩, fun ⟨c, h1, h2⟩ => ⟨⟨c, h1⟩, h2⟩⟩

theorem Lb_le : Lb a ≤ ω ^ a := le_of_not_gt fun h => by
  obtain ⟨c, h1, h2⟩ := lt_Lb.1 h
  exact (pow_lt h1).not_gt h2

theorem Lb_mono (h : a ≤ b) : Lb a ≤ Lb b := le_of_not_gt fun k => by
  obtain ⟨c, h1, h2⟩ := lt_Lb.1 k
  exact lt_irrefl _ (lt_Lb.2 ⟨c, h1.trans_le h, h2⟩)

theorem Lb_pos (ha : 1 ≤ a) : 0 < Lb a := lt_Lb.2 ⟨0, zero_lt_one.trans_le ha, opow_pos _ omega0_pos⟩

theorem Lb_lim (ha : 1 < a) (h : x < Lb a) : x + 1 < Lb a := by
  obtain ⟨c, h1, h2⟩ := lt_Lb.1 h
  rcases eq_or_ne c 0 with rfl | c0
  · have : x = 0 := by simpa [Order.lt_one_iff] using h2
    subst this
    exact lt_Lb.2 ⟨1, ha, by simp⟩
  · exact lt_Lb.2 ⟨c, h1, add_pow h2 (by simpa using pow_lt (pos_iff_ne_zero.2 c0))⟩

theorem St_gt (ha : 1 ≤ a) : ω ^ a < St a := lt_add_of_pos_right _ (Lb_pos ha)

theorem St_next : St a + x < ω ^ (a + 1) ↔ x < ω ^ (a + 1) := by
  have h : St a < ω ^ (a + 1) := add_pow (pow_lt (lt_add_one a)) (Lb_le.trans_lt (pow_lt (lt_add_one a)))
  exact ⟨fun q => le_add_self.trans_lt q, fun q => add_pow h q⟩

/-- The labels of the points below `ω ^ a`. -/
theorem lab_lt (ha : 1 ≤ a) (h : x < ω ^ a) : labM x < Lb a := by
  rcases eq_or_ne x 0 with rfl | x0
  · rw [le_antisymm (labM_le 0) zero_le]; exact Lb_pos ha
  obtain ⟨b, k, r, hk, hr, rfl⟩ := exists_name x0
  have ba : b < a := (opow_lt_opow_iff_right one_lt_omega0).1 ((pt_ge hk).trans_lt h)
  rw [lab_pt hk hr]
  split_ifs
  · exact lt_Lb.2 ⟨b, ba, hr⟩
  · exact Lb_pos ha

/-- A label below `Lb a` has a code below `ω ^ a`. -/
theorem has_code (h : x < ω ^ b) (ba : b < a) : ω ^ b * 2 + x < ω ^ a :=
  (mul_lt 2 (h.trans (pow_lt (lt_add_one b)))).trans_le (pow_mono (Order.add_one_le_of_lt ba))

/-- **A value reaches nothing.** -/
theorem val_tied (h : ResP (Gr Label.Pow fun x y => y + labM x) R) (ha : 1 ≤ a) (x0 : 0 < x) (hx : x < Lb a) {q : O} (k : R (ω ^ a + x) q) : q = ω ^ a + x := by
  obtain ⟨c, h1, h2⟩ := lt_Lb.1 hx
  have := value_tied h (x := ω ^ c * 2 + x) (pow_mem ha) (has_code h2 h1) (by rw [labM_code h2]; exact x0) (q := q)
  rw [labM_code h2] at this
  exact this k

/-- **The first point behind the values reaches the next one.** -/
theorem st_next (h : ResP (Gr Label.Pow fun x y => y + labM x) R) (ha : 1 < a) : R (St a) (St a + 1) := by
  classical
  have l2 := St_gt ha.le
  have l3 : St a < ω ^ (a + 1) := by have := (St_next (a := a) (x := 0)).2 (opow_pos _ omega0_pos); rwa [add_zero] at this
  have lim : ∀ s < St a, ∃ s' < St a, s < s' := fun s hs => by
    rcases lt_or_ge s (ω ^ a) with q | q
    · exact ⟨_, l2, q⟩
    · obtain ⟨r, rfl⟩ := exists_add_of_le q
      exact ⟨ω ^ a + (r + 1), (add_lt_add_iff_left _).2 (Lb_lim ha ((add_lt_add_iff_left _).1 hs)), (add_lt_add_iff_left _).2 (lt_add_one r)⟩
  refine replace h fun A _ z => ?_
  obtain ⟨t, t1, -, t2, t3, t4⟩ := settle h ((opow_pos _ omega0_pos).trans l2) lim z (fun a' => ω ^ a + if labM (z a') < Lb a then labM (z a') else 0) (fun a' => by
    refine (add_lt_add_iff_left _).2 ?_
    split_ifs with q
    exacts [q, Lb_pos ha.le])
  obtain ⟨d, d1, d2⟩ : ∃ d < St a, t < d ∧ ω ^ a < d := by
    obtain ⟨d, d1, d2⟩ := lim _ (max_lt t1 l2)
    exact ⟨d, d1, (le_max_left _ _).trans_lt d2, (le_max_right _ _).trans_lt d2⟩
  have zd : ∀ a', z a' < St a → z a' < d := fun a' q => (t3 a' q).trans d2.1
  refine ⟨d, d1, zd, fun a' q => t4 a' q d d2.1.le d1, fun i j k H N => ?_⟩
  have key : ∀ c, ω ^ a < c → c ≤ St a → (∀ a', z a' < St a → z a' < c) → (∀ a', labM (z a') < Lb a → ω ^ a + labM (z a') < c) →
      ¬ Gr Label.Pow (fun x y => y + labM x) (i.elim c z) (j.elim c z) (k.elim c z) := by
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
          have q3 : c = z b + labM (z u) := q3
          have q1 : z u < z b := q1
          rcases vb.eq_or_lt with e | l
          · have := lc u (lab_lt ha.le (e ▸ q1))
            rw [q3, e] at this
            exact lt_irrefl _ this
          · have := Label.pow_add (pow_mem ha.le) l (((labM_le _).trans_lt q1).trans l)
            rw [← q3] at this
            exact this.not_gt c1
  exact iff_of_false (key _ l2 le_rfl (fun _ q => q) fun a' q => (add_lt_add_iff_left _).2 q)
    (key d d2.2 d1.le zd fun a' q => by have := (t2 a').trans d2.1; rwa [if_pos q] at this)

/-- A point of the block that reaches a later point lies behind the values. -/
theorem behind (h : ResP (Gr Label.Pow fun x y => y + labM x) R) (ha : 1 ≤ a) {u u' : O} (h1 : ω ^ a < u) (h2 : u < u') (k : R u u') : St a ≤ u := by
  by_contra q
  obtain ⟨x, rfl⟩ := exists_add_of_le h1.le
  have x0 : 0 < x := (lt_add_iff_pos_right _).1 h1
  exact h2.ne' (val_tied h ha x0 ((add_lt_add_iff_left _).1 (not_le.1 q)) k)

/-- **Positions behind the values: the relation of the order alone.** -/
theorem pos_iff (h : ResP (Gr Label.Pow fun x y => y + labM x) R) (ha : 1 ≤ a) {d e : O} (d0 : 0 < d) (hd : d < ω ^ (a + 1)) (he : e < ω ^ (a + 1)) :
    R (St a + d) (St a + e) ↔ All 0 d e :=
  (free h ha (St_gt ha) (fun _ hx => (add_lt_add_iff_left _).2 (lab_lt ha hx)) labM_le d0 (St_next.2 hd) (St_next.2 he)).symm

/-- Behind the values the next power is reached from the multiples of `ε₀` only. -/
theorem pos_end (h : ResP (Gr Label.Pow fun x y => y + labM x) R) (ha : 1 ≤ a) {d : O} (d0 : 0 < d) (hd : d < ω ^ (a + 1)) :
    R (St a + d) (ω ^ (a + 1)) ↔ d % ε₀ = 0 :=
  free_end h ha (St_gt ha) (fun _ hx => (add_lt_add_iff_left _).2 (lab_lt ha hx)) labM_le d0 (St_next.2 hd)

end LogicUnity.CrossRepo.RoadFoothillBase.Zone
