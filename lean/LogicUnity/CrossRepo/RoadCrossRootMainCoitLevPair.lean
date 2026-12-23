import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevCalc

/-!
# Pairing in the levels of T, and closed ordinals below a regular cardinal

`pr a b`: the number of the pair (a, b), with `pi1`, `pi2` as inverses. Over a closed d all three have definable graphs
(`Fnc.pi1`, `Fnc.pi2`, `Fnc.pr`). The tactic `dfn hd` proves that a relation with bounded quantifiers is definable.

`exists_closed`: below an uncountable regular cardinal the closed ordinals that are limits of closed ordinals are cofinal.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

theorem exists_pr (a b : Ordinal.{u}) : ∃ p, Lim p ∧ pi1 p = a ∧ pi2 p = b := by
  let κ := Order.succ (max (max a.card b.card) ℵ₀)
  have o (x : Ordinal.{u}) (h : x.card ≤ max (max a.card b.card) ℵ₀) : x < κ.ord :=
    lt_ord.mpr (h.trans_lt (Order.lt_succ _))
  obtain ⟨p, -, h⟩ := (closed_card (κ := κ) ((le_max_right _ _).trans_lt (Order.lt_succ _))).pair
    (o a ((le_max_left _ _).trans (le_max_left _ _))) (o b ((le_max_right _ _).trans (le_max_left _ _)))
  exact ⟨p, h⟩

/-- **The number of the pair (a, b).** -/
noncomputable def pr (a b : Ordinal.{u}) : Ordinal.{u} := (exists_pr a b).choose

theorem lim_pr (a b : Ordinal.{u}) : Lim (pr a b) := (exists_pr a b).choose_spec.1
@[simp] theorem pi1_pr (a b : Ordinal.{u}) : pi1 (pr a b) = a := (exists_pr a b).choose_spec.2.1
@[simp] theorem pi2_pr (a b : Ordinal.{u}) : pi2 (pr a b) = b := (exists_pr a b).choose_spec.2.2

theorem pr_unique {p a b : Ordinal.{u}} (h : Lim p) (h1 : pi1 p = a) (h2 : pi2 p = b) : p = pr a b := by
  refine g_inj h (lim_pr a b) ?_
  have k {q : Ordinal.{u}} (hq : Lim q) : g q = (pi1 q, pi2 q) := by rw [pi1, pi2, if_pos hq, if_pos hq]
  rw [k h, k (lim_pr a b), h1, h2, pi1_pr, pi2_pr]

theorem pr_inj {a b a' b' : Ordinal.{u}} (h : pr a b = pr a' b') : a = a' ∧ b = b' := by
  have h1 := congrArg pi1 h
  have h2 := congrArg pi2 h
  simp only [pi1_pr, pi2_pr] at h1 h2
  exact ⟨h1, h2⟩

theorem Closed.pr {d : Ordinal.{u}} (h : Closed d) {a b : Ordinal.{u}} (ha : a < d) (hb : b < d) :
    MainCoitPart.pr a b < d := by
  obtain ⟨p, hp, lp, h1, h2⟩ := h.pair ha hb
  exact pr_unique lp h1 h2 ▸ hp

/-- The first entry is smaller than the number. -/
theorem pi1_lt {p : Ordinal.{u}} (h : Lim p) : pi1 p < p := by
  refine (pi1_le p).lt_of_ne fun e => ?_
  have h0 : 0 < p := pos_iff_ne_zero.mpr ((lim_iff p).mp h).1
  have e1 : (g p).1 = p := by rw [pi1, if_pos h] at e; exact e
  obtain ⟨m, hm, -, e2⟩ := g_min (l := p) (p := (0, p)) ((key_lt _ _).mpr (.inr ⟨by
    rw [ml_iff, e1]; simp [(g_le p).2], .inl (by rw [e1]; exact h0)⟩))
  have := (g_le m).2
  rw [e2] at this
  exact absurd hm (not_lt.mpr this)

theorem pr_left (a b : Ordinal.{u}) : a < pr a b := by simpa using pi1_lt (lim_pr a b)

/-! ### Definability of the pairing -/

section Def
variable {N : Set (Set Ordinal.{u})} {d : Ordinal.{u}} {n : ℕ} {f h : (Fin n → Iio d) → Ordinal.{u}}

theorem Closed.zero (hd : Closed d) : 0 < d := pos_iff_ne_zero.mpr ((lim_iff d).mp hd.1).1
theorem Closed.nat (hd : Closed d) {x : Ordinal.{u}} (hx : x < d) (k : ℕ) : x + k < d := lim_add hd.1 hx k

theorem Fnc.succ (hd : Closed d) (hf : Fnc N d n f) : Fnc N d n fun v => f v + 1 := by
  refine Fnc.app1 (F := fun x => x + 1) ?_ (fun x hx => by simpa using hd.nat hx 1) hf
  refine (Dt.and (Dt.lt (.proj 1 fun _ => rfl) (.proj 0 fun _ => rfl)) (Dt.not (Dt.exB (Q := fun v x => (v 1).1 < x)
    (.proj 0 fun _ => rfl) (Dt.lt (.proj 1 fun _ => rfl) (.proj (Fin.last 2) fun _ => rfl))))).congr fun v => ?_
  rw [← Order.succ_eq_add_one]
  constructor
  · intro e
    rw [e]
    exact ⟨Order.lt_succ _, fun ⟨x, h1, h2⟩ => absurd (Order.lt_succ_iff.mp h1) (not_le.mpr h2)⟩
  · rintro ⟨h1, h2⟩
    refine le_antisymm (not_lt.mp fun c => h2 ⟨_, c, Order.lt_succ _⟩) (Order.succ_le_of_lt h1)

theorem Fnc.max (hf : Fnc N d n f) (hh : Fnc N d n h) : Fnc N d n fun v => max (f v) (h v) := by
  refine Fnc.app2 (F := fun x y => Max.max x y) ?_ (fun x hx y hy => max_lt hx hy) hf hh
  refine (Dt.or (Dt.and (Dt.lt (.proj 1 fun _ => rfl) (.proj 2 fun _ => rfl)) (Dt.eq (.proj 0 fun _ => rfl)
    (.proj 2 fun _ => rfl))) (Dt.and (Dt.not (Dt.lt (.proj 1 fun _ => rfl) (.proj 2 fun _ => rfl)))
    (Dt.eq (.proj 0 fun _ => rfl) (.proj 1 fun _ => rfl)))).congr fun v => ?_
  rcases lt_or_ge (v 1).1 (v 2).1 with c | c
  · simp [max_eq_right c.le, c]
  · simp [max_eq_left c, not_lt.mpr c]

theorem dt_lim (hf : Fnc N d n f) (h0 : 0 < d) : Dt N d n fun v => Lim (f v) := by
  refine Dt.sub1 (R := fun x => Lim x) ?_ hf
  refine (Dt.and (Dt.lt (.const h0) (.proj 0 fun _ => rfl)) (Dt.allB (Q := fun v y => ∃ z, z < (v 0).1 ∧ y < z)
    (.proj 0 fun _ => rfl) (Dt.exB (Q := fun v z => (v 1).1 < z) (.proj 0 fun _ => rfl)
    (Dt.lt (.proj 1 fun _ => rfl) (.proj (Fin.last 2) fun _ => rfl))))).congr fun v => ?_
  change Der 1 _ ↔ _
  simp only [Der]
  constructor
  · rintro ⟨⟨y, hy⟩, k⟩
    exact ⟨pos_of_gt hy, fun y hy => let ⟨z, h1, h2, _⟩ := k y hy; ⟨z, h1, h2⟩⟩
  · rintro ⟨h, k⟩
    exact ⟨⟨0, h⟩, fun y hy => let ⟨z, h1, h2⟩ := k y hy; ⟨z, h1, h2, y, h2⟩⟩

theorem dt_entry (hd : Closed d) (i : ℕ) {F : Ordinal.{u} → Ordinal.{u}} (h1 : ∀ p, Lim p → T N (p + i) = Iio (F p))
    (h2 : ∀ p, ¬ Lim p → F p = 0)
    (hp : Fnc N d 2 fun v => (v 1).1 + i) : Dt N d 2 fun v => (v 0).1 = F (v 1).1 := by
  refine (Dt.or (Dt.and (dt_lim (.proj 1 fun _ => rfl) hd.zero) (Dt.allD (Q := fun v y => y < (v 0).1 ↔ y ∈ T N ((v 1).1 + i))
    (Dt.iff (Dt.lt (.proj (Fin.last 2) fun _ => rfl) (.proj 0 fun _ => rfl)) (Dt.mem (.proj (Fin.last 2) fun _ => rfl)
      hp.init)))) (Dt.and (Dt.not (dt_lim (.proj 1 fun _ => rfl) hd.zero))
        (Dt.eq (.proj 0 fun _ => rfl) (.const hd.zero)))).congr fun v => ?_
  by_cases l : Lim (v 1).1
  · simp only [l, true_and, not_true_eq_false, false_and, or_false, h1 _ l, mem_Iio]
    constructor
    · intro e x _; rw [e]
    · intro k
      refine le_antisymm (not_lt.mp fun c => ?_) (not_lt.mp fun c => ?_)
      · exact lt_irrefl _ ((k _ (c.trans (v 0).2)).mp c)
      · exact lt_irrefl _ ((k _ (v 0).2).mpr c)
  · simp only [l, false_and, not_false_eq_true, true_and, false_or, h2 _ l]

theorem Fnc.pi1 (hd : Closed d) (hf : Fnc N d n f) : Fnc N d n fun v => pi1 (f v) := by
  refine Fnc.app1 (dt_entry hd 2 (fun p l => ?_) (fun p l => ?_) ?_) (fun x hx => (pi1_le x).trans_lt hx) hf
  · rw [(good p l).1, MainCoitPart.pi1, if_pos l]
  · rw [MainCoitPart.pi1, if_neg l]
  · have := Fnc.succ hd (Fnc.succ hd (.proj (N := N) (d := d) (1 : Fin 2) fun _ => rfl))
    convert this using 2
    rw [add_assoc, one_add_one_eq_two]; rfl

theorem Fnc.pi2 (hd : Closed d) (hf : Fnc N d n f) : Fnc N d n fun v => pi2 (f v) := by
  refine Fnc.app1 (dt_entry hd 3 (fun p l => ?_) (fun p l => ?_) ?_) (fun x hx => (pi2_le x).trans_lt hx) hf
  · rw [(good p l).2, MainCoitPart.pi2, if_pos l]
  · rw [MainCoitPart.pi2, if_neg l]
  · have := Fnc.succ hd (Fnc.succ hd (Fnc.succ hd (.proj (N := N) (d := d) (1 : Fin 2) fun _ => rfl)))
    convert this using 2
    rw [add_assoc, add_assoc, one_add_one_eq_two]
    norm_num

theorem Fnc.pr (hd : Closed d) (hf : Fnc N d n f) (hh : Fnc N d n h) : Fnc N d n fun v => pr (f v) (h v) := by
  refine Fnc.app2 (F := MainCoitPart.pr) ?_ (fun x hx y hy => hd.pr hx hy) hf hh
  refine (Dt.and (dt_lim (.proj 0 fun _ => rfl) hd.zero) (Dt.and (Dt.eq (Fnc.pi1 hd (.proj 0 fun _ => rfl))
    (.proj 1 fun _ => rfl)) (Dt.eq (Fnc.pi2 hd (.proj 0 fun _ => rfl)) (.proj 2 fun _ => rfl)))).congr fun v => ?_
  exact ⟨fun e => by rw [e]; exact ⟨lim_pr _ _, pi1_pr _ _, pi2_pr _ _⟩, fun ⟨h1, h2, h3⟩ => pr_unique h1 h2 h3⟩

end Def

/-- Proves that a relation with bounded quantifiers is definable over a closed level. -/
macro "dfn " hd:term : tactic => `(tactic| repeat' first
  | assumption
  | with_reducible exact Dt.const _
  | with_reducible apply Dt.iff
  | with_reducible apply Dt.and
  | with_reducible apply Dt.or
  | with_reducible apply Dt.not
  | with_reducible apply Dt.allD
  | with_reducible apply Dt.exD
  | with_reducible apply Dt.allB
  | with_reducible apply Dt.exB
  | with_reducible apply Dt.imp
  | with_reducible apply Dt.eq
  | with_reducible apply Dt.lt
  | with_reducible apply Dt.mem
  | with_reducible apply Dt.big
  | with_reducible apply Fnc.pi1 $hd
  | with_reducible apply Fnc.pi2 $hd
  | with_reducible apply Fnc.pr $hd
  | with_reducible apply Fnc.max
  | with_reducible exact Fnc.const (by assumption)
  | exact Fnc.proj _ fun _ => rfl)

example {N : Set (Set Ordinal.{u})} {d c : Ordinal.{u}} (hd : Closed d) (hc : c < d) : Dt N d 2 fun v =>
    ∀ x, x < d → (∃ y, y < pi1 x ∧ pr y (v 0).1 ∈ T N (v 1).1) → ¬ max x (v 1).1 = c := by
  dfn hd

/-! ### Closed ordinals below a regular cardinal -/

section Regular
variable {κ : Cardinal.{u}} (r : κ.IsRegular) (h : ℵ₀ < κ)
include r

/-- Fewer than κ ordinals below κ have a bound below κ. -/
theorem bound {D : Ordinal.{u}} (hD : D < κ.ord) (f : Ordinal.{u} → Ordinal.{u}) (hf : ∀ x < D, f x < κ.ord) :
    ∃ s < κ.ord, ∀ x < D, f x ≤ s := by
  have key : ⨆ i : D.ToType, f (ToType.mk.symm i).1 < κ.ord := by
    refine iSup_lt_of_lt_cof ?_ fun i => hf _ (ToType.mk.symm i).2
    rw [r.cof_ord, mk_toType]; exact lt_ord.mp hD
  refine ⟨_, key, fun x hx => ?_⟩
  have := Ordinal.le_iSup (fun i : D.ToType => f (ToType.mk.symm i).1) (ToType.mk ⟨x, hx⟩)
  simpa using this

include h

/-- An ordinal closed under a function. -/
theorem close {F : Ordinal.{u} → Ordinal.{u}} (hF : ∀ x < κ.ord, x < F x ∧ F x < κ.ord) {a : Ordinal.{u}}
    (ha : a < κ.ord) : ∃ d, a < d ∧ d < κ.ord ∧ ∀ x < d, ∃ c, x < c ∧ c < d ∧ F c < d := by
  let c (n : ℕ) : Ordinal.{u} := F^[n] a
  have cs (n : ℕ) : c (n+1) = F (c n) := Function.iterate_succ_apply' F n a
  have ck (n : ℕ) : c n < κ.ord := by
    induction n with
    | zero => exact ha
    | succ n ih => rw [cs]; exact (hF _ ih).2
  have cm (n : ℕ) : c n < c (n+1) := by rw [cs]; exact (hF _ (ck n)).1
  have o : (ω : Ordinal.{u}) < κ.ord := by rw [← ord_aleph0]; exact ord_lt_ord.mpr h
  obtain ⟨s, hs, hb⟩ := bound r o (fun x => ⨆ n : {n : ℕ // (n : Ordinal.{u}) = x}, c n.1) fun x hx => by
    obtain ⟨n, rfl⟩ := lt_omega0.mp hx
    have : Unique {m : ℕ // (m : Ordinal.{u}) = n} := ⟨⟨⟨n, rfl⟩⟩, fun m => Subtype.ext (by exact_mod_cast m.2)⟩
    rw [ciSup_unique]
    exact ck _
  have le (n : ℕ) : c n ≤ s := by
    have := hb n (natCast_lt_omega0 n)
    have u : Unique {m : ℕ // (m : Ordinal.{u}) = n} := ⟨⟨⟨n, rfl⟩⟩, fun m => Subtype.ext (by exact_mod_cast m.2)⟩
    rw [ciSup_unique] at this
    have e : (default : {m : ℕ // (m : Ordinal.{u}) = n}) = ⟨n, rfl⟩ := Subsingleton.elim _ _
    rwa [e] at this
  have bd : BddAbove (range c) := ⟨s, by rintro _ ⟨n, rfl⟩; exact le n⟩
  have lt (n : ℕ) : c n < ⨆ n, c n := (cm n).trans_le (le_ciSup bd (n+1))
  refine ⟨⨆ n, c n, lt 0, (ciSup_le le).trans_lt hs, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hx
  exact ⟨c n, hn, lt n, by rw [← cs]; exact lt _⟩

theorem lt_closed {a : Ordinal.{u}} (ha : a < κ.ord) : ∃ d, a < d ∧ d < κ.ord ∧ Closed d := by
  have hκ := closed_card h
  have step (x : Ordinal.{u}) (hx : x < κ.ord) : ∃ y, x < y ∧ y < κ.ord ∧ ∀ a < x, ∀ b < x, pr a b < y := by
    have h1 (a : Ordinal.{u}) (ha : a < x) := bound r hx (fun b => pr a b) fun b hb => hκ.pr (ha.trans hx) (hb.trans hx)
    choose! s s1 s2 using h1
    obtain ⟨t, t1, t2⟩ := bound r hx s s1
    refine ⟨max x t + 1, ?_, by simpa using hκ.nat (max_lt hx t1) 1, fun a ha b hb => ?_⟩
    · exact (le_max_left _ _).trans_lt (lt_add_of_pos_right _ one_pos)
    · exact ((s2 a ha b hb).trans ((t2 a ha).trans (le_max_right _ _))).trans_lt (lt_add_of_pos_right _ one_pos)
  choose! F F1 F2 F3 using step
  obtain ⟨d, d1, d2, d3⟩ := close r h (F := F) (fun x hx => ⟨F1 x hx, F2 x hx⟩) ha
  refine ⟨d, d1, d2, (lim_iff d).mpr ⟨(pos_of_gt d1).ne', ?_⟩, fun a ha b hb => ?_⟩
  · refine isSuccPrelimit_iff_omega0_dvd.mp (Order.isSuccPrelimit_iff_succ_lt.mpr fun x hx => ?_)
    obtain ⟨c, c1, c2, -⟩ := d3 x hx
    exact (Order.succ_le_of_lt c1).trans_lt c2
  · obtain ⟨c, c1, c2, c3⟩ := d3 _ (max_lt ha hb)
    refine ⟨pr a b, (F3 c (c2.trans d2) a ((le_max_left _ _).trans_lt c1) b ((le_max_right _ _).trans_lt c1)).trans c3,
      lim_pr a b, ?_⟩
    have l := lim_pr a b
    have e1 := pi1_pr a b
    have e2 := pi2_pr a b
    rw [pi1, if_pos l] at e1
    rw [pi2, if_pos l] at e2
    exact Prod.ext e1 e2

/-- **Closed limits of closed ordinals are cofinal below κ.** -/
theorem exists_closed {a : Ordinal.{u}} (ha : a < κ.ord) :
    ∃ d, a < d ∧ d < κ.ord ∧ Closed d ∧ ∀ x < d, ∃ c, x < c ∧ c < d ∧ Closed c := by
  have step (x : Ordinal.{u}) (hx : x < κ.ord) := lt_closed r h hx
  choose! F F1 F2 F3 using step
  obtain ⟨d, d1, d2, d3⟩ := close r h (F := F) (fun x hx => ⟨F1 x hx, F2 x hx⟩) ha
  have k (x : Ordinal.{u}) (hx : x < d) : ∃ c, x < c ∧ c < d ∧ Closed c := by
    obtain ⟨c, c1, c2, c3⟩ := d3 x hx
    exact ⟨F c, c1.trans (F1 c (c2.trans d2)), c3, F3 c (c2.trans d2)⟩
  refine ⟨d, d1, d2, ⟨(lim_iff d).mpr ⟨(pos_of_gt d1).ne', ?_⟩, fun a ha b hb => ?_⟩, k⟩
  · refine isSuccPrelimit_iff_omega0_dvd.mp (Order.isSuccPrelimit_iff_succ_lt.mpr fun x hx => ?_)
    obtain ⟨c, c1, c2, -⟩ := k x hx
    exact (Order.succ_le_of_lt c1).trans_lt c2
  · obtain ⟨c, c1, c2, c3⟩ := k _ (max_lt ha hb)
    obtain ⟨p, p1, p2⟩ := c3.2 a ((le_max_left _ _).trans_lt c1) b ((le_max_right _ _).trans_lt c1)
    exact ⟨p, p1.trans c2, p2⟩

end Regular
end LogicUnity.CrossRepo.MainCoitPart
