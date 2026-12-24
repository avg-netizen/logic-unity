import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmsMap

/-!
# Which finite sets have a finite closed superset

* `stop_far`: the stop of a point x that is no multiple of ω: a point of `Hld y`, or the next point with ω·v = v.
* `hull_low`: **every finite set of points below ω^(ω+1) has a finite closed superset**, in every world. With `no_hull`: `hull_iff`: a finite set has one iff all its points are below ω^(ω+1).
* `loop_hull`: **if the points with ω·x = x are free, every finite set has a finite closed superset**, in every world.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb Right sm_lt)

set_option autoImplicit false
universe u

variable {α : Ordinal.{u}}

/-! ### The stops -/

/-- The next point with ω·v = v. -/
noncomputable def nxt (x : Ordinal.{u}) : Ordinal.{u} := nfp (fun v : Ordinal.{u} => ω * v) x

theorem nxt_fix (x : Ordinal.{u}) : ω * nxt x = nxt x := Ordinal.nfp_fp normal_om _
theorem le_nxt (x : Ordinal.{u}) : x ≤ nxt x := le_nfp _ _
theorem nxt_le {x f : Ordinal.{u}} (hf : ω * f = f) (l : x ≤ f) : nxt x ≤ f := nfp_le_fp normal_om.monotone l hf.le

/-- **The stop of a point that is no multiple of ω**, for both classes, if y does not keep it. -/
theorem stop_far {R : Iio α → Iio α → Iio α → Prop} (dn : ∀ x y z, GoE x y z → R x y z) (up : ∀ x y z, R x y z → GoL x y z) {x y s : Iio α} (hx : ∀ q, ω * q ≠ (x : Ordinal.{u}))
    (hn : ¬ Hld (y : Ordinal.{u}) x) (hs : StopBy R x y s) : Hld (y : Ordinal.{u}) s ∨ (s : Ordinal.{u}) = nxt x := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hs
  by_contra no
  push Not at no
  refine h3 (dn _ _ _ (go_far hx h1 (fun f hf a b => ?_) fun f hf a b => ?_))
  · -- a kept point stops x
    have fα : f < α := lt_of_le_of_lt b s.2
    have xf : x < ⟨f, fα⟩ := lt_of_le_of_ne a fun e => hn (by rw [e]; exact hf)
    have : s ≤ ⟨f, fα⟩ := h4 ⟨a, le_trans (show (⟨f, fα⟩ : Iio α) ≤ s from b) h2, fun k => by
      obtain ⟨σ, hσ, r, e1, e2⟩ := up _ _ _ k
      have := hσ xf
      rw [e1, held_fix hσ r e2 (f := ⟨f, fα⟩) hf] at this
      exact lt_irrefl _ this⟩
    exact no.1 (by rw [show (s : Ordinal.{u}) = f from le_antisymm this b]; exact hf)
  · have nα : nxt (x : Ordinal.{u}) < α := lt_of_le_of_lt ((nxt_le hf a).trans b) s.2
    have xn : x < ⟨nxt x, nα⟩ := lt_of_le_of_ne (le_nxt _) fun e => hx (nxt x) (by rw [nxt_fix]; exact (congrArg Subtype.val e).symm)
    have : s ≤ ⟨nxt x, nα⟩ := h4 ⟨le_nxt _, le_trans (show (⟨nxt x, nα⟩ : Iio α) ≤ s from (nxt_le hf a).trans b) h2, fun k => no_go_fixed (hx x) (nxt_fix _) xn (up _ _ _ k)⟩
    exact no.2 (le_antisymm this ((nxt_le hf a).trans b))

/-- A point that cannot go to the next point has it as its stop. -/
theorem stop_succ {R : Iio α → Iio α → Iio α → Prop} (self : ∀ x y, R x y x) {x y s : Iio α} (l : x < y) (hs : StopBy R x y s) (no : ∀ w : Iio α, (w : Ordinal.{u}) = x + 1 → ¬ R x y w) : (s : Ordinal.{u}) = x + 1 := by
  have le : (x : Ordinal.{u}) + 1 ≤ y := Order.succ_le_of_lt (show (x : Ordinal.{u}) < y from l)
  have wα := le.trans_lt y.2
  refine le_antisymm (hs.2 (show (⟨x + 1, wα⟩ : Iio α) ∈ _ from ⟨show (x : Ordinal.{u}) ≤ x + 1 from le_self_add, le, no ⟨x + 1, wα⟩ rfl⟩)) (Order.succ_le_of_lt ?_)
  exact lt_of_le_of_ne hs.1.1 fun e => hs.1.2.2 (by rw [← Subtype.ext e]; exact self x y)

/-- A kept point cannot go to the next one. -/
theorem no_go_held {x y : Iio α} (h : Hld (y : Ordinal.{u}) x) (w : Iio α) (hw : (w : Ordinal.{u}) = x + 1) : ¬ GoL x y w := by
  rintro ⟨σ, hσ, r, e1, e2⟩
  rw [held_fix hσ r e2 h, hw] at e1
  exact absurd e1 (ne_of_lt (lt_add_of_pos_right _ zero_lt_one))

theorem held_zero {f : Ordinal.{u}} {l : Ordinal.{u}} (hl : ω * l = l) (h : Hld l f) (le : f ≤ l) : f = l := by
  obtain ⟨d, i, hd, rfl⟩ := h
  have : d = l := le_antisymm hd.le (low_ge hl hd le_rfl)
  rw [this]; exact Function.iterate_fixed hl i

/-- What g + 1 keeps up to g is kept by g. -/
theorem held_succ {g f : Ordinal.{u}} (h : Hld (g + 1) f) (l : f ≤ g) : Hld g f := by
  obtain ⟨d, i, hd, rfl⟩ := h
  have key : ∀ d, Lwd (g + 1) d → d = g + 1 ∨ Lwd g d := by
    intro d h
    induction h with
    | base => exact Or.inl rfl
    | @pred k _ ih =>
      rcases ih with e | h
      · exact Or.inr (by rw [Order.succ_injective e]; exact Lwd.base)
      · exact Or.inr h.pred
    | @div p _ ih =>
      rcases ih with e | h
      · exact absurd e (om_succ _ _)
      · exact Or.inr h.div
  rcases key d hd with rfl | h
  · have : g + 1 ≤ (fun x : Ordinal.{u} => ω * x)^[i] (g + 1) := by
      induction i with
      | zero => exact le_rfl
      | succ i ih => rw [Function.iterate_succ_apply']; exact (ih ((le_om _).trans (by rwa [Function.iterate_succ_apply'] at l))).trans (le_om _)
    exact absurd (this.trans l) (not_le.mpr (lt_add_of_pos_right _ zero_lt_one))
  · exact ⟨d, i, h, rfl⟩

/-! ### Below ω^(ω+1) -/

theorem fix_lt {f : Ordinal.{u}} (h : ω * f = f) (l : f < ω ^ (ω + 1 : Ordinal.{u})) : ∃ n : ℕ, f = ω ^ (ω : Ordinal.{u}) * n := by
  obtain ⟨c, rfl⟩ := fix_iff.mp h
  rw [opow_add, opow_one] at l
  obtain ⟨n, rfl⟩ := lt_omega0.mp ((mul_lt_mul_iff_right₀ (pw_pos _)).mp l)
  exact ⟨n, rfl⟩

theorem fix_finite {y : Ordinal.{u}} (hy : y < ω ^ (ω + 1 : Ordinal.{u})) : {f : Ordinal.{u} | ω * f = f ∧ f ≤ y}.Finite := by
  have l : y / ω ^ (ω : Ordinal.{u}) < ω := (Ordinal.lt_mul_iff_div_lt (pw_pos _).ne').mp (by rwa [opow_add, opow_one] at hy)
  obtain ⟨m, hm⟩ := lt_omega0.mp l
  refine ((Set.finite_Iic m).image fun n : ℕ => ω ^ (ω : Ordinal.{u}) * (n : Ordinal.{u})).subset ?_
  rintro f ⟨h, le⟩
  obtain ⟨n, rfl⟩ := fix_lt h (le.trans_lt hy)
  refine ⟨n, ?_, rfl⟩
  have : (n : Ordinal.{u}) ≤ y / ω ^ (ω : Ordinal.{u}) := not_lt.mp fun k => absurd le (not_le.mpr ((Ordinal.lt_mul_iff_div_lt (pw_pos _).ne').mpr k))
  rw [hm] at this; exact Set.mem_Iic.mpr (by exact_mod_cast this)

/-- **Finitely many points with ω·x = x are kept by the maps that respect ω·ξ**, together with every point above them. -/
theorem fix_kept {σ : Iio α → Ordinal.{u}} (hσ : Mover σ) (r : ∀ x y : Iio α, ω * (x : Ordinal.{u}) = y → ω * σ x = σ y) {y : Iio α} (e : σ y = y) (fin : {f : Ordinal.{u} | ω * f = f ∧ f ≤ y}.Finite)
    {f : Iio α} (hf : ω * (f : Ordinal.{u}) = f) (l : f ≤ y) : σ f = f := by
  by_contra no
  have fin' : {v : Iio α | ω * (v : Ordinal.{u}) = v ∧ v ≤ y}.Finite := Set.Finite.preimage Subtype.val_injective.injOn fin
  obtain ⟨m, ⟨⟨m1, m2⟩, m3⟩, mx⟩ := Set.exists_max_image {v ∈ {v : Iio α | ω * (v : Ordinal.{u}) = v ∧ v ≤ y} | σ v ≠ v} id (fin'.subset (Set.sep_subset _ _)) ⟨f, ⟨hf, l⟩, no⟩
  have up : (m : Ordinal.{u}) < σ m := lt_of_le_of_ne (mover_ge hσ m) (Ne.symm m3)
  have le : σ m ≤ y := e ▸ hσ.monotone m2
  have mα := le.trans_lt y.2
  have k : σ ⟨σ m, mα⟩ = σ m := by
    by_contra q
    exact absurd (mx ⟨σ m, mα⟩ ⟨⟨r m m m1, le⟩, q⟩) (not_le.mpr up)
  have := hσ (show m < ⟨σ m, mα⟩ from up)
  rw [k] at this; exact lt_irrefl _ this

/-- What y keeps, up to y, with the points with ω·v = v. -/
def Kept (y f : Ordinal.{u}) : Prop := f ≤ y ∧ (Hld y f ∨ ω * f = f)

theorem Kept.trans {y t f : Ordinal.{u}} (h : Kept y t) (h' : Kept t f) : Kept y f := by
  refine ⟨h'.1.trans h.1, ?_⟩
  rcases h'.2 with a | a
  swap
  · exact Or.inr a
  rcases h.2 with b | b
  · exact Or.inl (b.trans a)
  · rw [held_zero b a h'.1]; exact Or.inr b

/-- **Finite closed supersets below ω^(ω+1).** -/
theorem hull_low {F : Set (Iio α)} (hF : F.Finite) (low : ∀ x ∈ F, (x : Ordinal.{u}) < ω ^ (ω + 1 : Ordinal.{u})) : ∃ A : Set (Iio α), A.Finite ∧ ClM GoE A ∧ F ⊆ A := by
  let G : Set Ordinal.{u} := insert 0 (Subtype.val '' F)
  have fG : G.Finite := (hF.image _).insert 0
  have lG : ∀ y ∈ G, y < ω ^ (ω + 1 : Ordinal.{u}) := by
    rintro y (rfl | ⟨x, hx, rfl⟩)
    exacts [pw_pos _, low x hx]
  let B : Set Ordinal.{u} := ⋃ y ∈ G, {f | Kept y f}
  have fB : B.Finite := fG.biUnion fun y hy => ((held_finite y).union (fix_finite (lG y hy))).subset fun f ⟨l, h⟩ => h.elim (fun h => Or.inl ⟨h, l⟩) fun h => Or.inr ⟨h, l⟩
  let A : Set (Iio α) := {x | (x : Ordinal.{u}) ∈ B ∪ (fun g => g + 1) '' B}
  have mB {y f : Ordinal.{u}} (hy : y ∈ G) (h : Kept y f) : f ∈ B := Set.mem_biUnion hy h
  have self (y : Ordinal.{u}) : Kept y y := ⟨le_rfl, Or.inl (held_self y)⟩
  -- what a point of A keeps lies in A, with the next points
  have down : ∀ t ∈ A, ∀ f : Ordinal.{u}, Kept t f → f ∈ B ∨ f = t := by
    rintro t (h | ⟨g, h, e⟩) f k
    · obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp h
      exact Or.inl (mB hy (Kept.trans h k))
    · obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp h
      have e : g + 1 = t := e
      rw [← e] at k ⊢
      rcases k.1.eq_or_lt with q | q
      · exact Or.inr q
      · have q := Order.lt_succ_iff.mp q
        exact Or.inl (mB hy (Kept.trans h ⟨q, k.2.imp (fun a => held_succ a q) id⟩))
  refine ⟨A, Set.Finite.preimage Subtype.val_injective.injOn (fB.union (fB.image _)), ⟨fun x hx => Or.inl (mB (Or.inl rfl) (by rw [hx]; exact self 0)), ?_⟩, fun x hx => Or.inl (mB (Or.inr ⟨x, hx, rfl⟩) (self _))⟩
  intro x hx t ht l s hs
  have kep {f : Iio α} (h : Kept (t : Ordinal.{u}) f) : f ∈ A := by
    rcases down t ht f h with h | h
    · exact Or.inl h
    · rw [Subtype.ext h]; exact ht
  by_cases v : ∃ q, ω * q = (x : Ordinal.{u})
  · obtain ⟨q, hq⟩ := v
    have e := stop_succ (R := GoE) go_self l hs fun w hw => no_go_succ hq hw
    rcases hx with h | ⟨g, h, k⟩
    · exact Or.inr ⟨x, h, e.symm⟩
    · exact absurd (hq.trans k.symm) (om_succ _ _)
  · push Not at v
    by_cases h : Hld (t : Ordinal.{u}) x
    · have e := stop_succ (R := GoE) go_self l hs fun w hw k => no_go_held h w hw k.goL
      rcases down t ht x ⟨l.le, Or.inl h⟩ with h | h
      · exact Or.inr ⟨x, h, e.symm⟩
      · exact absurd (Subtype.ext h) l.ne
    · rcases stop_far (R := GoE) (fun _ _ _ h => h) (fun _ _ _ h => h.goL) v h hs with k | k
      · exact kep ⟨hs.1.2.1, Or.inl k⟩
      · exact kep ⟨hs.1.2.1, Or.inr (by rw [k]; exact nxt_fix _)⟩

/-- **Exactly the finite sets below ω^(ω+1) have finite closed supersets.** -/
theorem hull_iff {F : Set (Iio α)} (hF : F.Finite) : (∃ A : Set (Iio α), A.Finite ∧ ClM GoE A ∧ F ⊆ A) ↔ ∀ x ∈ F, (x : Ordinal.{u}) < ω ^ (ω + 1 : Ordinal.{u}) := by
  refine ⟨fun ⟨A, fA, cA, sub⟩ x hx => ?_, hull_low hF⟩
  by_contra no
  exact no_hull cA (sub hx) (not_lt.mp no) fA

/-! ### Free loops -/

theorem fix_add {a b : Ordinal.{u}} (ha : ω * a = a) (hb : ω * b = b) : ω * (a + b) = a + b := by rw [mul_add, ha, hb]

theorem pw_fix {e : Ordinal.{u}} (h : ω ≤ e) : ω * ω ^ e = ω ^ e := by
  conv_lhs => rw [← opow_one ω]
  rw [← opow_mul, one_mul, ← opow_add, one_add_of_omega0_le h]

/-- The distance of two points with ω·v = v. -/
theorem fix_stp {l t : Ordinal.{u}} (hl : ω * l = l) (ht : ω * t = t) (lt : l < t) : ω ≤ log ω (t - l) ∧ ω * stp l t = stp l t := by
  have d : ω * (t - l) = t - l := by
    have := congrArg (fun v => ω * v) (Ordinal.add_sub_cancel_of_le lt.le)
    simp only [mul_add, hl, ht] at this
    rw [← this, Ordinal.add_sub_cancel]
    rw [← Ordinal.add_sub_cancel_of_le lt.le] at this
    simpa using (add_right_inj l).mp this
  have big : ω ≤ log ω (t - l) := by
    obtain ⟨c, hc⟩ := fix_iff.mp d
    have c0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact sub_pos' lt hc
    have : ω ^ (ω : Ordinal.{u}) ≤ t - l := by
      rw [hc]
      calc ω ^ (ω : Ordinal.{u}) = ω ^ (ω : Ordinal.{u}) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_right (Order.one_le_iff_ne_zero.mpr c0) _
    have := log_mono_right ω this
    rwa [log_opow one_lt_omega0] at this
  exact ⟨big, fix_add hl (pw_fix big)⟩

/-- **How far a free point goes**: a point l with ω·l = l goes everywhere below its usual stop, if y keeps no other point than from t on, ω·t = t. -/
theorem loop_go {l z y : Iio α} {t : Ordinal.{u}} (hl : ω * (l : Ordinal.{u}) = l) (ht : ω * t = t) (lt : (l : Ordinal.{u}) < t) (ty : t ≤ y) (lz : l ≤ z) (zs : (z : Ordinal.{u}) < stp l t) : GoL l y z := by
  classical
  obtain ⟨big, -⟩ := fix_stp hl ht lt
  have st : stp (l : Ordinal.{u}) t = l + ω ^ log ω (t - l) := rfl
  set e := log ω (t - (l : Ordinal.{u})) with he
  have le_t : stp (l : Ordinal.{u}) t ≤ t := stp_le lt
  have ly : (l : Ordinal.{u}) < y := lt.trans_le ty
  rcases big.eq_or_lt with e1 | e1
  · -- the next block
    rw [st, ← e1] at zs
    have L1 : ω * ((l : Ordinal.{u}) + ω ^ (ω : Ordinal.{u})) = l + ω ^ (ω : Ordinal.{u}) := fix_add hl (pw_fix le_rfl)
    have mv : ∀ v, (l : Ordinal.{u}) + 1 ≤ v → v < l + ω ^ (ω : Ordinal.{u}) → v < ω * v := by
      intro v a b
      refine lt_of_le_of_ne (le_om v) fun k => ?_
      have a' : (l : Ordinal.{u}) < v := Order.succ_le_iff.mp a
      have := (fix_stp hl k.symm a').1
      have := (add_le_add_right (opow_le_opow_right (a := ω) omega0_pos this) (l : Ordinal.{u})).trans (stp_le a')
      exact absurd b (not_lt.mpr this)
    have li : ∀ a : Ordinal.{u}, a < l + ω ^ (ω : Ordinal.{u}) → a + 1 < l + ω ^ (ω : Ordinal.{u}) := fun a h => by
      have := lim_L L1 h 1; simpa using this
    obtain ⟨τ, hτ, a1, a2, -, a4, -⟩ := far L1 ((l : Ordinal.{u}) + 1) l 0 ((z : Ordinal.{u}) + 1) (by rw [hl]; simp) (li _ (lt_add_pw _ _)) mv (add_le_add_left (show (l : Ordinal.{u}) ≤ z from lz) 1) (li _ zs)
    have t1 : τ (l + 1) = z + 1 := by simpa using a1 0
    have tl : τ l ≤ z := Order.lt_succ_iff.mp ((hτ.strict (lt_add_of_pos_right _ zero_lt_one)).trans_eq t1)
    refine ⟨fun v => if v = l then z else τ v, fun a b ab => ?_, fun a b k ne => ?_, if_pos rfl, ?_⟩
    · by_cases ea : a = l
      · subst ea
        dsimp only
        rw [if_pos rfl, if_neg ab.ne']
        exact (lt_add_of_pos_right _ zero_lt_one).trans_le (t1.symm.trans_le (hτ.strict.monotone (Order.succ_le_of_lt ab)))
      · by_cases eb : b = l
        · subst eb; dsimp only; rw [if_neg ea, if_pos rfl]; exact (hτ.strict ab).trans_le tl
        · simp only [if_neg ea, if_neg eb]; exact hτ.strict ab
    · have ea : a ≠ l := fun q => ne (Subtype.ext (by rw [← k, q, hl]))
      have eb : b ≠ l := fun q => ea (Subtype.ext ((mul_right_inj' omega0_ne_zero).mp (by rw [k, q, hl])))
      simp only [if_neg ea, if_neg eb]
      rw [← hτ.mul, k]
    · change (if y = l then _ else τ y) = _
      rw [if_neg (Subtype.coe_lt_coe.mp ly).ne']
      refine a4 _ (le_trans ?_ ty)
      rw [st, ← e1] at le_t; exact le_t
  · -- shift by blocks
    rw [st] at zs
    obtain ⟨r, hr⟩ := exists_add_of_le (show (l : Ordinal.{u}) ≤ z from lz)
    have r1 : r < ω ^ e := by rw [hr] at zs; exact (add_lt_add_iff_left _).mp zs
    set w := ω ^ (ω : Ordinal.{u}) * (r / ω ^ (ω : Ordinal.{u}) + 1) with hw
    have w1 : r < w := lt_mul_succ_div _ (pw_pos _).ne'
    have w2 : w < ω ^ e := by
      rw [hw, mul_add, mul_one]
      exact isPrincipal_add_omega0_opow e ((mul_div_le _ _).trans_lt r1) ((opow_lt_opow_iff_right one_lt_omega0).mpr e1)
    have fw : ω * (l + w) = l + w := fix_add hl (fix_mul _)
    have zw : (z : Ordinal.{u}) < l + w := by rw [hr]; exact (add_lt_add_iff_left _).mpr w1
    have sub {v : Ordinal.{u}} (h : (l : Ordinal.{u}) < v) : ω * (v - l) = ω * v - l := by
      conv_rhs => rw [← Ordinal.add_sub_cancel_of_le h.le, mul_add, hl, Ordinal.add_sub_cancel]
    refine ⟨fun v => if v < l then v else if v = l then z else l + w + (v - l), fun a b ab => ?_, fun a b k ne => ?_, by simp, ?_⟩
    · have ab' : (a : Ordinal.{u}) < b := ab
      by_cases a1 : a < l
      · by_cases b1 : b < l
        · simp only [if_pos a1, if_pos b1]; exact ab
        · by_cases b2 : b = l
          · simp only [if_pos a1, if_neg b1, if_pos b2]; exact lt_of_lt_of_le a1 lz
          · simp only [if_pos a1, if_neg b1, if_neg b2]; exact (show (a : Ordinal.{u}) < l from a1).trans_le (le_self_add.trans le_self_add)
      · have la : l ≤ a := not_lt.mp a1
        have lb : l < b := la.trans_lt ab
        by_cases a2 : a = l
        · simp only [if_neg a1, if_pos a2, if_neg lb.not_gt, if_neg lb.ne']; exact zw.trans_le le_self_add
        · simp only [if_neg a1, if_neg a2, if_neg lb.not_gt, if_neg lb.ne']
          refine (add_lt_add_iff_left _).mpr ?_
          rw [← add_lt_add_iff_left (l : Ordinal.{u}), Ordinal.add_sub_cancel_of_le (show (l : Ordinal.{u}) ≤ a from la), Ordinal.add_sub_cancel_of_le (show (l : Ordinal.{u}) ≤ b from lb.le)]
          exact ab'
    · have ea : a ≠ l := fun q => ne (Subtype.ext (by rw [← k, q, hl]))
      rcases lt_or_gt_of_ne ea with a1 | a1
      · have b1 : b < l := Subtype.coe_lt_coe.mp (by rw [← k, ← hl]; exact mulS a1)
        simp only [if_pos a1, if_pos b1]; exact k
      · have b1 : l < b := Subtype.coe_lt_coe.mp (by rw [← k, ← hl]; exact mulS a1)
        simp only [if_neg a1.not_gt, if_neg a1.ne', if_neg b1.not_gt, if_neg b1.ne']
        rw [mul_add, fw, sub a1, k]
    · have b1 : l < y := ly
      change (if y < l then _ else if y = l then _ else l + w + (y - l) : Ordinal.{u}) = _
      rw [if_neg b1.not_gt, if_neg b1.ne', add_assoc]
      have : ω ^ e ≤ (y : Ordinal.{u}) - l := by
        rw [← add_le_add_iff_left (l : Ordinal.{u}), Ordinal.add_sub_cancel_of_le ly.le]; exact le_t.trans ty
      rw [pw_absorb w2 this, Ordinal.add_sub_cancel_of_le ly.le]

/-- Each point keeps the last point with ω·v = v up to it. -/
theorem last_fix (t : Ordinal.{u}) : ∃ l, ω * l = l ∧ l ≤ t ∧ Lwd t l ∧ ∀ f, ω * f = f → f ≤ t → f ≤ l := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    by_cases h : ω * t = t
    · exact ⟨t, h, le_rfl, Lwd.base, fun _ _ l => l⟩
    · obtain ⟨p, i, e⟩ := exists_floor t
      have low : Lwd t p := by
        have key : ∀ i : ℕ, Lwd (ω * p + i) (ω * p) := by
          intro i
          induction i with
          | zero => simpa using (Lwd.base : Lwd (ω * p) (ω * p))
          | succ i ih => exact Lwd.trans (Lwd.pred (by rw [add_assoc, ← Nat.cast_succ]; exact Lwd.base)) ih
        rw [e]; exact (key i).div
      rcases low.le.eq_or_lt with q | q
      · exact absurd (le_antisymm (by conv_rhs => rw [e, q]
                                      exact le_self_add) (le_om t)) h
      · obtain ⟨l, h1, h2, h3, h4⟩ := ih p q
        refine ⟨l, h1, h2.trans q.le, low.trans h3, fun f hf le => h4 f hf ?_⟩
        by_contra k
        have : ω * p + i < ω * f := add_lt_om (not_le.mp k) i
        rw [hf, ← e] at this; exact absurd le (not_le.mpr this)

/-- **With free loops every finite set has a finite closed superset**, in every world. -/
theorem loop_hull {F : Set (Iio α)} (hF : F.Finite) : ∃ A : Set (Iio α), A.Finite ∧ ClM GoL A ∧ F ⊆ A := by
  let G : Set Ordinal.{u} := insert 0 (Subtype.val '' F)
  have fG : G.Finite := (hF.image _).insert 0
  let B0 : Set Ordinal.{u} := ⋃ y ∈ G, {f | Hld y f ∧ f ≤ y}
  have f0 : B0.Finite := fG.biUnion fun y _ => held_finite y
  let B : Set Ordinal.{u} := B0 ∪ (fun g => g + 1) '' B0
  have fB : B.Finite := f0.union (f0.image _)
  let L0 : Set (Iio α) := {x | ω * (x : Ordinal.{u}) = x ∧ (x : Ordinal.{u}) ∈ B ∪ nxt '' B}
  have fL0 : L0.Finite := (Set.Finite.preimage (f := Subtype.val) Subtype.val_injective.injOn (fB.union (fB.image _))).subset fun x hx => hx.2
  obtain ⟨L1, h1, h2, h3, -⟩ := exists_hull L0 fL0
  let L : Set (Iio α) := L1 ∩ {x | ω * (x : Ordinal.{u}) = x}
  have cL : Cl L := cl_iff.mpr fun x hx y hy l => ⟨cl_iff.mp h2 x hx.1 y hy.1 l, (fix_stp hx.2 hy.2 l).2⟩
  have L0L : L0 ⊆ L := fun x hx => ⟨h3 hx, hx.1⟩
  let A : Set (Iio α) := {x | (x : Ordinal.{u}) ∈ B} ∪ L
  have mB {y f : Ordinal.{u}} (hy : y ∈ G) (h : Hld y f) (l : f ≤ y) : f ∈ B0 := Set.mem_biUnion hy ⟨h, l⟩
  -- what a point of A keeps below it lies in B0
  have down : ∀ t ∈ A, ∀ f : Ordinal.{u}, Hld (t : Ordinal.{u}) f → f < t → f ∈ B0 := by
    rintro t ((h | ⟨g, h, e⟩) | h) f k l
    · obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp h
      exact mB hy (h.1.trans k) (l.le.trans h.2)
    · obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp h
      have e : g + 1 = t := e
      rw [← e] at k l
      have q := Order.lt_succ_iff.mp l
      exact mB hy (h.1.trans (held_succ k q)) (q.trans h.2)
    · exact absurd (held_zero h.2 k l.le) l.ne
  have kep {t : Iio α} (ht : t ∈ A) {f : Iio α} (h : Hld (t : Ordinal.{u}) f) (l : f ≤ t) : f ∈ A := by
    rcases l.eq_or_lt with rfl | l
    · exact ht
    · exact Or.inl (Or.inl (down t ht f h l))
  have fxL {x : Iio α} (hx : x ∈ A) (h : ω * (x : Ordinal.{u}) = x) : x ∈ L := by
    rcases hx with k | k
    · exact L0L ⟨h, Or.inl k⟩
    · exact k
  refine ⟨A, (Set.Finite.preimage Subtype.val_injective.injOn fB).union (h1.subset Set.inter_subset_left), ⟨fun x hx => Or.inl (Or.inl (mB (Or.inl rfl) (by rw [hx]; exact held_self 0) hx.le)), ?_⟩,
    fun x hx => Or.inl (Or.inl (mB (Or.inr ⟨x, hx, rfl⟩) (held_self _) le_rfl))⟩
  intro x hx t ht l s hs
  have selfL : ∀ x y : Iio α, GoL x y x := fun x y => (go_self x y).goL
  have held (h : Hld (t : Ordinal.{u}) x) : s ∈ A := by
    have e := stop_succ (R := GoL) selfL l hs (no_go_held h)
    exact Or.inl (Or.inr ⟨x, down t ht x h l, e.symm⟩)
  by_cases h : Hld (t : Ordinal.{u}) x
  · exact held h
  by_cases fx : ω * (x : Ordinal.{u}) = x
  · -- the usual stop towards the last point with ω·v = v
    obtain ⟨m, m1, m2, m3, m4⟩ := last_fix (t : Ordinal.{u})
    have mα : m < α := m2.trans_lt t.2
    have xm : (x : Ordinal.{u}) < m := lt_of_le_of_ne (m4 x fx l.le) fun e => h (by rw [e]; exact m3.held)
    have mL : (⟨m, mα⟩ : Iio α) ∈ L := fxL (kep ht (f := ⟨m, mα⟩) m3.held m2) m1
    have := cl_iff.mp cL x (fxL hx fx) ⟨m, mα⟩ mL xm
    have e : s = ⟨stp x m, (stp_le xm).trans_lt mα⟩ := by
      refine le_antisymm (hs.2 ⟨show (x : Ordinal.{u}) ≤ stp x m from le_self_add, (stp_le xm).trans m2, ?_⟩) (not_lt.mp fun k => hs.1.2.2 (loop_go fx m1 xm m2 hs.1.1 k))
      rintro ⟨σ, hσ, r, e1, e2⟩
      have := held_fix hσ r e2 (f := ⟨m, mα⟩) m3.held
      have k := (reach_lt (x := x) (y := ⟨m, mα⟩) (z := ⟨stp x m, (stp_le xm).trans_lt mα⟩) xm (show (x : Ordinal.{u}) ≤ stp x m from le_self_add)).mp ⟨σ, hσ, e1, this⟩
      exact lt_irrefl _ k
    rw [e]; exact Or.inr this
  · by_cases v : ∃ q, ω * q = (x : Ordinal.{u})
    · obtain ⟨q, hq⟩ := v
      have xq : q < α := ((le_om q).trans_eq hq).trans_lt x.2
      have e := stop_succ (R := GoL) selfL l hs (by
        rintro w hw ⟨σ, -, r, e1, -⟩
        have := r ⟨q, xq⟩ x hq fun k => fx (by rw [← k]; exact hq.trans (congrArg Subtype.val k).symm)
        rw [e1, hw] at this
        exact om_succ _ _ this)
      rcases hx with (h | ⟨g, h, k⟩) | h
      · exact Or.inl (Or.inr ⟨x, h, e.symm⟩)
      · exact absurd (hq.trans k.symm) (om_succ _ _)
      · exact absurd h.2 fx
    · push Not at v
      rcases stop_far (R := GoL) (fun _ _ _ h => h.goL) (fun _ _ _ h => h) v h hs with k | k
      · exact kep ht k hs.1.2.1
      · refine Or.inr (L0L ⟨by rw [k]; exact nxt_fix _, Or.inr ⟨x, ?_, k.symm⟩⟩)
        rcases hx with h | h
        · exact h
        · exact absurd h.2 fx

end LogicUnity.CrossRepo.MainBenchMrp
