import LogicUnity.CrossRepo.RoadCrossRootMainBenchCfxDef

/-!
# No least copies for the second closure

`clF_no_least`: in each world α ≥ ω^3 there is a set of 15 points, closed under `Fixed`, for which there is no least copy, whatever facts one uses between
* the few ones: which pairs of points are taken to which pairs by one mover, and which points are fixed with which (`TypM`), and
* the many ones: order, all comparisons of distances, and `Fixed` (`Typ`).

`clF_more`: the order of the steps does not determine the facts.
-/

namespace LogicUnity.CrossRepo.MainBenchCfx
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp

set_option autoImplicit false

universe u

variable {α β : Ordinal.{u}}

/-- One mover takes x to y and x' to y'. -/
def Mv (x x' y y' : Iio α) : Prop := ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = y ∧ σ x' = y'

/-- c has the same facts about movers of pairs, and about `Fixed`, as x, and is closed. -/
def TypM {n : ℕ} (x c : Fin n → Iio α) : Prop := StrictMono c ∧ ClF (Set.range c) ∧ (∀ i j k l, i < j → k < l → (Mv (c i) (c j) (c k) (c l) ↔ Mv (x i) (x j) (x k) (x l))) ∧
  ∀ i j, Fixed (c i) (c j) ↔ Fixed (x i) (x j)

/-- c has the same comparisons of distances, too. -/
def Typ {n : ℕ} (x c : Fin n → Iio α) : Prop := TypM x c ∧ ∀ i j k l, i ≤ j → k ≤ l → (Easier (c i) (c j) (c k) (c l) ↔ Easier (x i) (x j) (x k) (x l))

theorem mv_iff {x x' y y' : Iio α} (h : x < x') : Mv x x' y y' ↔ x ≤ y ∧ (y : Ordinal.{u}) + (x' - x) ≤ y' := move_two h

/-! ### Points ω^2·a + ω·b -/

/-- The point with the coordinates a, b. -/
noncomputable def vv (p : ℕ × ℕ) : Ordinal.{u} := ω ^ (2 : Ordinal.{u}) * p.1 + ω * p.2

def lx (p q : ℕ × ℕ) : Bool := Nat.blt p.1 q.1 || (Nat.beq p.1 q.1 && Nat.ble p.2 q.2)

def df (p q : ℕ × ℕ) : ℕ × ℕ := if p.1 < q.1 then (q.1 - p.1, q.2) else (0, q.2 - p.2)

theorem om_small (b : ℕ) : (ω : Ordinal.{u}) * b < ω ^ (2 : Ordinal.{u}) := by
  rw [show (2 : Ordinal.{u}) = 1 + 1 by norm_num, opow_add, opow_one]
  exact mul_lt_mul_of_pos_left (natCast_lt_omega0 b) omega0_pos

theorem vv_df {p q : ℕ × ℕ} (h : lx p q = true) : vv.{u} p + vv (df p q) = vv q := by
  obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
  simp only [lx, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at h
  by_cases l : a < a'
  · obtain ⟨k, rfl⟩ : ∃ k, a' = a + (k + 1) := ⟨a' - a - 1, by omega⟩
    simp only [df, vv, if_pos l, Nat.add_sub_cancel_left]
    have ab : (ω : Ordinal.{u}) * b + ω ^ (2 : Ordinal.{u}) * ((k + 1 : ℕ) : Ordinal.{u}) = ω ^ (2 : Ordinal.{u}) * ((k + 1 : ℕ) : Ordinal.{u}) :=
      add_of_omega0_opow_le (om_small b) (le_mul_left _ (by exact_mod_cast Nat.succ_pos k))
    rw [add_assoc, ← add_assoc (ω * (b : Ordinal.{u})), ab, ← add_assoc, ← mul_add, ← Nat.cast_add]
  · obtain ⟨rfl, k⟩ : a = a' ∧ b ≤ b' := by omega
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le k
    simp only [df, vv, if_neg l, Nat.add_sub_cancel_left, Nat.cast_zero, mul_zero, zero_add]
    rw [add_assoc, ← mul_add, ← Nat.cast_add]

theorem vv_le {p q : ℕ × ℕ} : vv.{u} p ≤ vv q ↔ lx p q = true := by
  have up {p q : ℕ × ℕ} (h : lx p q = true) : vv.{u} p ≤ vv q := by rw [← vv_df h]; exact le_self_add
  refine ⟨fun h => ?_, up⟩
  by_contra c
  obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
  have c' : lx (a', b') (a, b) = true ∧ (a', b') ≠ (a, b) := by
    simp only [lx, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq, ne_eq, Prod.mk.injEq] at c ⊢; omega
  have e := vv_df.{u} c'.1
  have z : vv.{u} (df (a', b') (a, b)) ≤ 0 := by
    rw [← add_le_add_iff_left (vv.{u} (a', b')), e, add_zero]; exact h
  have z := nonpos_iff_eq_zero.mp z
  simp only [df, vv] at z
  split_ifs at z with l
  · have := nonpos_iff_eq_zero.mp ((le_self_add : _ ≤ _ + ω * ((b : ℕ) : Ordinal.{u})).trans z.le)
    rcases mul_eq_zero.mp this with q | q
    · exact (opow_pos (2 : Ordinal.{u}) omega0_pos).ne' q
    · have : a - a' = 0 := by exact_mod_cast q
      omega
  · have := nonpos_iff_eq_zero.mp ((le_add_self : _ ≤ ω ^ (2 : Ordinal.{u}) * ((0 : ℕ) : Ordinal.{u}) + _).trans z.le)
    rcases mul_eq_zero.mp this with q | q
    · exact omega0_pos.ne' q
    · have : b - b' = 0 := by exact_mod_cast q
      simp only [lx, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq, ne_eq, Prod.mk.injEq] at c'
      omega

theorem vv_lz (p : ℕ × ℕ) : Lz (vv.{u} p) := by
  obtain ⟨a, _ | b⟩ := p
  · cases a with
    | zero => simpa [vv] using lz_zero
    | succ a =>
      have : vv.{u} (a+1, 0) = ω ^ (2 : Ordinal.{u}) * a + ω ^ (2 : Ordinal.{u}) := by simp [vv, mul_add]
      rw [this]; exact lz_pow _ (by norm_num)
  · have : vv.{u} (a, b+1) = (ω ^ (2 : Ordinal.{u}) * a + ω * b) + ω ^ (1 : Ordinal.{u}) := by simp [vv, mul_add, add_assoc]
    rw [this]; exact lz_pow _ one_ne_zero

/-! ### The two sets -/

def px : Fin 15 → ℕ × ℕ := ![(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,6),(1,17),(2,0),(2,4),(2,8),(2,12),(2,16),(3,0),(3,11)]
def py : Fin 15 → ℕ × ℕ := ![(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,7),(1,17),(2,0),(2,4),(2,8),(2,12),(2,16),(3,0),(3,10)]

theorem p_mono : ∀ i j : Fin 15, (lx (px i) (px j) = true ↔ i ≤ j) ∧ (lx (py i) (py j) = true ↔ i ≤ j) := by decide

theorem p_same : ∀ i j k l : Fin 15, lx (df (px i) (px j)) (df (px k) (px l)) = lx (df (py i) (py j)) (df (py k) (py l)) ∨ ¬ (i ≤ j ∧ k ≤ l) := by decide +kernel

theorem p_lt (i : Fin 15) : vv.{u} (px i) < ω ^ (3 : Ordinal.{u}) ∧ vv.{u} (py i) < ω ^ (3 : Ordinal.{u}) := by
  have b (p : ℕ × ℕ) : vv.{u} p < ω ^ (3 : Ordinal.{u}) := by
    have : vv.{u} p < ω ^ (2 : Ordinal.{u}) * (p.1 + 1 : ℕ) := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]; exact (add_lt_add_iff_left _).mpr (om_small _)
    refine this.trans ?_
    rw [show (3 : Ordinal.{u}) = 2 + 1 by norm_num, opow_add, opow_one]
    exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (opow_pos _ omega0_pos)
  exact ⟨b _, b _⟩

section
variable (h : ω ^ (3 : Ordinal.{u}) ≤ α)

noncomputable def xx (i : Fin 15) : Iio α := ⟨vv (px i), (p_lt i).1.trans_le h⟩
noncomputable def yy (i : Fin 15) : Iio α := ⟨vv (py i), (p_lt i).2.trans_le h⟩

theorem xx_mono : StrictMono (xx h) := fun i j l => lt_of_not_ge fun q => absurd ((p_mono j i).1.mp (vv_le.mp q)) (not_le.mpr l)
theorem yy_mono : StrictMono (yy h) := fun i j l => lt_of_not_ge fun q => absurd ((p_mono j i).2.mp (vv_le.mp q)) (not_le.mpr l)

theorem fixed_lz {c : Fin 15 → Iio α} (hc : StrictMono c) (l : ∀ i, Lz (c i : Ordinal.{u})) (i j : Fin 15) : Fixed (c i) (c j) ↔ i = j := by
  rw [fixed_iff]
  constructor
  · rintro ⟨n, e⟩
    have := l i _ n e; subst this
    exact (hc.injective (Subtype.ext (by simpa using e))).symm
  · rintro rfl; exact ⟨0, by simp⟩

theorem clF_lz {c : Fin 15 → Iio α} (l : ∀ i, Lz (c i : Ordinal.{u})) : ClF (Set.range c) := by
  rintro _ ⟨i, rfl⟩ z f
  obtain ⟨n, e⟩ := fixed_iff.mp f
  have := l i _ n e; subst this
  exact ⟨i, Subtype.ext (by simpa using e.symm)⟩

theorem sub_vv {p q : ℕ × ℕ} (h : lx p q = true) : vv.{u} q - vv p = vv (df p q) := by rw [← vv_df h, Ordinal.add_sub_cancel]

/-- **The two sets have the same facts.** -/
theorem same_xy : Typ (xx h) (yy h) := by
  have D : ∀ i j k l, i ≤ j → k ≤ l → (Easier (yy h i) (yy h j) (yy h k) (yy h l) ↔ Easier (xx h i) (xx h j) (xx h k) (xx h l)) := by
    intro i j k l a b
    rw [easier_iff ((yy_mono h).monotone a) ((yy_mono h).monotone b), easier_iff ((xx_mono h).monotone a) ((xx_mono h).monotone b)]
    change vv (py j) - vv (py i) ≤ vv (py l) - vv (py k) ↔ vv (px j) - vv (px i) ≤ vv (px l) - vv (px k)
    rw [sub_vv ((p_mono i j).2.mpr a), sub_vv ((p_mono k l).2.mpr b), sub_vv ((p_mono i j).1.mpr a), sub_vv ((p_mono k l).1.mpr b), vv_le, vv_le]
    rw [(p_same i j k l).resolve_right (not_not.mpr ⟨a, b⟩)]
  refine ⟨⟨yy_mono h, clF_lz fun _ => vv_lz _, fun i j k l a b => ?_, fun i j => ?_⟩, D⟩
  · have := D i j k l a.le b.le
    rw [easier_iff ((yy_mono h).monotone a.le) ((yy_mono h).monotone b.le), easier_iff ((xx_mono h).monotone a.le) ((xx_mono h).monotone b.le)] at this
    rw [mv_iff (yy_mono h a), mv_iff (xx_mono h a), (yy_mono h).le_iff_le, (xx_mono h).le_iff_le]
    have t {c : Fin 15 → Iio α} (hc : StrictMono c) : (c k : Ordinal.{u}) + (c j - c i) ≤ c l ↔ (c j : Ordinal.{u}) - c i ≤ c l - c k := by
      conv_lhs => rw [← Ordinal.add_sub_cancel_of_le (show (c k : Ordinal.{u}) ≤ c l from hc.monotone b.le)]
      exact add_le_add_iff_left _
    rw [t (yy_mono h), t (xx_mono h), this]
  · rw [fixed_lz (yy_mono h) fun i => vv_lz _, fixed_lz (xx_mono h) fun i => vv_lz _]

theorem typ_self : Typ (xx h) (xx h) := ⟨⟨xx_mono h, clF_lz fun i => vv_lz _, fun _ _ _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, fun _ _ _ _ _ _ => Iff.rfl⟩

/-- From one limit to the next: at least ω. -/
theorem lz_step {a b : Ordinal.{u}} (h : a < b) (l : Lz b) : a + ω ≤ b := by
  have e : a + (b - a) = b := Ordinal.add_sub_cancel_of_le h.le
  rw [← e]
  refine (add_le_add_iff_left a).mpr ?_
  by_contra q
  obtain ⟨n, hn⟩ := lt_omega0.mp (not_le.mp q)
  have z := l a n (by rw [← hn]; exact e)
  rw [z, Nat.cast_zero] at hn
  rw [hn, add_zero] at e; exact h.ne e

/-- **Nothing below both sets has the facts of the first.** -/
theorem none_below {c : Fin 15 → Iio α} (T : TypM (xx h) c) (l1 : c ≤ xx h) (l2 : c ≤ yy h) : False := by
  obtain ⟨hc, cl, M, F⟩ := T
  -- all points of c are 0 or limits
  have lz (i : Fin 15) : Lz (c i : Ordinal.{u}) := by
    intro z n e
    have hz : z < α := (e ▸ le_self_add : z ≤ c i).trans_lt (c i).2
    obtain ⟨j, hj⟩ := cl _ ⟨i, rfl⟩ ⟨z, hz⟩ (fixed_iff.mpr ⟨n, e⟩)
    have : i = j := (fixed_lz (xx_mono h) (fun i => vv_lz _) i j).mp ((F i j).mp (hj ▸ fixed_iff.mpr ⟨n, e⟩))
    subst this
    have hj : (c i : Ordinal.{u}) = z := congrArg Subtype.val hj
    rw [hj] at e
    have : (n : Ordinal.{u}) ≤ 0 := (add_le_add_iff_left z).mp (by rw [e, add_zero])
    exact_mod_cast nonpos_iff_eq_zero.mp this
  have st (i j : Fin 15) (l : i < j) : (c i : Ordinal.{u}) + ω ≤ c j := lz_step (hc l) (lz j)
  -- the facts of the first set that are used
  have mv (i j k l : Fin 15) (a : i < j) (b : k < l) : (i ≤ k ∧ (c k : Ordinal.{u}) + (c j - c i) ≤ c l) ↔ (i ≤ k ∧ lx (df (px i) (px j)) (df (px k) (px l)) = true) := by
    have := M i j k l a b
    rw [mv_iff (hc a), mv_iff (xx_mono h a), hc.le_iff_le, (xx_mono h).le_iff_le] at this
    rw [this]
    refine and_congr_right fun _ => ?_
    change vv (px k) + (vv (px j) - vv (px i)) ≤ vv (px l) ↔ _
    rw [sub_vv ((p_mono i j).1.mpr a.le), ← vv_df ((p_mono k l).1.mpr b.le), add_le_add_iff_left, vv_le]
  -- blocks are at least ω^2 apart
  have big (i j k : Fin 15) (a : i < j) (b : j < k) (q : lx (df (px i) (px k)) (df (px j) (px k)) = true) : (c j : Ordinal.{u}) + ω ^ (2 : Ordinal.{u}) ≤ c k := by
    have f := ((mv i k j k (a.trans b) b).mpr ⟨a.le, q⟩).2
    have e1 : (c i : Ordinal.{u}) + (c j - c i) = c j := Ordinal.add_sub_cancel_of_le (hc a).le
    have e2 : (c j : Ordinal.{u}) + (c k - c j) = c k := Ordinal.add_sub_cancel_of_le (hc b).le
    have e3 : (c k : Ordinal.{u}) - c i = (c j - c i) + (c k - c j) := by
      have t : (c k : Ordinal.{u}) = c i + ((c j - c i) + (c k - c j)) := by rw [← add_assoc, e1, e2]
      conv_lhs => rw [t]
      exact Ordinal.add_sub_cancel _ _
    have u : (ω : Ordinal.{u}) ≤ c j - c i := (add_le_add_iff_left (c i : Ordinal.{u})).mp (by rw [e1]; exact st i j a)
    have g : ω + ((c k : Ordinal.{u}) - c j) ≤ c k - c j := by
      refine (add_le_add_left u _).trans ?_
      rw [← e3]
      exact (add_le_add_iff_left (c j : Ordinal.{u})).mp (by rw [e2]; exact f)
    have w (n : ℕ) : ω * (n : Ordinal.{u}) ≤ c k - c j := by
      induction n with
      | zero => simp
      | succ n ih =>
        have : ω * ((n + 1 : ℕ) : Ordinal.{u}) = ω + ω * n := by rw [add_comm n 1, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        rw [this]; exact (add_le_add_right ih _).trans g
    rw [← e2]
    refine (add_le_add_iff_left _).mpr ?_
    rw [show (2 : Ordinal.{u}) = 1 + 1 by norm_num, opow_add, opow_one]
    exact (mul_le_iff_of_isSuccLimit isSuccLimit_omega0).mpr fun b hb => by obtain ⟨n, rfl⟩ := lt_omega0.mp hb; exact w n
  have b1 := big 0 1 5 (by decide) (by decide) (by decide)
  have b2 := big 5 6 8 (by decide) (by decide) (by decide)
  have b3 := big 8 9 13 (by decide) (by decide) (by decide)
  have v5 : ω ^ (2 : Ordinal.{u}) ≤ (c 5 : Ordinal.{u}) := le_add_self.trans b1
  have v8 : ω ^ (2 : Ordinal.{u}) + ω ^ (2 : Ordinal.{u}) ≤ (c 8 : Ordinal.{u}) := (add_le_add_left (v5.trans (hc (show (5 : Fin 15) < 6 by decide)).le) _).trans b2
  have v13 : ω ^ (2 : Ordinal.{u}) + ω ^ (2 : Ordinal.{u}) + ω ^ (2 : Ordinal.{u}) ≤ (c 13 : Ordinal.{u}) := (add_le_add_left (v8.trans (hc (show (8 : Fin 15) < 9 by decide)).le) _).trans b3
  -- the upper bounds
  have u6 : (c 6 : Ordinal.{u}) ≤ c 5 + ω * (6 : ℕ) := (show (c 6 : Ordinal.{u}) ≤ vv (1, 6) from l1 6).trans (by
    have : vv.{u} (1, 6) = ω ^ (2 : Ordinal.{u}) + ω * (6 : ℕ) := by simp [vv]
    rw [this]; exact add_le_add_left v5 _)
  have u14 : (c 14 : Ordinal.{u}) ≤ c 13 + ω * (10 : ℕ) := (show (c 14 : Ordinal.{u}) ≤ vv (3, 10) from l2 14).trans (by
    have : ω ^ (2 : Ordinal.{u}) * ((3 : ℕ) : Ordinal.{u}) = ω ^ (2 : Ordinal.{u}) + ω ^ (2 : Ordinal.{u}) + ω ^ (2 : Ordinal.{u}) := by
      rw [show ((3 : ℕ) : Ordinal.{u}) = 1 + 1 + 1 by norm_num, mul_add, mul_add, mul_one]
    unfold vv; rw [this]; exact add_le_add_left v13 _)
  have f1 := ((mv 6 7 13 14 (by decide) (by decide)).mpr (by decide)).2
  have u7 : (c 7 : Ordinal.{u}) ≤ c 5 + ω * (16 : ℕ) := by
    have e : (c 6 : Ordinal.{u}) + (c 7 - c 6) = c 7 := Ordinal.add_sub_cancel_of_le (hc (by decide : (6 : Fin 15) < 7)).le
    have : (c 7 : Ordinal.{u}) - c 6 ≤ ω * (10 : ℕ) := (add_le_add_iff_left (c 13 : Ordinal.{u})).mp (f1.trans u14)
    rw [← e, show (16 : ℕ) = 6 + 10 by rfl, Nat.cast_add, mul_add, ← add_assoc]
    exact add_le_add u6 this
  -- the lower bounds
  have c4 : ω * (4 : ℕ) ≤ (c 4 : Ordinal.{u}) - c 0 := by
    have e : (c 0 : Ordinal.{u}) + (c 4 - c 0) = c 4 := Ordinal.add_sub_cancel_of_le (hc (by decide : (0 : Fin 15) < 4)).le
    refine (add_le_add_iff_left (c 0 : Ordinal.{u})).mp ?_
    rw [e, show ((4 : ℕ) : Ordinal.{u}) = 1 + 1 + 1 + 1 by norm_num, mul_add, mul_add, mul_add, mul_one]; simp only [← add_assoc]
    exact (add_le_add_left ((add_le_add_left ((add_le_add_left (st 0 1 (by decide)) _).trans (st 1 2 (by decide))) _).trans (st 2 3 (by decide))) _).trans (st 3 4 (by decide))
  have s4 (k l : Fin 15) (b : k < l) (q : lx (df (px 0) (px 4)) (df (px k) (px l)) = true) : (c k : Ordinal.{u}) + ω * (4 : ℕ) ≤ c l :=
    (add_le_add_right c4 _).trans ((mv 0 4 k l (by decide) b).mpr ⟨Fin.zero_le _, q⟩).2
  have u12 : (c 8 : Ordinal.{u}) + ω * (16 : ℕ) ≤ c 12 := by
    rw [show (16 : ℕ) = 4 + 4 + 4 + 4 by rfl, Nat.cast_add, Nat.cast_add, Nat.cast_add, mul_add, mul_add, mul_add]
    simp only [← add_assoc]
    exact (add_le_add_left ((add_le_add_left ((add_le_add_left (s4 8 9 (by decide) (by decide)) _).trans (s4 9 10 (by decide) (by decide))) _).trans (s4 10 11 (by decide) (by decide))) _).trans (s4 11 12 (by decide) (by decide))
  have last : (5 : Fin 15) ≤ 8 ∧ (c 8 : Ordinal.{u}) + (c 7 - c 5) ≤ c 12 := by
    refine ⟨by decide, (add_le_add_right ?_ _).trans u12⟩
    exact Ordinal.sub_le.mpr u7
  exact absurd ((mv 5 7 8 12 (by decide) (by decide)).mp last).2 (by decide)

include h in
/-- **There is no least copy for the closure under `Fixed`.** In each world α ≥ ω^3 there is a closed set of 15 points such that no family of tuples between its copies for the many facts and its copies
for the few facts has a least element. -/
theorem clF_no_least : ∃ x : Fin 15 → Iio α, StrictMono x ∧ ClF (Set.range x) ∧
    ∀ P : (Fin 15 → Iio α) → Prop, (∀ c, Typ x c → P c) → (∀ c, P c → TypM x c) → ¬ ∃ c, P c ∧ ∀ d, P d → c ≤ d :=
  ⟨xx h, xx_mono h, clF_lz fun _ => vv_lz _, fun _ h1 h2 ⟨_, hc, l⟩ => none_below h (h2 _ hc) (l _ (h1 _ (typ_self h))) (l _ (h1 _ (same_xy h)))⟩

end

/-! ### More than the order of the steps -/

/-- **The order of the steps does not determine the facts**: along each α ≥ ω^2 there are two sets of four points, closed under `Fixed`, with the same order of steps, and in one of them the last step
is at most the sum of the first two, in the other it is not. (The points ω·0, ω·1, ω·3 and ω·6 or ω·7.) -/
theorem clF_more (h : ω ^ (2 : Ordinal.{u}) ≤ α) : ∃ x y : Fin 4 → Iio α, StrictMono x ∧ StrictMono y ∧ ClF (Set.range x) ∧ ClF (Set.range y) ∧
    (∀ s t : Fin 3, Easier (x s.castSucc) (x s.succ) (x t.castSucc) (x t.succ) ↔ Easier (y s.castSucc) (y s.succ) (y t.castSucc) (y t.succ)) ∧
    Easier (x 2) (x 3) (x 0) (x 2) ∧ ¬ Easier (y 2) (y 3) (y 0) (y 2) := by
  let q (k : ℕ) (i : Fin 4) : ℕ × ℕ := (0, ![0, 1, 3, k] i)
  have b (k : ℕ) (i : Fin 4) : vv.{u} (q k i) < α := by
    have : vv.{u} (q k i) = ω * ((![0, 1, 3, k] i : ℕ) : Ordinal.{u}) := by simp [q, vv]
    rw [this]; exact (om_small _).trans_le h
  let z (k : ℕ) (i : Fin 4) : Iio α := ⟨vv (q k i), b k i⟩
  have m6 : ∀ i j : Fin 4, lx (q 6 i) (q 6 j) = true ↔ i ≤ j := by decide
  have m7 : ∀ i j : Fin 4, lx (q 7 i) (q 7 j) = true ↔ i ≤ j := by decide
  have mono {k : ℕ} (m : ∀ i j : Fin 4, lx (q k i) (q k j) = true ↔ i ≤ j) : StrictMono (z k) := fun i j l => lt_of_not_ge fun p => absurd ((m j i).mp (vv_le.mp p)) (not_le.mpr l)
  have E {k : ℕ} (m : ∀ i j : Fin 4, lx (q k i) (q k j) = true ↔ i ≤ j) (i j i' j' : Fin 4) (a : i ≤ j) (a' : i' ≤ j') :
      Easier (z k i) (z k j) (z k i') (z k j') ↔ lx (df (q k i) (q k j)) (df (q k i') (q k j')) = true := by
    rw [easier_iff ((mono m).monotone a) ((mono m).monotone a')]
    change vv (q k j) - vv (q k i) ≤ vv (q k j') - vv (q k i') ↔ _
    rw [sub_vv ((m _ _).mpr a), sub_vv ((m _ _).mpr a'), vv_le]
  have cl (k : ℕ) : ClF (Set.range (z k)) := by
    rintro _ ⟨i, rfl⟩ w f
    obtain ⟨n, e⟩ := fixed_iff.mp f
    have := vv_lz (q k i) _ n e; subst this
    exact ⟨i, Subtype.ext (by simpa using e.symm)⟩
  have st : ∀ s t : Fin 3, lx (df (q 6 s.castSucc) (q 6 s.succ)) (df (q 6 t.castSucc) (q 6 t.succ)) = lx (df (q 7 s.castSucc) (q 7 s.succ)) (df (q 7 t.castSucc) (q 7 t.succ)) := by decide
  refine ⟨z 6, z 7, mono m6, mono m7, cl 6, cl 7, fun s t => ?_, (E m6 2 3 0 2 (by decide) (by decide)).mpr (by decide), fun k => absurd ((E m7 2 3 0 2 (by decide) (by decide)).mp k) (by decide)⟩
  rw [E m6 _ _ _ _ (Fin.castSucc_le_succ s) (Fin.castSucc_le_succ t), E m7 _ _ _ _ (Fin.castSucc_le_succ s) (Fin.castSucc_le_succ t), st]

end LogicUnity.CrossRepo.MainBenchCfx
