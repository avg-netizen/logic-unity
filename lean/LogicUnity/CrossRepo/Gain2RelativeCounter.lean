import LogicUnity.CrossRepo.Gain2RelativeReader

/-! The relative reader fails atom domination at its first two-read frame list
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-RELATIVE-draft.md`, §3).

Configuration (frames 0 and 1, base `X_2`; the frame-1 list is read at `X_1` with
A-R1041's diagonal frame-0 atom `DAt`):

* `j = req 0 nil nil` (value `ω^(a₀)`), `L1 = node j nil` (value `ω^(a₀) + 1`);
* `z = zf L1 ∈ X_2`, the numeral family of `L1`: the smallest consistent frame-1 point
  (`counts_z1`: it moves a bottom of count `t` to `t + ω^t + 1`);
* the forest argument is `dbl` (`v ↦ v ⊕ v`), the iteration point is `z`, and everything
  is evaluated at the canonical `X_1` successor from the canonical zero.

`mark0_AD_fails`: the inequality A-R1028's `mark0_le` needs as hypothesis,
`Num L1 2 (P 1) (P 0) ≤ A₁ 1 (P 0)` at `X_2`, is **false** for every frame-1 atom of the
form "iterate `θ w y` times" with `θ z Z < ω^(ω^t₁)`. Both the relative reader of
A-R1041 §4(iv) and its absolute variant have `θ z Z = ω^2` (`relθ_z`, `absθ_z`).
`reqLeaf0_AD_fails` is the same at level 0 (the `reqLeaf_le` hypothesis).

Mechanism. The second frame-0 read of the material sits inside an iteration of the
forest argument; `dbl` evaluates each copy at the bottom the previous copy reached, so that
read sees `count ≥ t₁` instead of `0`. The atom reads the frame once, at the start.

`mark0_single_read_exact`: for the one-read list `j` the two sides have equal counts at
every bottom. So the failure begins exactly at the second read. -/
namespace LogicUnity.CrossRepo.Gain2Relative
open Ordinal Order LogicUnity.CrossRepo.Gain2Body
open LogicUnity.CrossRepo.Gain2BodyForest LogicUnity.CrossRepo.Gain2PNUniform

/-- A-R1036's frame list `j = req 0 nil nil`. -/
def j : Cn := .req 0 .nil .nil

/-- The two-read frame list `node j nil` (`ω^(a₀) + 1`). -/
def L1 : Cn := .node j .nil

/-- The numeral family over `X_1` (frame 0 read by `DAt`). -/
noncomputable def zf (L : Cn) : T 2 := fun e => Num (B 1).base DAt L e

/-- Count of `zf L1`. -/
noncomputable def c1 (t : O) : O := t + ω ^ t + 1

/-- Count of `zf j`. -/
noncomputable def cj (t : O) : O := t + ω ^ t

theorem good_c1 : Good c1 :=
  ⟨fun _ _ h => add_le_add_left (add_le_add h (opow_le_opow_right omega0_pos h)) 1,
    fun _ => le_self_add.trans le_self_add⟩

theorem c1_lt (t : O) : t < c1 t :=
  lt_of_le_of_lt le_self_add (lt_add_one _)

theorem good_cj : Good cj :=
  ⟨fun _ _ h => add_le_add h (opow_le_opow_right omega0_pos h), fun _ => le_self_add⟩

theorem counts_z1 : CountsBy (zf L1) c1 := fun y => by
  change μ 1 (Sc 1 (itT (B 1) 0 (Sc 1) (ω ^ μ 1 y) y)) = _
  rw [μ_succ1, μ_itT]; rfl

theorem counts_zj : CountsBy (zf j) cj := fun y => by
  change μ 1 (itT (B 1) 0 (Sc 1) (ω ^ μ 1 y) y) = _
  rw [μ_itT]; rfl

/-! ### Evaluating the atoms -/

theorem A0_2_eval (g : Fn (T 2) 1) (v : T 2) (y : T 1) :
    A0 2 (P (B 2).base 1) (P (B 2).base 0) g v 0 (Sc 1) y =
      itT (B 2) 2 (P (B 2).base 1) (ω ^ μ 1 y) (P (B 2).base 0) g v 0 (Sc 1) y := by
  unfold A0
  rw [readAll_succ, readAll_succ, readAll_succ, readAll_eval]

theorem A0_1_eval (g : Fn (T 2) 1) (v : T 2) (y : T 1) :
    A0 1 (P (B 2).base 0) g v 0 (Sc 1) y =
      itT (B 2) 1 (P (B 2).base 0) (ω ^ μ 1 y) g v 0 (Sc 1) y := by
  unfold A0
  rw [readAll_succ, readAll_succ, readAll_eval]

theorem A1_1_eval (θ : T 2 → T 1 → O) (g : Fn (T 2) 1) (w : T 2) (y : T 1) :
    A1 θ 1 (P (B 2).base 0) g w 0 (Sc 1) y =
      itT (B 2) 1 (P (B 2).base 0) (θ w y) g w 0 (Sc 1) y := by
  change readAll 1 0 2 (fun y => itT (B 2) 1 (P (B 2).base 0) (θ w y)) g w 0 (Sc 1) y = _
  rw [readAll_succ, readAll_succ, readAll_eval]

theorem A1_0_eval (θ : T 2 → T 1 → O) (g : Fn (T 2) 1) (w : T 2) (y : T 1) :
    A1 θ 0 g w 0 (Sc 1) y = itT (B 2) 0 g (θ w y) w 0 (Sc 1) y := by
  change readAll 1 0 1 (fun y => itT (B 2) 0 g (θ w y)) w 0 (Sc 1) y = _
  rw [readAll_succ, readAll_eval]

/-- Reading an ordinal off `Le` at `X_2`, level `d+1`, after two arguments. -/
theorem μ_le_of_Le2 {f g : Fn (T 2) 2} (h : Le (B 2).base 2 f g) (a : Fn (T 2) 1) (v : T 2)
    (y : T 1) : μ 1 (f a v 0 (Sc 1) y) ≤ μ 1 (g a v 0 (Sc 1) y) :=
  h a v 0 (Sc 1) y 0 (Sc 0) (Z 0)

theorem μ_le_of_Le1 {f g : Fn (T 2) 1} (h : Le (B 2).base 1 f g) (v : T 2) (y : T 1) :
    μ 1 (f v 0 (Sc 1) y) ≤ μ 1 (g v 0 (Sc 1) y) :=
  h v 0 (Sc 1) y 0 (Sc 0) (Z 0)

/-- A term of a countable supremum at `X_2` is below it, in counts. -/
theorem μ_le_sup2 (a : ℕ → T 2) (n : ℕ) (y : T 1) :
    μ 1 (a n 0 (Sc 1) y) ≤ μ 1 ((B 2).base.sup a 0 (Sc 1) y) := by
  rw [μ_sup2]; exact Ordinal.le_iSup (fun m => μ 1 (a m 0 (Sc 1) y)) n

/-! ### The frame-1 values of the two readers at `z` -/

theorem rel_z1 : rel (zf L1) (Z 1) = 2 := by
  unfold rel; rw [counts_z1, μ_zero1]; simp [c1, one_add_one_eq_two]

theorem relθ_z : relθ (zf L1) (Z 1) = ω ^ (2 : O) := by unfold relθ; rw [rel_z1]

theorem absθ_z : absθ (zf L1) (Z 1) = ω ^ (2 : O) := by
  unfold absθ; rw [counts_z1, μ_zero1]; congr 1; simp [c1, one_add_one_eq_two]

/-! ### The counterexample at the `mark0` hypothesis -/

/-- The point frame 0 reaches inside the material before its second read. -/
noncomputable def t1 : O := itO c1 (2 ^ (ω ^ ω)) 0

/-- Count of `F' dbl z`, where `F' = A₀ 2 (P 1) (P 0)` is the material's first read. -/
noncomputable def cV (t : O) : O := itO c1 (2 ^ (ω ^ (ω ^ (ω ^ t)))) t

theorem good_cV : Good cV := by
  refine ⟨fun s t h => ?_, fun t => itO_infl good_c1 _ t⟩
  refine (itO_mono good_c1 _ h).trans (itO_count_mono good_c1 ?_ t)
  exact opow_le_opow_right two_pos (opow_le_opow_right omega0_pos
    (opow_le_opow_right omega0_pos (opow_le_opow_right omega0_pos h)))

theorem counts_V : CountsBy (A0 2 (P (B 2).base 1) (P (B 2).base 0) dbl (zf L1)) cV :=
  fun y => by
    rw [A0_2_eval]
    exact iterBy_P1_itT (ω ^ μ 1 y) iterBy_dbl le_rfl (zf L1) c1 good_c1 counts_z1 y

theorem one_le_t1 : 1 ≤ t1 := by
  have h : itO c1 1 0 ≤ t1 :=
    itO_count_mono good_c1 (Order.one_le_iff_ne_zero.2 (opow_ne_zero _ two_ne_zero)) 0
  rw [itO_one] at h
  exact le_trans (by simp [c1]) h

/-- The material's count at the `X_1` zero is at least `c1^(2^(ω^(ω^(ω^t₁))))(0)`. -/
theorem material_ge :
    itO c1 (2 ^ (ω ^ (ω ^ (ω ^ t1)))) 0 ≤
      μ 1 (Num (B 2).base (RA θ) L1 2 (P (B 2).base 1) (P (B 2).base 0) dbl (zf L1)
        0 (Sc 1) (Z 1)) := by
  set F' := A0 2 (P (B 2).base 1) (P (B 2).base 0) with hF'
  set V := F' dbl (zf L1) with hV
  -- the material is `P 1 F'`
  change _ ≤ μ 1 ((B 2).base.sup (fun n => F'^[n] dbl (zf L1)) 0 (Sc 1) (Z 1))
  refine le_trans ?_ (μ_le_sup2 _ 2 _)
  change _ ≤ μ 1 (F' (F' dbl) (zf L1) 0 (Sc 1) (Z 1))
  rw [hF', A0_2_eval, μ_zero1, opow_zero, itT_one]
  change _ ≤ μ 1 ((B 2).base.sup
    (fun n => (P (B 2).base 0)^[n] (F' dbl) (zf L1)) 0 (Sc 1) (Z 1))
  refine le_trans ?_ (μ_le_sup2 _ 1 _)
  change _ ≤ μ 1 ((B 2).base.sup (fun m => (F' dbl)^[m] (zf L1)) 0 (Sc 1) (Z 1))
  refine le_trans ?_ (μ_le_sup2 _ 2 _)
  change _ ≤ μ 1 (F' dbl V 0 (Sc 1) (Z 1))
  rw [hF', A0_2_eval, μ_zero1, opow_zero]
  rw [iterBy_P1_itT 1 iterBy_dbl le_rfl V cV good_cV counts_V (Z 1), μ_zero1]
  have h2 : itO cV 2 0 ≤ itO cV (2 ^ (ω ^ (ω ^ (1 : O)))) 0 :=
    itO_count_mono good_cV (Ordinal.left_le_opow 2 (opow_pos _ omega0_pos)) 0
  refine le_trans ?_ h2
  rw [itO_two]
  have ht1 : cV 0 = t1 := by
    unfold cV t1; rw [opow_zero, opow_one]
  rw [ht1]
  exact itO_mono good_c1 _ zero_le

/-- **Atom domination fails for the relative reader at `mark0`.** For every frame-1 atom
iterating `θ w y` times with `θ z 0 < ω^(ω^t₁)`, the hypothesis of A-R1028's `mark0_le`
at `X_2` (material `L1` at level 2 against `P 1, P 0`; atom at level 1 against `P 0`) is
false. -/
theorem mark0_AD_fails (θ : T 2 → T 1 → O) (hθ : θ (zf L1) (Z 1) < ω ^ (ω ^ t1)) :
    ¬ Le (B 2).base 2 (Num (B 2).base (RA θ) L1 2 (P (B 2).base 1) (P (B 2).base 0))
      (RA θ 1 1 (P (B 2).base 0)) := by
  intro h
  have key := μ_le_of_Le2 h dbl (zf L1) (Z 1)
  have hR : μ 1 (RA θ 1 1 (P (B 2).base 0) dbl (zf L1) 0 (Sc 1) (Z 1)) =
      itO c1 (2 ^ (ω ^ θ (zf L1) (Z 1))) 0 := by
    change μ 1 (A1 θ 1 (P (B 2).base 0) dbl (zf L1) 0 (Sc 1) (Z 1)) = _
    rw [A1_1_eval, iterBy_P0_itT _ iterBy_dbl le_rfl (zf L1) c1 good_c1 counts_z1 (Z 1),
      μ_zero1]
  rw [hR] at key
  have hlt : itO c1 (2 ^ (ω ^ θ (zf L1) (Z 1))) 0 < itO c1 (2 ^ (ω ^ (ω ^ (ω ^ t1)))) 0 :=
    itO_lt_count good_c1 c1_lt ((opow_lt_opow_iff_right one_lt_two).2
      ((opow_lt_opow_iff_right one_lt_omega0).2 hθ)) 0
  exact absurd (hlt.trans_le (material_ge (θ := θ))) (not_lt.2 key)

theorem relθ_lt : relθ (zf L1) (Z 1) < ω ^ (ω ^ t1) := by
  rw [relθ_z, opow_lt_opow_iff_right one_lt_omega0]
  have : (2 : O) < ω := natCast_lt_omega0 2
  exact this.trans_le (Ordinal.left_le_opow ω (zero_lt_one.trans_le one_le_t1))

/-- **The relative reader of A-R1041 §4(iv) fails `mark0` atom domination.** -/
theorem mark0_AD_fails_rel :
    ¬ Le (B 2).base 2 (Num (B 2).base (RA relθ) L1 2 (P (B 2).base 1) (P (B 2).base 0))
      (RA relθ 1 1 (P (B 2).base 0)) :=
  mark0_AD_fails relθ relθ_lt

/-- The absolute variant fails as well. -/
theorem mark0_AD_fails_abs :
    ¬ Le (B 2).base 2 (Num (B 2).base (RA absθ) L1 2 (P (B 2).base 1) (P (B 2).base 0))
      (RA absθ 1 1 (P (B 2).base 0)) :=
  mark0_AD_fails absθ (by rw [absθ_z, ← relθ_z]; exact relθ_lt)

/-! ### The same at level 0 (`reqLeaf_le`'s hypothesis, `e = 0`) -/

/-- Count of `K z`, `K = A₀ 1 (P 0) dbl` (the level-0 material's first read). -/
noncomputable def cK (t : O) : O := itO c1 (2 ^ (ω ^ (ω ^ t))) t

/-- The level-0 analogue of `t1`. -/
noncomputable def t0 : O := itO c1 (2 ^ ω) 0

theorem good_cK : Good cK := by
  refine ⟨fun s t h => ?_, fun t => itO_infl good_c1 _ t⟩
  refine (itO_mono good_c1 _ h).trans (itO_count_mono good_c1 ?_ t)
  exact opow_le_opow_right two_pos (opow_le_opow_right omega0_pos
    (opow_le_opow_right omega0_pos h))

theorem counts_K : CountsBy (A0 1 (P (B 2).base 0) dbl (zf L1)) cK := fun y => by
  rw [A0_1_eval]
  exact iterBy_P0_itT (ω ^ μ 1 y) iterBy_dbl le_rfl (zf L1) c1 good_c1 counts_z1 y

theorem reqLeaf0_AD_fails (θ : T 2 → T 1 → O) (hθ : θ (zf L1) (Z 1) < ω ^ (ω ^ t0)) :
    ¬ Le (B 2).base 1 (Ch (B 2).base (RA θ) L1 0 dbl) (RA θ 1 0 dbl) := by
  intro h
  have key := μ_le_of_Le1 h (zf L1) (Z 1)
  have hR : μ 1 (RA θ 1 0 dbl (zf L1) 0 (Sc 1) (Z 1)) = itO c1 (2 ^ θ (zf L1) (Z 1)) 0 := by
    change μ 1 (A1 θ 0 dbl (zf L1) 0 (Sc 1) (Z 1)) = _
    rw [A1_0_eval, iterBy_itT iterBy_dbl le_rfl _ (zf L1) c1 good_c1 counts_z1 (Z 1), μ_zero1]
  rw [hR] at key
  set K := A0 1 (P (B 2).base 0) dbl with hK
  have hL : itO c1 (2 ^ (ω ^ (ω ^ t0))) 0 ≤
      μ 1 (Ch (B 2).base (RA θ) L1 0 dbl (zf L1) 0 (Sc 1) (Z 1)) := by
    change _ ≤ μ 1 ((B 2).base.sup (fun n => K^[n] (zf L1)) 0 (Sc 1) (Z 1))
    refine le_trans ?_ (μ_le_sup2 _ 2 _)
    change _ ≤ μ 1 (K (K (zf L1)) 0 (Sc 1) (Z 1))
    rw [hK, A0_1_eval, μ_zero1, opow_zero]
    rw [iterBy_P0_itT 1 iterBy_dbl le_rfl _ cK good_cK counts_K (Z 1), μ_zero1, opow_one]
    have h2 : itO cK 2 0 ≤ itO cK (2 ^ ω) 0 :=
      itO_count_mono good_cK (Ordinal.left_le_opow 2 omega0_pos) 0
    refine le_trans ?_ h2
    rw [itO_two]
    have ht0 : cK 0 = t0 := by unfold cK t0; rw [opow_zero, opow_one]
    rw [ht0]
    exact itO_mono good_c1 _ zero_le
  have hlt : itO c1 (2 ^ θ (zf L1) (Z 1)) 0 < itO c1 (2 ^ (ω ^ (ω ^ t0))) 0 :=
    itO_lt_count good_c1 c1_lt ((opow_lt_opow_iff_right one_lt_two).2 hθ) 0
  exact absurd (hlt.trans_le hL) (not_lt.2 key)

theorem one_le_t0 : 1 ≤ t0 := by
  have h : itO c1 1 0 ≤ t0 := itO_count_mono good_c1 (Order.one_le_iff_ne_zero.2
    (opow_ne_zero _ two_ne_zero)) 0
  rw [itO_one] at h
  exact le_trans (by simp [c1]) h

theorem reqLeaf0_AD_fails_rel :
    ¬ Le (B 2).base 1 (Ch (B 2).base (RA relθ) L1 0 dbl) (RA relθ 1 0 dbl) :=
  reqLeaf0_AD_fails relθ (by
    rw [relθ_z, opow_lt_opow_iff_right one_lt_omega0]
    exact (natCast_lt_omega0 2).trans_le (Ordinal.left_le_opow ω
      (zero_lt_one.trans_le one_le_t0)))

/-! ### One read is exact -/

theorem rel_zj (y : T 1) : rel (zf j) y = ω ^ μ 1 y := by
  unfold rel; rw [counts_zj]; unfold cj; rw [Ordinal.add_sub_cancel]

/-- **For the one-read list `j` the relative reader is exact at `mark0`**: material and atom
have the same count at every `X_1` bottom (forest argument `dbl`, point `zf j`). -/
theorem mark0_single_read_exact (y : T 1) :
    μ 1 (Num (B 2).base (RA relθ) j 2 (P (B 2).base 1) (P (B 2).base 0) dbl (zf j) 0 (Sc 1) y) =
      μ 1 (RA relθ 1 1 (P (B 2).base 0) dbl (zf j) 0 (Sc 1) y) := by
  change μ 1 (A0 2 (P (B 2).base 1) (P (B 2).base 0) dbl (zf j) 0 (Sc 1) y) =
    μ 1 (A1 relθ 1 (P (B 2).base 0) dbl (zf j) 0 (Sc 1) y)
  rw [A0_2_eval, A1_1_eval, iterBy_P1_itT _ iterBy_dbl le_rfl (zf j) cj good_cj counts_zj y,
    iterBy_P0_itT _ iterBy_dbl le_rfl (zf j) cj good_cj counts_zj y]
  unfold relθ; rw [rel_zj]

end LogicUnity.CrossRepo.Gain2Relative

#print axioms LogicUnity.CrossRepo.Gain2Relative.itO_add
#print axioms LogicUnity.CrossRepo.Gain2Relative.itO_mul
#print axioms LogicUnity.CrossRepo.Gain2Relative.readAll_zero
#print axioms LogicUnity.CrossRepo.Gain2Relative.iterBy_itT
#print axioms LogicUnity.CrossRepo.Gain2Relative.iterBy_P0_itT
#print axioms LogicUnity.CrossRepo.Gain2Relative.iterBy_P1_itT
#print axioms LogicUnity.CrossRepo.Gain2Relative.mark0_AD_fails
#print axioms LogicUnity.CrossRepo.Gain2Relative.mark0_AD_fails_rel
#print axioms LogicUnity.CrossRepo.Gain2Relative.mark0_AD_fails_abs
#print axioms LogicUnity.CrossRepo.Gain2Relative.reqLeaf0_AD_fails_rel
#print axioms LogicUnity.CrossRepo.Gain2Relative.mark0_single_read_exact
