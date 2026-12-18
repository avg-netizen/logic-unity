import LogicUnity.CrossRepo.RelativeRowTwoSkeleton

/-! # Lemma 8.3 for the relative rows, from the Recurrence Theorem for Small Intervals

Carlson, *Structural Properties of `R₂`, Part I*, Lemma 8.3, for `rel1 ρ`, `rel2 ρ` and every
`0 < ρ`: in the component `[κ, L]` of a divisible relative `≤₁`-minimal point `κ` with
`κ < L`, every `≤₂`-minimal multiple `ν` of `κ` has `≤₁`-reach exactly `L`.  The input is
Theorem 8.1 for `κ` (`RelSmallIntervals ρ κ`).

With `dvd2_of_noAcross` and `dvd1_of_shift` this gives `blockLaws_of_smallIntervals`: the
whole skeleton of `RelativeRowTwoSkeleton` holds for a component as soon as Theorem 8.1 holds at
its root.

Helpers of independent use: `restrict_cover`, `shift_cover` (translation by a multiple of `κ`
is a covering on `(0, κ]`), `cofinal_cover_below` (Lemma 3.5.1 moved below any multiple of
`κ`), `pad_cover` (Lemma 3.9 with a divisible separator). -/

namespace LogicUnity.CrossRepo.RelativeRowTwoReach

open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O BinaryRow rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le rel2_le_rel1
  rel1_refl proper_rel1_dvd)
open RnKappaIndex (Min1 Wall IsLh)
open RnCarlson2016Part1Sec2
open LogicUnity.CrossRepo.DotWilkenHeight (rel2_refl relative_first_between relative_first_trans
  relative_second_trans strict_rel1_pos rel_strict_mult_cofinal rel_divisibles_le_floor
  relative_fOp_shift_grid relative_fOp_below_grid)
open LogicUnity.CrossRepo.RelativeRowTwoLaws
open LogicUnity.CrossRepo.RelativeRowTwoSkeleton

/-- A covering restricts to a closed subset. -/
theorem restrict_cover {ρ : O} {r s : BinaryRow} {S T : Set O} {h : O → O}
    (H : IsRhoCovering ρ r s S h) (sub : T ⊆ S) (cl : IsRhoClosed ρ T) :
    IsRhoCovering ρ r s T h :=
  ⟨cl, ⟨H.2.1.1.mono sub, fun x hx y hy i hi => H.2.1.2 x (sub hx) y (sub hy) i hi⟩,
    fun x hx y hy => H.2.2 x (sub hx) y (sub hy)⟩

/-- Translation by a multiple `δ` of `κ` (with `ρ ∣ δ`) is a covering of any closed subset of
`(0, κ]`; this is Theorem 8.1(2). -/
theorem shift_cover {ρ κ δ : O} (p : 0 < ρ) (T : RelSmallIntervals ρ κ) (kd : κ ∣ δ)
    (rd : ρ ∣ δ) {Z : Set O} (cl : IsRhoClosed ρ Z) (pos : ∀ z ∈ Z, 0 < z)
    (lt : ∀ z ∈ Z, z ≤ κ) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) Z (fun z => δ + z) := by
  refine ⟨cl, ⟨fun x _ y _ xy => (add_lt_add_iff_left δ).2 xy, ?_⟩, ?_⟩
  · intro x _ y _ i _
    rw [relative_fOp_shift_grid p rd]
    exact ⟨fun e => by rw [e], fun e => add_left_cancel e⟩
  · intro x hx y hy
    rcases le_or_gt x y with xy | yx
    · have S := T.shift δ kd x y (pos x hx) xy (lt y hy)
      exact ⟨S.1.2, S.2.2⟩
    · exact ⟨fun r => absurd (rel1_le r) (not_le.2 yx), fun r => absurd (rel2_le r) (not_le.2 yx)⟩

theorem next_multiple_le {κ q ν : O} (h : κ ∣ ν) (lt : κ * q < ν) : κ * q + κ ≤ ν := by
  obtain ⟨q', rfl⟩ := h
  have hq : q < q' := by
    by_contra hc
    exact lt.not_ge (mul_le_mul_right (not_lt.1 hc) κ)
  rw [← mul_add_one]
  exact mul_le_mul_right (Order.add_one_le_of_lt hq) κ

theorem dvd_mul_left_of {ρ κ q : O} (rk : ρ ∣ κ) : ρ ∣ κ * q := by
  obtain ⟨c, rfl⟩ := rk
  exact ⟨c * q, (mul_assoc _ _ _)⟩

/-- Multiples of `ρ` are cofinal below every positive multiple `ν` of `κ`. -/
theorem dvd_cofinal_below {ρ κ L ν : O} (p : 0 < ρ) (rk : ρ ∣ κ) (kL : κ < L)
    (hκL : rel1 ρ κ L) (kν : κ ∣ ν) {u : O} (uν : u < ν) : ∃ z, u < z ∧ z < ν ∧ ρ ∣ z := by
  have kp : 0 < κ := strict_rel1_pos p kL hκL
  set δ := κ * (u / κ)
  have tk : u % κ < κ := Ordinal.mod_lt u kp.ne'
  obtain ⟨z₀, tz, zk, zd⟩ := rel_strict_mult_cofinal p kL hκL (u % κ) tk
  have eu : δ + u % κ = u := Ordinal.div_add_mod u κ
  have hnext : δ + κ ≤ ν := next_multiple_le kν ((le_self_add.trans_eq eu).trans_lt uν)
  refine ⟨δ + z₀, ?_, ((add_lt_add_iff_left δ).2 zk).trans_le hnext, ?_⟩
  · calc u = δ + u % κ := eu.symm
      _ < δ + z₀ := (add_lt_add_iff_left δ).2 tz
  · obtain ⟨a, ha⟩ := (dvd_mul_left_of rk : ρ ∣ δ)
    obtain ⟨b, hb⟩ := zd
    exact ⟨a + b, by rw [mul_add, ← ha, ← hb]⟩

/-- **Lemma 3.5.1 moved below a multiple of `κ`.**  If `κ ≤₁ ξ`, a closed `Y ⊆ [κ, ξ)` has
coverings in `(u, ν)` for every `u < ν`, `ν` a multiple of `κ`. -/
theorem cofinal_cover_below {ρ κ ν ξ u : O} (p : 0 < ρ) (rk : ρ ∣ κ)
    (T : RelSmallIntervals ρ κ) (kp : 0 < κ) (kν : κ ∣ ν) (hκξ : rel1 ρ κ ξ)
    {Y : Finset O} (Ycl : IsRhoClosed ρ (↑Y : Set O)) (Yin : ∀ y ∈ Y, κ ≤ y ∧ y < ξ)
    (uν : u < ν) :
    ∃ g : O → O, IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y : Set O) g ∧
      ∀ y ∈ Y, u < g y ∧ g y < ν := by
  classical
  set δ := κ * (u / κ)
  set t := u % κ
  have tk : t < κ := Ordinal.mod_lt u kp.ne'
  have eu : δ + t = u := Ordinal.div_add_mod u κ
  have hnext : δ + κ ≤ ν := next_multiple_le kν ((le_self_add.trans_eq eu).trans_lt uν)
  let X₀ : Finset O := {t, fOp ρ 0 t}
  have x0 : ∀ x ∈ X₀, x < κ := by
    intro x hx
    have e : x = t ∨ x = fOp ρ 0 t := by simpa [X₀] using hx
    rcases e with rfl | rfl
    · exact tk
    · exact (fOp_zero_le ρ t).trans_lt tk
  have cl : IsRhoClosed ρ (↑(X₀ ∪ Y) : Set O) := by
    rw [Finset.coe_union]; exact lemma_2_2_4_union (floor_pair_closed p t) Ycl
  obtain ⟨h, H, hxy, hb, -⟩ := (rel1_spec.1 hκξ).2 X₀ Y x0 Yin cl
  have HY : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y : Set O) h :=
    restrict_cover H.1 (by rw [Finset.coe_union]; exact Set.subset_union_right) Ycl
  have tlt : ∀ y ∈ Y, t < h y := fun y hy => hxy t (by simp [X₀]) y hy
  have Scov : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (h '' ↑Y) (fun z => δ + z) := by
    apply shift_cover p T ⟨u / κ, rfl⟩ (dvd_mul_left_of rk) (lemma_2_9_3 p HY)
    · rintro _ ⟨y, hy, rfl⟩; exact bot_le.trans_lt (tlt y hy)
    · rintro _ ⟨y, hy, rfl⟩; exact (hb y hy).le
  refine ⟨(fun z => δ + z) ∘ h, lemma_2_9_1 HY subset_rfl Scov, fun y hy => ⟨?_, ?_⟩⟩
  · change u < δ + h y
    rw [← eu]; exact (add_lt_add_iff_left δ).2 (tlt y hy)
  · change δ + h y < ν
    exact ((add_lt_add_iff_left δ).2 (hb y hy)).trans_le hnext

/-- **Lemma 3.9 with a divisible separator.**  A covering `g` of `Y ⊆ [ν, ∞)` into `[s, ν)`,
extended by the identity on a closed `X < s`, is a covering, provided no `≤₂` edge goes from
`X` to `Y`. -/
theorem pad_cover {ρ ν s : O} (p : 0 < ρ) (sd : ρ ∣ s) {X Y : Set O} {g : O → O}
    (Xs : ∀ x ∈ X, x < s) (Yν : ∀ y ∈ Y, ν ≤ y) (sν : s ≤ ν) (Xcl : IsRhoClosed ρ X)
    (G : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) Y g) (gs : ∀ y ∈ Y, s ≤ g y)
    (gν : ∀ y ∈ Y, g y < ν) (no2 : ∀ x ∈ X, ∀ y ∈ Y, ¬ rel2 ρ x y) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (X ∪ Y) (fun z => if z < ν then z else g z) := by
  classical
  let f (z : O) := if z < ν then z else g z
  have F0 (x : O) (hx : x ∈ X) : f x = x := if_pos ((Xs x hx).trans_le sν)
  have F1 (y : O) (hy : y ∈ Y) : f y = g y := if_neg (not_lt.2 (Yν y hy))
  have above (z : O) (hz : s ≤ z) (i : O) : s ≤ fOp ρ i z := by
    rw [← Ordinal.add_sub_cancel_of_le hz, relative_fOp_shift_grid p sd]
    exact le_self_add
  have Ys (y : O) (hy : y ∈ Y) : s ≤ y := sν.trans (Yν y hy)
  change IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (X ∪ Y) f
  refine ⟨lemma_2_2_4_union Xcl G.1, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy xy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rwa [F0 x hx, F0 y hy]
    · rw [F0 x hx, F1 y hy]
      exact (Xs x hx).trans_le (gs y hy)
    · exact False.elim ((Xs y hy).not_ge ((Ys x hx).trans xy.le))
    · rw [F1 x hx, F1 y hy]
      exact G.2.1.1 hx hy xy
  · intro x hx y hy i ip
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [F0 x hx, F0 y hy]
    · rw [F0 x hx, F1 y hy]
      have Lx := relative_fOp_below_grid p sd ip (Xs x hx)
      exact iff_of_false (Lx.trans_le (Ys y hy)).ne (Lx.trans_le (gs y hy)).ne
    · rw [F1 x hx, F0 y hy]
      exact iff_of_false ((Xs y hy).trans_le (above x (Ys x hx) i)).ne.symm
        ((Xs y hy).trans_le (above _ (gs x hx) i)).ne.symm
    · rw [F1 x hx, F1 y hy]
      exact G.2.1.2 x hx y hy i ip
  · intro x hx y hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [F0 x hx, F0 y hy]; exact ⟨id, id⟩
    · rw [F0 x hx, F1 y hy]
      exact ⟨fun r => relative_first_between ((Xs x hx).le.trans (gs y hy))
          ((gν y hy).le.trans (Yν y hy)) r,
        fun r => (no2 x hx y hy r).elim⟩
    · rw [F1 x hx, F0 y hy]
      exact ⟨fun r => ((Xs y hy).not_ge ((Ys x hx).trans (rel1_le r))).elim,
        fun r => ((Xs y hy).not_ge ((Ys x hx).trans (rel2_le r))).elim⟩
    · rw [F1 x hx, F1 y hy]
      exact G.2.2 x hx y hy

/-- **Carlson Lemma 8.3, relative form.**  In the component `[κ, L]` of a divisible relative
`≤₁`-minimal `κ < L` satisfying Theorem 8.1, every `≤₂`-minimal multiple `ν` of `κ` has
`≤₁`-reach `L`. -/
theorem reach_of_small_intervals {ρ κ L ν : O} (p : 0 < ρ) (rk : ρ ∣ κ)
    (R : IsLh (rel1 ρ) κ L) (kL : κ < L) (T : RelSmallIntervals ρ κ)
    (κν : κ ≤ ν) (νL : ν ≤ L) (kν : κ ∣ ν) (m : Min2 ρ ν) : IsLh (rel1 ρ) ν L := by
  classical
  have kp : 0 < κ := strict_rel1_pos p kL R.1
  have νp : 0 < ν := kp.trans_le κν
  have νd : ρ ∣ ν := dvd_trans rk kν
  have main : ∀ ξ, ν ≤ ξ → ξ ≤ L → rel1 ρ ν ξ := by
    intro ξ
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      intro νξ ξL
      refine rel1_spec.2 ⟨νξ, ?_⟩
      intro X Y xν yI cl
      have hκξ : rel1 ρ κ ξ := relative_first_between (κν.trans νξ) ξL R.1
      have fl (z : O) (hz : z ∈ (↑(X ∪ Y) : Set O)) : fOp ρ 0 z ∈ (↑(X ∪ Y) : Set O) :=
        (lemma_2_2_3_f0 p).1 cl z hz
      have Ycl : IsRhoClosed ρ (↑Y : Set O) := by
        apply (lemma_2_2_3_f0 p).2
        intro y hy
        have hy' : y ∈ Y := hy
        have ge : ν ≤ fOp ρ 0 y := by
          rcases (yI y hy').1.lt_or_eq with lt | e
          · exact rel_divisibles_le_floor p νd lt
          · rw [← e]; exact ((fOp_zero_eq_self_iff_dvd p).2 νd).ge
        have mem := fl y (by simp [hy'])
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at mem
        rcases mem with mx | my
        · exact ((xν _ mx).not_ge ge).elim
        · exact my
      have Xcl : IsRhoClosed ρ (↑X : Set O) := by
        apply (lemma_2_2_3_f0 p).2
        intro x hx
        have hx' : x ∈ X := hx
        have mem := fl x (by simp [hx'])
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at mem
        rcases mem with mx | my
        · exact mx
        · exact (((fOp_zero_le ρ x).trans_lt (xν x hx')).not_ge (yI _ my).1).elim
      have mlt : X.sup id < ν := (Finset.sup_lt_iff νp).2 xν
      obtain ⟨s, ms, sν, sd⟩ := dvd_cofinal_below p rk kL R.1 kν mlt
      obtain ⟨g, G, gb⟩ := cofinal_cover_below p rk T kp kν hκξ Ycl
        (fun y hy => ⟨κν.trans (yI y hy).1, (yI y hy).2⟩) sν
      have Xs : ∀ x ∈ X, x < s := fun x hx => (Finset.le_sup (f := id) hx).trans_lt ms
      have no2 : ∀ x ∈ (↑X : Set O), ∀ y ∈ (↑Y : Set O), ¬ rel2 ρ x y := by
        intro x hx y hy
        have hx' : x ∈ X := hx
        have hy' : y ∈ Y := hy
        exact no_rel2_into_reach_of_min2 p m (xν x hx')
          (ih y (yI y hy').2 (yI y hy').1 ((yI y hy').2.le.trans ξL))
      have P := pad_cover p sd (X := ↑X) (Y := ↑Y) Xs (fun y hy => (yI y hy).1) sν.le Xcl G
        (fun y hy => (gb y hy).1.le) (fun y hy => (gb y hy).2) no2
      refine ⟨fun z => if z < ν then z else g z, ⟨?_, ?_⟩, ?_, ?_, fun _ _ => trivial⟩
      · rw [Finset.coe_union]; exact P
      · intro x hx; exact if_pos (xν x hx)
      · intro x hx y hy
        change x < (if y < ν then y else g y)
        rw [if_neg (not_lt.2 (yI y hy).1)]
        exact (Xs x hx).trans (gb y hy).1
      · intro y hy
        change (if y < ν then y else g y) < ν
        rw [if_neg (not_lt.2 (yI y hy).1)]
        exact (gb y hy).2
  exact ⟨main L νL le_rfl,
    fun y hy => R.2 (relative_first_trans p (relative_first_between κν νL R.1) hy)⟩

/-- **The skeleton's inputs from Theorem 8.1 alone.**  For a divisible relative `≤₁`-minimal
`κ` with reach `L > κ`, Carlson's Theorem 8.1 at `κ` gives `RelBlockLaws ρ κ L`, hence every
result of `RelativeRowTwoSkeleton` §§ 8.4–8.6 for the component `[κ, L]`. -/
theorem blockLaws_of_smallIntervals {ρ κ L : O} (p : 0 < ρ) (rk : ρ ∣ κ)
    (K : Min1 (rel1 ρ) κ) (R : IsLh (rel1 ρ) κ L) (kL : κ < L)
    (T : RelSmallIntervals ρ κ) : RelBlockLaws ρ κ L where
  pos := strict_rel1_pos p kL R.1
  rdvd := rk
  min1 := K
  lh := R
  dvd2 := fun hd h2 => dvd2_of_noAcross (strict_rel1_pos p kL R.1) T hd h2
  dvd1 := fun hd h1 => dvd1_of_shift p (strict_rel1_pos p kL R.1) K T hd h1
  reach := fun a b c d => reach_of_small_intervals p rk R kL T a b c d

end LogicUnity.CrossRepo.RelativeRowTwoReach

#print axioms LogicUnity.CrossRepo.RelativeRowTwoReach.shift_cover
#print axioms LogicUnity.CrossRepo.RelativeRowTwoReach.cofinal_cover_below
#print axioms LogicUnity.CrossRepo.RelativeRowTwoReach.pad_cover
#print axioms LogicUnity.CrossRepo.RelativeRowTwoReach.reach_of_small_intervals
#print axioms LogicUnity.CrossRepo.RelativeRowTwoReach.blockLaws_of_smallIntervals
