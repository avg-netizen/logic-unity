import LogicUnity.CrossRepo.Wilken2021W55NativeClosedRoof

namespace LogicUnity.CrossRepo.Wilken2021W56ClosedRoofBaseChange
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal
open LogicUnity.CrossRepo.RnLimitAtoms
open LogicUnity.CrossRepo.RnUpperWitness
open LogicUnity.CrossRepo.RnRootsEps (isoE_of_principal translate P_eq')
open LogicUnity.CrossRepo.RnSerialCalibration (P P_pos rows2_rows1 rows_refl)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall IsoBelow)
open LogicUnity.CrossRepo.Wilken2021W55NativeClosedRoof

variable {R : Rows}

theorem base_interior (hR : presents (· ≤ 2) false R) {D : Ord}
    (wall : OpenWall R D) (ap : IsPrincipal (· + ·) D) (oneD : 1< D) (gtP : P< D)
    (reach : ∀ t< D, R 1 D (D+t)) {b : Ord} (b0 : 0< b) (bD : b< D) :
    ¬ R 1 (D+b) (D+D) := by
  intro h
  by_cases hb : P+1≤ b
  · have k := translate hR wall ap oneD gtP hb bD.le (fun z hz hz' => by
        have eq := Ordinal.add_sub_cancel_of_le hz
        rw [← eq] at hz' ⊢
        exact reach _ ((add_lt_add_iff_left _).1 hz')) (Or.inl rfl)
    exact wall b bD D le_rfl (k.1 h)
  · have small : b≤ LogicUnity.CrossRepo.RnTopPoint.w+LogicUnity.CrossRepo.RnTopPoint.e := by
      have e := Order.lt_add_one_iff.1 (lt_of_not_ge hb)
      rwa [P_eq'] at e
    apply LogicUnity.CrossRepo.RnAnFamily.interior_of_iso hR wall
      (isoE_of_principal hR wall ap oneD gtP) b0 small
    refine rows1_between' hR ?_ ?_ h
    · calc D+b ≤ D+(LogicUnity.CrossRepo.RnTopPoint.w+LogicUnity.CrossRepo.RnTopPoint.e) :=
            (add_le_add_iff_left _).2 small
        _ ≤ D+LogicUnity.CrossRepo.RnTopPoint.w+LogicUnity.CrossRepo.RnTopPoint.e+1 := by
          rw [← add_assoc D]; exact le_self_add
    · rw [add_assoc D,← P_eq',add_assoc]
      exact (add_le_add_iff_left _).2 (add_one_le_of_lt gtP)

theorem closed_interior_of_iso (hR : presents (· ≤ 2) false R) {D L : Ord}
    (d0 : 0< D) (lim : ∀ t< D, t+1< D)
    (iso : IsoBelow R D L D)
    (bad : ∀ b, 0< b → b< D → ¬ R 1 (D+b) (D+D))
    {b : Ord} (b0 : 0< b) (bD : b< D) :
    ¬ R 1 (L+b) (L+D) := by
  intro h
  apply bad b b0 bD
  have hb0 : D+b < D+D := (add_lt_add_iff_left _).2 bD
  refine Proofs.N61.rowOne_right_at_limit hR (by decide) hb0 ?_ ?_
  · intro a ha
    by_cases hh : D≤ a
    · have ea := Ordinal.add_sub_cancel_of_le hh
      have hlt : a-D < D := by rw [← add_lt_add_iff_left D,ea]; exact ha
      refine ⟨D+(a-D+1), (add_lt_add_iff_left _).2 (lim _ hlt),?_⟩
      conv_lhs => rw [← ea]
      exact (add_lt_add_iff_left _).2 (lt_add_one _)
    · exact ⟨D,by simpa using (add_lt_add_iff_left D).2 d0,lt_of_not_ge hh⟩
  · intro t hb' ht
    have he : D ≤ t := le_self_add.trans hb'
    have et := Ordinal.add_sub_cancel_of_le he
    have dt : t-D < D := by rw [← add_lt_add_iff_left D,et]; exact ht
    have bd : b ≤ t-D := by rw [← add_le_add_iff_left D,et]; exact hb'
    have H := rows1_between' hR ((add_le_add_iff_left _).2 bd)
      ((add_le_add_iff_left _).2 dt.le) h
    rw [← et]
    exact (iso b (t-D) bd dt).1.mpr H

noncomputable abbrev smallE (n : ℕ) : Ord := ε_ ((n+1:ℕ):Ord)
noncomputable abbrev bigE : Ord := ε_ ω

theorem small_lt_big (n : ℕ) : smallE n< bigE :=
  (veblen_right_strictMono 1) (natCast_lt_omega0 _)

theorem finite_top_roof (hR : presents (· ≤ 2) false R) (n : ℕ) {b : Ord}
    (hb : b< smallE n) :
    (R 1 (X (smallE n)+b) (Y (smallE n)) ↔ b=0) ∧
    (R 2 (X (smallE n)+b) (Y (smallE n)) ↔ b=0) := by
  let D := smallE n
  have roots := roots_eps_nat hR (n+1)
  have wall := openWall_eps_nat hR n
  have gt := P_lt_eps_succ n
  have oneD := one_lt_eps_succ n
  have ap := eps_principal ((n+1:ℕ):Ord)
  have reach : ∀ x< D, R 1 D (D+x) := by
    intro x hx
    simpa only [Nat.cast_one,mul_one] using roots.blk 1 le_rfl x hx
  have lev : X D<ε_ (ω ^ ((1:ℕ):Ord)) := by
    simpa [X,D,smallE] using eps_nat_mul_omega_lt_eps_omega (n+1)
  have iso : IsoBelow R D (X D) D :=
    blockIso_lt hR le_rfl roots.lim ((Ordinal.le_mul_left D omega0_pos).trans_lt lev)
      lev reach roots.top
  have hn : 0< b → ¬ R 1 (X D+b) (Y D) := fun h =>
    closed_interior_of_iso hR roots.pos roots.lim iso
      (fun _ => base_interior hR wall ap oneD gt reach) h hb
  have H : R 2 (X D) (Y D) := by simpa [X,Y,D,smallE,mul_add_one] using pair_eps_nat hR (n+1)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    by_contra p
    exact hn (pos_iff_ne_zero.2 p) h
  · rintro rfl
    simpa using rows2_rows1 hR H
  · intro h
    by_contra p
    exact hn (pos_iff_ne_zero.2 p) (rows2_rows1 hR h)
  · rintro rfl
    simpa using H

def offsets (n : ℕ) (a : Ord) : Prop := a< smallE n ∨ a=bigE

noncomputable def patch (n : ℕ) (a : Ord) : Ord := if a=bigE then smallE n else a

theorem patch_order (n : ℕ) {a b : Ord}
    (ha : offsets n a) (hb : offsets n b) :
    patch n a < patch n b ↔ a< b := by
  rcases ha with ha|rfl <;> rcases hb with hb|rfl
  · simp [patch,(ha.trans (small_lt_big n)).ne,(hb.trans (small_lt_big n)).ne]
  · simp [patch,(ha.trans (small_lt_big n)).ne,ha,ha.trans (small_lt_big n)]
  · simp [patch,(hb.trans (small_lt_big n)).ne,hb.not_gt,(hb.trans (small_lt_big n)).not_gt]
  · simp

theorem base_change_chart (hR : presents (· ≤ 2) false R) (n : ℕ) {a b : Ord}
    (ha : offsets n a) (hb : offsets n b) (hab : a≤ b) :
    (R 1 (X bigE+a) (X bigE+b) ↔ R 1 (X (smallE n)+patch n a) (X (smallE n)+patch n b)) ∧
    (R 2 (X bigE+a) (X bigE+b) ↔ R 2 (X (smallE n)+patch n a) (X (smallE n)+patch n b)) := by
  let B := blockData_eps_omega hR
  rcases hb with hb|rfl
  · have la : a < smallE n := hab.trans_lt hb
    have smallX : X (smallE n) < bigE := by
      simpa [X,smallE,bigE] using eps_nat_mul_omega_lt_eps_omega (n+1)
    have largeX : bigE ≤ X bigE := Ordinal.le_mul_left _ omega0_pos
    have iso : IsoBelow R (X bigE) (X (smallE n)) (smallE n) :=
      blockIso_lt hR B.hm (roots_eps_nat hR (n+1)).lim B.lev
        (smallX.trans_le largeX |>.trans B.lev)
        (fun _ x => B.top hR _ (x.trans (small_lt_big n))) (roots_eps_nat hR (n+1)).top
    simpa only [patch,if_neg (la.trans (small_lt_big n)).ne,if_neg (hb.trans (small_lt_big n)).ne]
      using iso a b hab hb
  · rcases ha with ha|rfl
    · simp only [patch,if_neg (ha.trans (small_lt_big n)).ne]
      exact ⟨(rowOne_block_roof_iff hR B (ha.trans (small_lt_big n))).trans
          (finite_top_roof hR n ha).1.symm,
        (rowTwo_block_roof_iff hR B (ha.trans (small_lt_big n))).trans
          (finite_top_roof hR n ha).2.symm⟩
    · exact ⟨iff_of_true (rows_refl hR one_pos (by decide) _) (rows_refl hR one_pos (by decide) _),
        iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)⟩

end LogicUnity.CrossRepo.Wilken2021W56ClosedRoofBaseChange

open LogicUnity.CrossRepo.Wilken2021W56ClosedRoofBaseChange
#print axioms base_interior
#print axioms closed_interior_of_iso
#print axioms finite_top_roof
#print axioms patch_order
#print axioms base_change_chart
