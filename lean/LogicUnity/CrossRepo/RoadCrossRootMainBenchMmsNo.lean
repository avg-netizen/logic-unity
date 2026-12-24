import LogicUnity.CrossRepo.RoadCrossRootMainBenchRpcMov
import LogicUnity.CrossRepo.RoadCrossRootMainBenchRpcDet

/-!
# Stops made with the maps that respect ω·ξ: no finite hulls

The maps are the strictly increasing σ from the points of a world α to the ordinals with σ(ω·x) = ω·σ(x) whenever x and ω·x are points (`GoE`, which is `ByMov` for ξ ↦ ω·ξ). `ClM GoE A`: A contains 0 and
with x < y the first point where x cannot go while y stays.

* `fixed_mem`: **a finite closed set contains every point with ω·x = x that is not above all its points.**
* `no_hull`: so no finite closed set has 0 and a point ≥ ω^(ω+1). `no_hull_pair`: {0, ω^(ω+1)} is in no finite closed set, in any world.
* `GoL`: the weaker class, where σ(ω·x) = ω·σ(x) is asked only for ω·x ≠ x. `loop_pair`: there {0, ω^(ω+1)} is closed itself.
* `closed_clS`: for both classes a finite closed set is closed for `rep S`, S = ω·ξ.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb Right sm_lt)

set_option autoImplicit false
universe u

variable {α : Ordinal.{u}}

/-- x goes to z and y stays, by a strictly increasing map that respects ω·ξ. -/
def GoE (x y z : Iio α) : Prop := ByMov (fun x : Ordinal.{u} => ω * x) x y z

/-- The same, where the points with ω·x = x are free. -/
def GoL (x y z : Iio α) : Prop := ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ (∀ x y : Iio α, ω * (x : Ordinal.{u}) = y → x ≠ y → ω * σ x = σ y) ∧ σ x = z ∧ σ y = y

theorem GoE.goL {x y z : Iio α} : GoE x y z → GoL x y z := fun ⟨σ, h, r, e⟩ => ⟨σ, h, fun x y k _ => r x y k, e⟩

/-- **Closed**: 0 and the stops. -/
def ClM (R : Iio α → Iio α → Iio α → Prop) (A : Set (Iio α)) : Prop := (∀ x : Iio α, (x : Ordinal.{u}) = 0 → x ∈ A) ∧ ClBy R A

theorem go_self (x y : Iio α) : GoE x y x := ⟨fun x => x, fun _ _ l => l, fun _ _ e => e, rfl, rfl⟩

/-- Below a point where x cannot go there is a point of A above x. -/
theorem stop_mem {R : Iio α → Iio α → Iio α → Prop} (self : ∀ x y, R x y x) {A : Set (Iio α)} (cA : ClBy R A) {x y w : Iio α} (hx : x ∈ A) (hy : y ∈ A) (l : x < y) (h1 : x ≤ w) (h2 : w ≤ y) (h3 : ¬ R x y w) :
    ∃ s ∈ A, x < s ∧ s ≤ w := by
  obtain ⟨s, hs, mn⟩ := WellFounded.has_min (wellFounded_lt (α := Iio α)) {z : Iio α | x ≤ z ∧ z ≤ y ∧ ¬ R x y z} ⟨w, h1, h2, h3⟩
  refine ⟨s, cA x hx y hy l s ⟨hs, fun z hz => not_lt.mp (mn z hz)⟩, lt_of_le_of_ne hs.1 fun e => hs.2.2 (e ▸ self x y), not_lt.mp (mn w ⟨h1, h2, h3⟩)⟩

theorem le_om (x : Ordinal.{u}) : x ≤ ω * x := mulS.le_apply

/-- The successor is no multiple of ω. -/
theorem om_succ (x q : Ordinal.{u}) : ω * q ≠ x + 1 := fun h => (om_val x 0).mp ⟨q, by rw [h, opow_zero]⟩ rfl

/-- A point that S moves cannot go to a point that S fixes. -/
theorem no_go_fixed {x y w : Iio α} (hx : ω * (x : Ordinal.{u}) ≠ x) (hw : ω * (w : Ordinal.{u}) = w) (l : x < w) : ¬ GoL x y w := by
  rintro ⟨σ, hσ, r, e, -⟩
  have lt : ω * (x : Ordinal.{u}) < α := lt_trans (by conv_rhs => rw [← hw]
                                                      exact mulS (show (x : Ordinal.{u}) < w from l)) w.2
  have a : x < ⟨ω * x, lt⟩ := Subtype.coe_lt_coe.mp (lt_of_le_of_ne (le_om _) (Ne.symm hx))
  have := r x ⟨ω * x, lt⟩ rfl a.ne
  rw [e, hw] at this
  exact absurd ((hσ a).trans_eq (this.symm.trans e.symm)) (lt_irrefl _)

/-- A value cannot go to the next point. -/
theorem no_go_succ {x y w : Iio α} {q : Ordinal.{u}} (hx : ω * q = x) (hw : (w : Ordinal.{u}) = x + 1) : ¬ GoE x y w := by
  rintro ⟨σ, -, r, e, -⟩
  have lq : q < α := ((le_om q).trans_eq hx).trans_lt x.2
  have := r ⟨q, lq⟩ x hx
  rw [e, hw] at this
  exact om_succ _ _ this

/-- **A finite closed set contains the points with ω·x = x below its last point.** -/
theorem fixed_mem {A : Set (Iio α)} (fA : A.Finite) (cA : ClM GoE A) {w y : Iio α} (hw : ω * (w : Ordinal.{u}) = w) (hy : y ∈ A) (l : w ≤ y) : w ∈ A := by
  rcases l.eq_or_lt with rfl | l
  · exact hy
  by_contra no
  have w0 : (w : Ordinal.{u}) ≠ 0 := fun h => no (cA.1 w h)
  have zα : (0 : Ordinal.{u}) < α := zero_le.trans_lt w.2
  obtain ⟨m, ⟨hm, lm⟩, mx⟩ := Set.exists_max_image {b ∈ A | b < w} id (fA.subset (Set.sep_subset _ _)) ⟨⟨0, zα⟩, cA.1 _ rfl, Subtype.coe_lt_coe.mp (pos_iff_ne_zero.mpr w0)⟩
  have my : m < y := lm.trans l
  by_cases f : ω * (m : Ordinal.{u}) = m
  · have le : (m : Ordinal.{u}) + 1 ≤ w := Order.succ_le_of_lt (show (m : Ordinal.{u}) < w from lm)
    have ne : (m : Ordinal.{u}) + 1 ≠ w := fun e => om_succ m w (hw.trans e.symm)
    obtain ⟨s, hs, h1, h2⟩ := stop_mem go_self cA.2 hm hy my (w := ⟨m + 1, Set.mem_Iio.mpr (le.trans_lt w.2)⟩) (Subtype.coe_le_coe.mp le_self_add) (Subtype.coe_le_coe.mp (le.trans (show (w : Ordinal.{u}) ≤ y from l.le))) (no_go_succ f rfl)
    have : s < w := Subtype.coe_lt_coe.mp ((show (s : Ordinal.{u}) ≤ m + 1 from h2).trans_lt (lt_of_le_of_ne le ne))
    exact absurd (mx s ⟨hs, this⟩) (not_le.mpr h1)
  · obtain ⟨s, hs, h1, h2⟩ := stop_mem go_self cA.2 hm hy my lm.le l.le fun h => no_go_fixed f hw lm h.goL
    rcases h2.eq_or_lt with rfl | h2
    · exact no hs
    · exact absurd (mx s ⟨hs, h2⟩) (not_le.mpr h1)

/-- The points with ω·x = x are the multiples of ω^ω. -/
theorem fix_iff {x : Ordinal.{u}} : ω * x = x ↔ ω ^ (ω : Ordinal.{u}) ∣ x := mul_eq_right_iff_opow_omega0_dvd

theorem fix_mul (c : Ordinal.{u}) : ω * (ω ^ (ω : Ordinal.{u}) * c) = ω ^ (ω : Ordinal.{u}) * c := fix_iff.mpr (dvd_mul_right _ _)

/-- **No finite closed set reaches ω^(ω+1).** -/
theorem no_hull {A : Set (Iio α)} (cA : ClM GoE A) {y : Iio α} (hy : y ∈ A) (big : ω ^ (ω + 1 : Ordinal.{u}) ≤ (y : Ordinal.{u})) : A.Infinite := by
  intro fA
  have lt (n : ℕ) : ω ^ (ω : Ordinal.{u}) * n < y := lt_of_lt_of_le (by rw [opow_add, opow_one]; exact (mul_lt_mul_iff_right₀ (pw_pos _)).mpr (natCast_lt_omega0 n)) big
  let f : ℕ → Iio α := fun n => ⟨_, (lt n).trans y.2⟩
  refine Set.infinite_of_injective_forall_mem (f := f) (fun a b e => ?_) (fun n => fixed_mem fA cA (fix_mul _) hy (Subtype.coe_le_coe.mp (lt n).le)) fA
  have := (mul_right_inj' (pw_pos (ω : Ordinal.{u})).ne').mp (congrArg Subtype.val e)
  exact_mod_cast this

/-- **The counterexample**: {0, ω^(ω+1)}, in every world that has this point. -/
theorem no_hull_pair (h : ω ^ (ω + 1 : Ordinal.{u}) < α) : ¬ ∃ A : Set (Iio α), A.Finite ∧ ClM GoE A ∧ {⟨0, zero_le.trans_lt h⟩, ⟨_, h⟩} ⊆ A :=
  fun ⟨_, fA, cA, sub⟩ => no_hull cA (sub (Or.inr rfl)) le_rfl fA

/-- **With free loops the pair (0, ω^(ω+1)) is closed.** -/
theorem loop_pair : ClM GoL {x : Iio α | (x : Ordinal.{u}) = 0 ∨ (x : Ordinal.{u}) = ω ^ (ω + 1 : Ordinal.{u})} := by
  refine ⟨fun x hx => Or.inl hx, ?_⟩
  rintro x hx y hy l s ⟨⟨h1, h2, h3⟩, -⟩
  have l : (x : Ordinal.{u}) < y := l
  rcases hy with k | k
  · rw [k] at l; exact absurd l (not_lt.mpr zero_le)
  rcases hx with q | q
  swap
  · rw [k, q] at l; exact absurd l (lt_irrefl _)
  rcases (show (s : Ordinal.{u}) ≤ y from h2).eq_or_lt with e | ls
  · exact Or.inr (e.trans k)
  refine absurd ?_ h3
  have pp : (0 : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := pw_pos _
  rw [k] at ls
  set c : Ordinal.{u} := (s : Ordinal.{u}) / ω ^ (ω : Ordinal.{u}) + 1 with hc
  have s1 : (s : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) * c := lt_mul_succ_div _ pp.ne'
  have s2 : ω ^ (ω : Ordinal.{u}) * c < ω ^ (ω + 1 : Ordinal.{u}) := by
    rw [opow_add, opow_one] at ls ⊢
    refine (mul_lt_mul_iff_right₀ pp).mpr ?_
    obtain ⟨m, hm⟩ := lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt pp.ne').mp ls)
    rw [hc, hm]; exact_mod_cast natCast_lt_omega0 (m + 1)
  classical
  refine ⟨fun v => if (v : Ordinal.{u}) = 0 then s else ω ^ (ω : Ordinal.{u}) * c + v, fun a b ab => ?_, fun a b e ne => ?_, if_pos q, ?_⟩
  · have ab : (a : Ordinal.{u}) < b := ab
    have b0 : (b : Ordinal.{u}) ≠ 0 := (zero_le.trans_lt ab).ne'
    simp only [if_neg b0]
    split_ifs
    · exact s1.trans_le le_self_add
    · exact (add_lt_add_iff_left _).mpr ab
  · have a0 : (a : Ordinal.{u}) ≠ 0 := fun h0 => ne (Subtype.ext (by rw [← e, h0, mul_zero]))
    have b0 : (b : Ordinal.{u}) ≠ 0 := by rw [← e]; exact ((pos_iff_ne_zero.mpr a0).trans_le (le_om _)).ne'
    simp only [if_neg a0, if_neg b0]
    rw [mul_add, fix_mul, e]
  · have y0 : (y : Ordinal.{u}) ≠ 0 := by rw [k]; exact (pw_pos _).ne'
    simp only [if_neg y0]
    rw [k]; exact pw_absorb s2 le_rfl

/-- **Finite closed sets are closed for `rep S`**, for both classes. -/
theorem closed_clS {R : Iio α → Iio α → Iio α → Prop} (up : ∀ x y z, R x y z → GoL x y z) (self : ∀ x y, R x y x) {A : Set (Iio α)} (fA : A.Finite) (cA : ClM R A) :
    ClS (fun x : Ordinal.{u} => ω * x) A := by
  refine ⟨?_, cA.1, ?_⟩
  · obtain ⟨n, c, hc, rfl⟩ := exists_tuple fA
    refine (cl_tuple hc).mpr fun i h => ⟨hc (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)), fun z h1 h2 => ?_⟩
    by_contra no
    obtain ⟨_, ⟨j, rfl⟩, a, b⟩ := stop_mem self cA.2 (y := c ⟨i+1, h⟩) ⟨_, rfl⟩ ⟨_, rfl⟩ (hc (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))) h1 h2.le fun k => no (by
      obtain ⟨σ, hσ, -, e⟩ := up _ _ _ k; exact ⟨σ, hσ, e⟩)
    have a := hc.lt_iff_lt.mp a
    have b := hc.lt_iff_lt.mp (b.trans_lt h2)
    rw [Fin.lt_def] at a b
    simp only at a b; omega
  · intro w y e hy
    by_contra no
    have ne : w ≠ y := fun k => no (k ▸ hy)
    have wy : w < y := lt_of_le_of_ne (Subtype.coe_le_coe.mp ((le_om _).trans_eq e)) ne
    have w0 : (w : Ordinal.{u}) ≠ 0 := fun h => no (cA.1 w h)
    obtain ⟨m, ⟨hm, lm⟩, mx⟩ := Set.exists_max_image {b ∈ A | b < w} id (fA.subset (Set.sep_subset _ _)) ⟨⟨0, Set.mem_Iio.mpr (zero_le.trans_lt (show (w : Ordinal.{u}) < α from w.2))⟩, cA.1 _ rfl, Subtype.coe_lt_coe.mp (pos_iff_ne_zero.mpr w0)⟩
    obtain ⟨s, hs, h1, h2⟩ := stop_mem self cA.2 hm hy (lm.trans wy) lm.le wy.le fun k => by
      obtain ⟨σ, hσ, r, e1, e2⟩ := up _ _ _ k
      have := r w y e ne
      rw [e2, ← e] at this
      have := (mul_right_inj' omega0_ne_zero).mp this
      exact absurd ((hσ lm).trans_eq this) (by rw [e1]; exact lt_irrefl _)
    rcases h2.eq_or_lt with rfl | h2
    · exact no hs
    · exact absurd (mx s ⟨hs, h2⟩) (not_le.mpr h1)

end LogicUnity.CrossRepo.MainBenchMrp
