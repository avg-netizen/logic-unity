import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpExt

/-!
# Closed sets are the sets in which nothing changes its meaning

Points are the ordinals below α, S is strictly increasing. Three properties of points are defined by one quantifier over the points: `ZeroIn` (no point is below x), `ValIn` (y = S z for a point z) and
`TightIn` (x can go to every point from x to below y while y stays). Read them with the quantifier restricted to a set A.

* `abs_iff`: **a nonempty set A is closed for S iff these three properties mean the same in A and in the world**, for the points of A. A may be infinite. No pattern, no copy and no "first point where x cannot go" is mentioned.
* `cl_abs`: for `Cl` alone: iff `TightIn` means the same.
* `other_facts`: **other facts do change**: {0, 1, ω} is closed for ξ ↦ ω·ξ; between 1 and ω there is a point, but none of the set, and S ω is a point, but not in the set. So the list of the three facts is a choice.
* `abs_hull`: so each finite set has a least absolute set around it, and it is finite.
* `abs_witness`: the same with witnesses: A contains a point below x for x ≠ 0, a point z with S z = y for each value y, and for x < y not tight a point below y where x cannot go.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set

set_option autoImplicit false
universe u

variable {α : Ordinal.{u}}

/-- x can go to z while y stays. -/
def Reach (x y z : Iio α) : Prop := ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = z ∧ σ y = y

/-- x can go to every point of A from x to below y while y stays. -/
def TightIn (A : Set (Iio α)) (x y : Iio α) : Prop := x < y ∧ ∀ z ∈ A, x ≤ z → z < y → Reach x y z

/-- y is S of a point of A. -/
def ValIn (S : Ordinal.{u} → Ordinal.{u}) (A : Set (Iio α)) (y : Iio α) : Prop := ∃ z ∈ A, S z = y

/-- No point of A is below x. -/
def ZeroIn (A : Set (Iio α)) (x : Iio α) : Prop := ∀ z ∈ A, ¬ z < x

/-- **Nothing changes its meaning in A.** -/
structure Absolute (S : Ordinal.{u} → Ordinal.{u}) (A : Set (Iio α)) : Prop where
  zero : ∀ x ∈ A, ZeroIn A x ↔ ZeroIn univ x
  val : ∀ y ∈ A, ValIn S A y ↔ ValIn S univ y
  tight : ∀ x ∈ A, ∀ y ∈ A, TightIn A x y ↔ TightIn univ x y

theorem tightIn_univ {x y : Iio α} : TightIn univ x y ↔ Tight x y := by simp [TightIn, Tight, Reach]

theorem zeroIn_univ {x : Iio α} : ZeroIn univ x ↔ (x : Ordinal.{u}) = 0 := by
  constructor
  · intro h
    by_contra q
    exact h ⟨0, Set.mem_Iio.mpr (zero_le.trans_lt (show (x : Ordinal.{u}) < α from x.2))⟩ (mem_univ _) (Subtype.coe_lt_coe.mp (pos_iff_ne_zero.mpr q))
  · intro h z _ l
    have : (z : Ordinal.{u}) < x := l
    rw [h] at this; exact absurd this (not_lt.mpr zero_le)

theorem reach_iff {x y z : Iio α} (l : x < y) : Reach x y z ↔ x ≤ z ∧ (z : Ordinal.{u}) + (y - x) ≤ y := move_two l

/-- Below the stop, and only there, x can go with y in its place. -/
theorem reach_lt {x y z : Iio α} (l : x < y) (h : x ≤ z) : Reach x y z ↔ (z : Ordinal.{u}) < stp x y := by
  have L := (stop_iff (z := ⟨stp x y, (stp_le l).trans_lt y.2⟩) l).mpr rfl
  constructor
  · intro H
    by_contra q
    have q : stp x y ≤ z := not_lt.mp q
    refine L.1.2.2 ((move_two l).mpr ⟨le_self_add, ?_⟩)
    exact (add_le_add_left q _).trans ((reach_iff l).mp H).2
  · intro H
    by_contra q
    refine absurd (L.2 (show z ∈ _ from ⟨h, ?_, q⟩)) (not_le.mpr H)
    exact (H.trans_le (stp_le l)).le

/-- **`Cl`: x, y are tight in A only if they are tight.** -/
theorem cl_abs {A : Set (Iio α)} : Cl A ↔ ∀ x ∈ A, ∀ y ∈ A, TightIn A x y ↔ TightIn univ x y := by
  constructor
  · intro cA x hx y hy
    refine ⟨fun ⟨l, H⟩ => ⟨l, fun z _ h1 h2 => ?_⟩, fun ⟨l, H⟩ => ⟨l, fun z _ => H z (mem_univ z)⟩⟩
    have m := cl_iff.mp cA x hx y hy l
    have e : stp x y = y := by
      refine le_antisymm (stp_le l) (not_lt.mp fun k => ?_)
      have := (reach_lt l (Subtype.coe_le_coe.mp le_self_add)).mp (H _ m (Subtype.coe_le_coe.mp le_self_add) k)
      exact lt_irrefl _ this
    exact (reach_lt l h1).mpr (by rw [e]; exact h2)
  · intro H
    refine cl_iff.mpr fun x hx y hy => ?_
    induction y using WellFoundedLT.induction with
    | ind y ih =>
      intro l
      by_cases t : stp x y = y
      · convert hy
      · have lt := lt_of_le_of_ne (stp_le l) t
        have : ¬ TightIn univ x y := fun h => by
          obtain ⟨ε, e⟩ := tight_iff.mp (tightIn_univ.mp h)
          exact t (by rw [e, stp_pw])
        have : ∃ z ∈ A, x ≤ z ∧ z < y ∧ ¬ Reach x y z := by
          by_contra q; push Not at q
          exact this ((H x hx y hy).mp ⟨l, fun z hz h1 h2 => by_contra fun k => absurd (q z hz h1 h2) (by simpa using k)⟩)
        obtain ⟨z, hz, h1, h2, h3⟩ := this
        have k : stp x y ≤ z := not_lt.mp fun k => h3 ((reach_lt l h1).mpr k)
        have xz : x < z := Subtype.coe_lt_coe.mp ((lt_add_pw _ _).trans_le k)
        have := ih z h2 hz xz
        convert this using 2
        have a : (y : Ordinal.{u}) - x ≠ 0 := sub_pos' l
        have b : (z : Ordinal.{u}) - x ≤ y - x := Ordinal.sub_le.mpr (by rw [Ordinal.add_sub_cancel_of_le l.le]; exact h2.le)
        have c : ω ^ log ω ((y : Ordinal.{u}) - x) ≤ z - x := by
          rw [← add_le_add_iff_left (x : Ordinal.{u}), Ordinal.add_sub_cancel_of_le xz.le]; exact k
        rw [stp, stp]
        congr 2
        refine le_antisymm ?_ (log_mono_right ω b)
        have := log_mono_right ω c
        rwa [log_opow one_lt_omega0] at this

/-- **Closed sets are the absolute sets.** -/
theorem abs_iff {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S) {A : Set (Iio α)} (ne : A.Nonempty) : ClS S A ↔ Absolute S A := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x hx => ⟨fun h => zeroIn_univ.mpr ?_, fun h z _ => h z (mem_univ z)⟩, fun y hy => ⟨fun ⟨z, _, e⟩ => ⟨z, mem_univ z, e⟩, fun ⟨z, _, e⟩ => ⟨z, h3 z y e hy, e⟩⟩, cl_abs.mp h1⟩
    by_contra q
    exact h ⟨0, Set.mem_Iio.mpr (zero_le.trans_lt (show (x : Ordinal.{u}) < α from x.2))⟩ (h2 _ rfl) (Subtype.coe_lt_coe.mp (pos_iff_ne_zero.mpr q))
  · intro H
    refine ⟨cl_abs.mpr H.tight, fun x hx => ?_, fun x y e hy => ?_⟩
    · obtain ⟨m, hm, l⟩ := WellFounded.has_min (wellFounded_lt (α := Iio α)) A ne
      have : (m : Ordinal.{u}) = 0 := zeroIn_univ.mp ((H.zero m hm).mp l)
      rwa [show x = m from Subtype.ext (hx.trans this.symm)]
    · obtain ⟨z, hz, k⟩ := (H.val y hy).mpr ⟨x, mem_univ x, e⟩
      rwa [show x = z from Subtype.ext (hS.injective (e.trans k.symm))]

/-- **Finite hulls.** -/
theorem abs_hull {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S) {F : Set (Iio α)} (hF : F.Finite) (ne : F.Nonempty) :
    ∃ A : Set (Iio α), A.Finite ∧ Absolute S A ∧ F ⊆ A ∧ ∀ B, Absolute S B → F ⊆ B → A ⊆ B := by
  obtain ⟨A, h1, h2, h3, h4, -⟩ := exists_hullE hS hF
  exact ⟨A, h1, (abs_iff hS (ne.mono h3)).mp h2, h3, fun B hB h => h4 B ((abs_iff hS (ne.mono h)).mpr hB) h⟩

/-- The closed sets of a map are the sets that contain a witness for each fact "is a value" and "is not tight", and 0. -/
theorem abs_witness {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S) {A : Set (Iio α)} (ne : A.Nonempty) : ClS S A ↔
    (∀ x ∈ A, (x : Ordinal.{u}) ≠ 0 → ∃ z ∈ A, z < x) ∧ (∀ y ∈ A, (∃ z, S z = y) → ∃ z ∈ A, S z = y) ∧
      ∀ x ∈ A, ∀ y ∈ A, x < y → ¬ Tight x y → ∃ z ∈ A, x ≤ z ∧ z < y ∧ ¬ Reach x y z := by
  have out {y : Iio α} {z : Ordinal.{u}} (e : S z = y) : z < α := (hS.le_apply.trans_eq e).trans_lt y.2
  rw [abs_iff hS ne]
  constructor
  · intro H
    refine ⟨fun x hx q => ?_, fun y hy ⟨z, e⟩ => (H.val y hy).mpr ⟨⟨z, out e⟩, mem_univ _, e⟩, fun x hx y hy l t => ?_⟩
    · by_contra k; push Not at k
      exact q (zeroIn_univ.mp ((H.zero x hx).mp fun z hz => not_lt.mpr (k z hz)))
    · by_contra k; push Not at k
      exact t (tightIn_univ.mp ((H.tight x hx y hy).mp ⟨l, k⟩))
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x hx => ⟨fun h => ?_, fun h z _ => h z (mem_univ z)⟩, fun y hy => ⟨fun ⟨z, _, e⟩ => ⟨z, mem_univ z, e⟩, fun ⟨z, _, e⟩ => h2 y hy ⟨z, e⟩⟩,
      fun x hx y hy => ⟨fun ⟨l, h⟩ => ?_, fun ⟨l, H⟩ => ⟨l, fun z _ => H z (mem_univ z)⟩⟩⟩
    · by_contra q
      obtain ⟨z, hz, l⟩ := h1 x hx fun e => q (zeroIn_univ.mpr e)
      exact h z hz l
    · by_contra q
      obtain ⟨z, hz, a, b, c⟩ := h3 x hx y hy l fun t => q (tightIn_univ.mpr t)
      exact c (h z hz a b)

/-- **Other facts with one quantifier do change in closed sets**: "there is a point between x and y" and "S x is a point". World: ω² + 1. -/
theorem other_facts : ∃ A : Set (Iio (ω ^ (2 : Ordinal.{u}) + 1)), ClS (fun x : Ordinal.{u} => ω * x) A ∧ A.Finite ∧
    (∃ x ∈ A, ∃ y ∈ A, (∃ z, x < z ∧ z < y) ∧ ¬ ∃ z ∈ A, x < z ∧ z < y) ∧ ∃ x ∈ A, (∃ y : Iio (ω ^ (2 : Ordinal.{u}) + 1), ω * (x : Ordinal.{u}) = y) ∧ ¬ ∃ y ∈ A, ω * (x : Ordinal.{u}) = y := by
  have w2 : ω * ω = ω ^ (2 : Ordinal.{u}) := by rw [← one_add_one_eq_two, opow_add, opow_one]
  have a1 : (1 : Ordinal.{u}) < ω := one_lt_omega0
  have a2 : ω < ω ^ (2 : Ordinal.{u}) := by
    conv_lhs => rw [← opow_one ω]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_two
  have a3 : ω ^ (2 : Ordinal.{u}) < ω ^ (2 : Ordinal.{u}) + 1 := lt_add_of_pos_right _ zero_lt_one
  have l2 : (2 : Ordinal.{u}) < ω := natCast_lt_omega0 2
  let c : Fin 3 → Iio (ω ^ (2 : Ordinal.{u}) + 1) := ![⟨0, Set.mem_Iio.mpr (zero_lt_one.trans (a1.trans (a2.trans a3)))⟩, ⟨1, Set.mem_Iio.mpr (a1.trans (a2.trans a3))⟩, ⟨ω, Set.mem_Iio.mpr (a2.trans a3)⟩]
  have hc : StrictMono c := Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i <;> [exact (zero_lt_one : (0 : Ordinal.{u}) < 1); exact a1]
  refine ⟨Set.range c, ⟨(cl_tuple hc).mpr fun i h => ?_, fun x hx => ⟨0, Subtype.ext hx.symm⟩, ?_⟩, Set.finite_range c, ⟨c 1, ⟨1, rfl⟩, c 2, ⟨2, rfl⟩, ⟨⟨2, Set.mem_Iio.mpr (l2.trans (a2.trans a3))⟩, one_lt_two (α := Ordinal.{u}), l2⟩, ?_⟩,
    c 2, ⟨2, rfl⟩, ⟨⟨ω ^ (2 : Ordinal.{u}), Set.mem_Iio.mpr a3⟩, w2⟩, ?_⟩
  · have hi : i < 2 := Nat.lt_of_succ_lt_succ h
    interval_cases i
    · exact tight_iff.mpr ⟨0, by change (1 : Ordinal.{u}) = 0 + ω ^ (0 : Ordinal.{u}); simp⟩
    · exact tight_iff.mpr ⟨1, by change ω = 1 + ω ^ (1 : Ordinal.{u}); rw [opow_one, one_add_omega0]⟩
  · rintro x _ e ⟨j, rfl⟩
    have ge {z : Ordinal.{u}} (h : z ≠ 0) : ω ≤ ω * z := by
      calc ω = ω * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_right (Order.one_le_iff_ne_zero.mpr h) _
    have x0 (h : ω * (x : Ordinal.{u}) < ω) : x ∈ Set.range c := by
      refine ⟨0, Subtype.ext ?_⟩
      by_contra q
      exact absurd h (not_lt.mpr (ge fun k => q k.symm))
    fin_cases j
    · exact x0 (by rw [show ω * (x : Ordinal.{u}) = 0 from e]; exact omega0_pos)
    · exact x0 (by rw [show ω * (x : Ordinal.{u}) = 1 from e]; exact a1)
    · have e : ω * (x : Ordinal.{u}) = ω * 1 := (show ω * (x : Ordinal.{u}) = ω from e).trans (mul_one _).symm
      exact ⟨1, Subtype.ext ((mul_right_inj' omega0_ne_zero).mp e).symm⟩
  · rintro ⟨_, ⟨j, rfl⟩, h1, h2⟩
    have h1 := hc.lt_iff_lt.mp h1
    have h2 := hc.lt_iff_lt.mp h2
    omega
  · rintro ⟨_, ⟨j, rfl⟩, e⟩
    have e : ω ^ (2 : Ordinal.{u}) = c j := w2.symm.trans e
    have : c j ≤ c 2 := hc.monotone (Fin.le_last j)
    have : (c j : Ordinal.{u}) ≤ ω := this
    rw [← e] at this; exact absurd a2 (not_lt.mpr this)

end LogicUnity.CrossRepo.MainBenchMrp
