import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevName
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevMeasure

/-!
# The hierarchy T and the constructible levels have the same sets of ordinals

`number`: for an ample E, a set of ordinals from a level below E of the constructible hierarchy over N is T b for some
b < E. `same_sets`: the sets T b with b < E are exactly the sets of ordinals, bounded in E, that are elements of level E. All
uncountable cardinals are ample, and there are ample ordinals between a cardinal and its successor.
`closed_level`: a set that is definable over the level of T at a closed δ is in level δ + 3.
`iterate_sets`: the same for the sets of an iterate along θ, with the club filter on θ as the predicate. `measure_sets`: the case
of a normal measure on all subsets of Ω, where every hypothesis on the structure is proved.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel (Lev Def cls os val)
open MainCoit (Stage clubs)
open SubtleOmega (NormalMeasure)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

variable {N : Set (Set Ordinal.{u})}

/-! ### Closed ordinals -/

theorem omega_mul_le_pr (a : Ordinal.{u}) : ω * a ≤ pr a 0 := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have dv : ω ∣ pr a 0 := ((lim_iff _).mp (lim_pr a 0)).2
    obtain ⟨q, hq⟩ := dv
    by_contra c
    rw [hq] at c
    have hqa : q < a := by
      by_contra k
      exact c (by gcongr; exact not_lt.mp k)
    have k1 := ih q hqa
    have ge (x : Ordinal.{u}) : g (pr x 0) = (x, 0) := by
      have l := lim_pr x 0
      have e1 := pi1_pr x 0
      have e2 := pi2_pr x 0
      rw [pi1, if_pos l] at e1
      rw [pi2, if_pos l] at e2
      exact Prod.ext e1 e2
    have k2 : pr q 0 < pr a 0 := by
      obtain ⟨m, hm, lm, e⟩ := g_min (l := pr a 0) (p := (q, 0)) (by
        rw [ge]
        exact (key_lt _ _).mpr (.inl ((ml_iff _ _ _ _).mpr (by simpa using hqa))))
      have : m = pr q 0 := g_inj lm (lim_pr q 0) (e.trans (ge q).symm)
      exact this ▸ hm
    rw [hq] at k2
    exact absurd k1 (not_le.mpr k2)

/-- A closed ordinal is a fixed point of a ↦ ω·a. -/
theorem Closed.omega_mul {d : Ordinal.{u}} (h : Closed d) : ω * d = d := by
  refine le_antisymm (not_lt.mp fun c => ?_) (Rel.le_omega_mul d)
  obtain ⟨q, hq⟩ := ((lim_iff d).mp h.1).2
  have hqd : q < d := by
    by_contra k
    have : ω * d ≤ ω * q := by gcongr; exact not_lt.mp k
    rw [← hq] at this
    exact absurd c (not_lt.mpr this)
  have := (omega_mul_le_pr q).trans_lt (h.pr hqd h.zero)
  rw [← hq] at this
  exact lt_irrefl _ this

/-- **First inclusion.** Sets of ordinals that are definable over the level of T at a closed δ are in level δ + 3. -/
theorem closed_level {d : Ordinal.{u}} (h : Closed d) {n : ℕ} (χ : Lset.BoundedFormula Empty (n+1)) (v : Fin n → Iio d) :
    os d {x | ∃ h : x < d, SatBelow (In N) (fun x => T N x ∈ N) d χ (Fin.snoc v ⟨x, h⟩)} ∈ Lev (cls N) (d + 3) := by
  have := Rel.definable_mem pairRule N d χ v
  rwa [h.omega_mul] at this

/-! ### Second inclusion -/

/-- **Second inclusion.** For an ample E, the set of ordinals of an element of a level below E is T b for some b < E. -/
theorem number {E : Ordinal.{u}} (hE : Ample E) {a : Ordinal.{u}} (ha : a < E)
    {y : ZFSet.{u}} (hy : y ∈ Lev (cls N) a) : ∃ b < E, T N b = {o | o.toZFSet ∈ y} := by
  obtain ⟨D, d1, d2, hc⟩ := hE.lt_closed ha
  obtain ⟨s, R⟩ := hE D d2
  obtain ⟨eo, he, hEo⟩ := exists_eo (N := N) hc
  have L := all_levels hc he hEo
  obtain ⟨⟨x, hx, hxa⟩, rfl⟩ := (L a d1).onto y hy
  have e : {o : Ordinal.{u} | o.toZFSet ∈ nam N D eo x} = OrdN D eo (Tru N D eo) x :=
    (ordN_eq hc he hEo ⟨x, hx, hxa⟩ fun m hm => L m (hm.trans d1)).symm
  rw [e]
  have p1 := pi1_bd hx
  have p2 := pi1_bd (pi2_bd hx)
  have p3 : pi1 (pi2 x) + 1 < D := by simpa using hc.nat p2 1
  have hx' := hc.pr p1 p3
  obtain ⟨b, hb, eb⟩ := truth_num (N := N) hc he R hx'
  have r1 := rk_bd hc hx' 1
  have r2 := rk_bd hc hx' 2
  rw [Nat.cast_one] at r1
  have hd := (R.lim _ r1).1
  have hd' := (R.lim _ r2).1
  have hDd := R.lo _ r1
  have hed := he.trans hDd
  have hxd := hx.trans hDd
  have h0 := hd.zero
  have Q : Dt N (s (rk D (pr (pi1 x) (pi1 (pi2 x) + 1)) + 1)) 1 fun v => (v 0).1 < D ∧ (v 0).1 < pi1 x ∧
      In1 (tri (T N b)) x (nm eo (v 0).1) := by
    unfold In1 tri nm
    dfn hd
  have l12 : rk D (pr (pi1 x) (pi1 (pi2 x) + 1)) + 1 < rk D (pr (pi1 x) (pi1 (pi2 x) + 1)) + (2 : ℕ) := by
    rw [add_lt_add_iff_left]; exact_mod_cast (one_lt_two : (1 : Ordinal.{u}) < 2)
  obtain ⟨c, hc1, hc2⟩ := Dt.num hd hd' (R.mono _ _ l12 r2)
    (Q := fun o => o < D ∧ o < pi1 x ∧ In1 (tri (T N b)) x (nm eo o)) Q
  refine ⟨c, hc1.trans (R.hi _ r2), hc2.trans ?_⟩
  ext o
  rw [eb]
  have key : In1 (tri (Upto D (step N D eo) (pr (pi1 x) (pi1 (pi2 x) + 1)))) x (nm eo o) ↔
      In1 (Tru N D eo) x (nm eo o) :=
    tri_upto hc p1 p2 (.inr ⟨rfl, lt_add_of_pos_right _ one_pos⟩)
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨h1, h2, key.mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1.trans hDd, h1, h2, key.mpr h3⟩

/-- For any level: the number is below the cardinal successor of max(|α|, ℵ₀). -/
theorem number_succ {a : Ordinal.{u}} {y : ZFSet.{u}} (hy : y ∈ Lev (cls N) a) :
    ∃ b < (Order.succ (max a.card ℵ₀)).ord, T N b = {o | o.toZFSet ∈ y} :=
  number (ample_card ((le_max_right _ _).trans_lt (Order.lt_succ _)))
    (lt_ord.mpr ((le_max_left _ _).trans_lt (Order.lt_succ _))) hy

/-- **The two hierarchies have the same bounded sets of ordinals below each ample ordinal**, in particular below each
uncountable cardinal (`ample_card`). -/
theorem same_sets {E : Ordinal.{u}} (hE : Ample E) (X : Set Ordinal.{u}) :
    (∃ b < E, T N b = X) ↔ ∃ b < E, X ⊆ Iio b ∧ os b X ∈ Lev (cls N) E := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨d, h1, h2, hd⟩ := hE.lt_closed hb
    refine ⟨b, hb, T_sub b, Rel.lev_mono ?_ (Rel.hier_mem pairRule N b)⟩
    have k : ω * b < d := by
      refine lt_of_lt_of_eq ?_ hd.omega_mul
      gcongr; exact omega0_pos
    exact ((by exact_mod_cast hd.nat k 3 : ω * b + 3 < d).trans h2).le
  · rintro ⟨b, hb, sub, hy⟩
    have hc := hE.closed (pos_of_gt hb)
    have lim : Order.IsSuccLimit E := by
      refine ⟨fun m => ?_, isSuccPrelimit_iff_omega0_dvd.mpr ((lim_iff E).mp hc.1).2⟩
      exact absurd (m zero_le) (not_le.mpr hc.zero)
    rw [Rel.lev_limit lim] at hy
    simp only [mem_iUnion, mem_Iio, exists_prop] at hy
    obtain ⟨a, ha, hy⟩ := hy
    obtain ⟨c, hc, e⟩ := number hE ha hy
    refine ⟨c, hc, e.trans ?_⟩
    ext o
    exact Rel.ord_os.trans ⟨fun k => k.2, fun k => ⟨sub k, k⟩⟩

/-! ### Iterates -/

section Iterates
variable {Ω : Type u} [LinearOrder Ω] {M : Measured Ω} {A : Type u} [LinearOrder A] (L : Short M A)
  {θ : Cardinal.{u}} [WellFoundedLT (L.Iter (Stage θ))]

/-- **The sets of an iterate are the sets of ordinals of a constructible level.** L obeys `pairRule`, θ is regular, uncountable
and larger than the number of functions of M. For each ample E up to the length of the iterate, the sets with places below E
are the sets of ordinals, bounded in E, in level E over the club filter on θ. -/
theorem Short.iterate_sets (r : θ.IsRegular) (h : ℵ₀ < θ) (f : M.size < θ) (o : Obeys L.C L.P pairRule)
    {E : Ordinal.{u}} (hE : Ample E) (len : E ≤ typeLT (L.Iter (Stage θ))) (X : Set Ordinal.{u}) :
    (∃ q : L.Iter (Stage θ), place q < E ∧ place '' {p | L.C' p q} = X) ↔
      ∃ b < E, X ⊆ Iio b ∧ os b X ∈ Lev (cls (clubs θ)) E := by
  rw [← same_sets hE]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, hq, (L.iter_level r h f o q).symm⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨q, rfl⟩ := place_onto (A := L.Iter (Stage θ)) (hb.trans_le len)
    exact ⟨q, hb, L.iter_level r h f o q⟩

end Iterates

section Measure
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (J : Type u) [LinearOrder J] [WellFoundedLT J]

/-- **The iterates of a normal measure**, for the structure of `pairRule` on Ω + J. The right side does not mention Ω, J
or the measure; the bound `f` on θ and the length of the iterate in `len` depend on them. -/
theorem measure_sets (U : NormalMeasure Ω) {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (f : (allSets U).size < θ)
    {E : Ordinal.{u}} (hE : Ample E) (len : E ≤ typeLT ((ofRule J U pairRule).Iter (Stage θ))) (X : Set Ordinal.{u}) :
    (∃ q : (ofRule J U pairRule).Iter (Stage θ), place q < E ∧ place '' {p | (ofRule J U pairRule).C' p q} = X) ↔
      ∃ b < E, X ⊆ Iio b ∧ os b X ∈ Lev (cls (clubs θ)) E :=
  (ofRule J U pairRule).iterate_sets r h f (ofRule_obeys J U pairRule) hE len X

end Measure
end LogicUnity.CrossRepo.MainCoitPart
