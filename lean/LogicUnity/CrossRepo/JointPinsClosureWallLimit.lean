import LogicUnity.CrossRepo.RoadClosureEWalls

/-!
# First Unreached Point and Exact First Guard at a Limit of Walls

For any linear well-order `Ω` and any limit of `Wall`s `l` (meaning `∀ e < l, ∃ w, e ≤ w ∧ w < l ∧
Wall w` with `¬ Wall l`), whenever some `z > l` is not reached by `l` (`¬ Reach l z`), the least
unreached point `z₀ > l` has an immediate predecessor `m₀ ⋖ z₀` with `l ≤ m₀` (`first_unreached_succ`).
Using wall-gluing (`RoadClosureEWalls.Parts.row`), we prove unconditionally:

1. **`guard_of_first_unreached`**: `Guard m₀ m₀` and `Guard m₀ l` hold, while `¬ Guard u u` for all
   `u ∈ [l, m₀)`. Thus `m₀` is the exact least guarded point `≥ l`, with no explicit ordinal arithmetic.
2. **`wall_or_unguarded_limit_moved`**: Either `Wall m₀` holds, or there is a least `y* ∈ (l, m₀)`
   with `¬ Guard m₀ y*` (necessarily a limit point, with every `u ∈ [l, y*)` guarded by `m₀`, and
   every row of roof `> m₀` fixing all entries `≤ y*`) together with a minimal roof `c₀ > m₀` of a
   row moving an entry `y* ≤ x i < y i < m₀` (so `m₀` behaves as a wall for all roofs `< c₀`).
3. **`stageOne_eq_coreLimit_of_limit_first_guard_wall`** and **`gap_exact_first_guard_obstruction`**:
   If `S_E < C_E` in any `OmegaRegular Ω`, the unique least limit of walls `l < S_E` with no wall
   in `[l, S_E)` has its first unreached predecessor `m₀ < S_E` satisfying `¬ Wall m₀`, collapsing
   a gap to this single minimal-roof obstruction. Conversely, if `Wall m₀` holds at every limit of
   walls `l < S_E`, then `S_E = C_E`.
-/

namespace LogicUnity.CrossRepo.JointPinsClosureWallLimit

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.RoadELeast
open LogicUnity.CrossRepo.RoadClosureETwoPins
open LogicUnity.CrossRepo.RoadClosureEWalls

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-! ### Basic properties of limits of walls and guards -/

/-- A non-wall point with walls cofinal below it has no immediate predecessor. -/
theorem no_covBy_of_cofinal_walls {l : Ω}
    (cof : ∀ e < l, ∃ w, e ≤ w ∧ w < l ∧ Wall w) (nW : ¬ Wall l) :
    ∀ p, ¬ (p ⋖ l) := by
  intro p cov
  obtain ⟨w, pw, wl, W⟩ := cof p cov.lt
  have hwp : w = p := le_antisymm (cov.le_of_lt wl) pw
  exact nW (wall_succ (hwp ▸ W) cov)

/-- A non-wall point is not the minimum element of `Ω`. -/
theorem exists_lt_of_not_wall {l : Ω} (nW : ¬ Wall l) : ∃ e, e < l := by
  by_contra h
  push Not at h
  have hW : Wall l := by
    refine ⟨⟨{l}, Finset.mem_singleton_self _, fun z hz => (Finset.mem_singleton.mp hz).le,
      fun g _ => h (g l)⟩, fun n x y r _ i hi yl => ?_⟩
    exact le_antisymm (r.shape.le i hi.le) ((le_antisymm yl (h (y i))).trans_le (h (x i)))
  exact nW hW

/-- Any element strictly below an upper bound in a well-order has an immediate successor. -/
theorem exists_covBy_of_lt {a b : Ω} (hab : a < b) : ∃ d, a ⋖ d ∧ d ≤ b := by
  obtain ⟨d, hd, hmin⟩ :=
    (wellFounded_lt : WellFounded ((· < ·) : Ω → Ω → Prop)).has_min {x : Ω | a < x} ⟨b, hab⟩
  refine ⟨d, ⟨hd, fun c hac hcd => hmin c hac hcd⟩, ?_⟩
  exact le_of_not_gt fun hbd => hmin b hab hbd

/-- At a non-wall limit of walls, any `w < l` has an immediate successor strictly below `l`. -/
theorem exists_covBy_lt_of_cofinal_walls {l w : Ω}
    (cof : ∀ e < l, ∃ w', e ≤ w' ∧ w' < l ∧ Wall w') (nW : ¬ Wall l) (hw : w < l) :
    ∃ d, w ⋖ d ∧ d < l := by
  obtain ⟨d, cov, hdl⟩ := exists_covBy_of_lt hw
  exact ⟨d, cov, hdl.lt_of_ne fun h => no_covBy_of_cofinal_walls cof nW w (h ▸ cov)⟩

/-- No point `u ∈ [l, m)` is self-guarded when `Reach l m` holds. -/
theorem not_guard_of_reach_lt {l m u : Ω} (hR : Reach l m) (hlu : l ≤ u) (hum : u < m) :
    ¬ Guard u u := by
  rintro ⟨V, uV, low, gd⟩
  obtain ⟨f, rf⟩ := hR.respond V fun z hz => (low z hz).trans_lt hum
  exact ((gd f (posMap_of_response rf)).trans_lt (rf.bound u uV)).not_ge hlu

/-- If `Guard t t` holds and `l ≤ t < q`, then `¬ Reach l q`. -/
theorem not_reach_of_guard_lt {l t q : Ω} (G : Guard t t) (hlt : l ≤ t) (htq : t < q) :
    ¬ Reach l q := by
  intro hR
  exact not_guard_of_reach_lt hR hlt htq G

/-- Every least top of a parameter-free positive demand is self-guarded. -/
theorem guard_of_leastTop {k : ℕ} {D : PosDemand (k + 1)} {t : Ω} (ht : LeastTop D t) :
    Guard t t := by
  classical
  obtain ⟨v, hv, rfl⟩ := ht.1
  refine ⟨Finset.univ.image v, Finset.mem_image_of_mem v (Finset.mem_univ (Fin.last k)),
    fun z hz => ?_, fun g hg => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    exact hv.1.monotone (Fin.le_last j)
  · have := ht.2 (g ∘ v)
      (hv.map (fun j => Finset.mem_image_of_mem v (Finset.mem_univ j)) hg.mono hg.keep)
    simpa [Function.comp] using this

/-- Self-guarded points are cofinal below the first stage `S_E`. -/
theorem cofinal_guards_below_stageOne (hreg : OmegaRegular Ω) :
    ∀ e < (iterCore hreg 1).1, ∃ t, e ≤ t ∧ t < (iterCore hreg 1).1 ∧ Guard t t := by
  intro e he
  have hmem : e ∈ Set.Iio (iterCore hreg 1).1 := he
  rw [Iio_iterCore_one_eq_leastTops hreg] at hmem
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Sigma.exists] at hmem
  obtain ⟨k, D, t, ht, het⟩ := hmem
  have htS : t < (iterCore hreg 1).1 := by
    have : t ∈ Set.Iio (iterCore hreg 1).1 := by
      rw [Iio_iterCore_one_eq_leastTops hreg]
      exact Set.mem_iUnion.mpr ⟨⟨k, D⟩, t, ht, le_rfl⟩
    exact this
  exact ⟨t, het, htS, guard_of_leastTop ht⟩

/-! ### Least unreached point and exact first guard at a limit of walls -/

/-- Whenever some `z_hi > l` is not reached by `l`, the least unreached point `z₀ > l` has an
immediate predecessor `m₀ ⋖ z₀` with `l ≤ m₀`, `Reach l m₀`, and `¬ Reach l z₀`. -/
theorem first_unreached_succ {l z_hi : Ω} (hlz : l < z_hi) (hnR : ¬ Reach l z_hi) :
    ∃ m₀ z₀, l ≤ m₀ ∧ m₀ ⋖ z₀ ∧ z₀ ≤ z_hi ∧ Reach l m₀ ∧ ¬ Reach l z₀ := by
  classical
  obtain ⟨z₀, ⟨hlz₀, hnRz₀⟩, hmin⟩ :=
    (wellFounded_lt : WellFounded ((· < ·) : Ω → Ω → Prop)).has_min
      {z : Ω | l < z ∧ ¬ Reach l z} ⟨z_hi, hlz, hnR⟩
  have hz₀_le : z₀ ≤ z_hi := le_of_not_gt fun hlt => hmin z_hi ⟨hlz, hnR⟩ hlt
  have hex_pred : ∃ m₀, m₀ ⋖ z₀ := by
    by_contra hno
    push Not at hno
    have hlim : ∀ y < z₀, ∃ y', y < y' ∧ y' < z₀ := by
      intro y hyz
      by_contra hnone
      push Not at hnone
      exact hno y ⟨hyz, fun c hyc => not_lt.mpr (hnone c hyc)⟩
    have hRz₀ : Reach l z₀ := by
      refine unfold_E.mpr ⟨⟨fun _ _ hij hj => by omega, fun _ _ hij hj => by omega,
        fun _ _ => hlz₀.le⟩, fun F hlow => ?_⟩
      rcases F.eq_empty_or_nonempty with rfl | hne
      · exact ⟨id, fun _ hx => by simp at hx, fun _ hx => by simp at hx,
          fun _ _ hx => by simp at hx, fun _ hx => by simp at hx,
          fun k a d t _ => t⟩
      · set M := F.max' hne
        have hMz : M < z₀ := hlow M (F.max'_mem hne)
        rcases lt_or_ge M l with hMl | hlM
        · refine ⟨id, fun _ _ _ _ h => h, fun _ _ _ => rfl, ?_, ?_, fun _ _ _ t _ => t⟩
          · intro i hi hy
            obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
            exact absurd (hlow _ hy) (lt_irrefl _)
          · intro x hx
            exact (F.le_max' x hx).trans_lt hMl
        · obtain ⟨y, hMy, hyz⟩ := hlim M hMz
          have hly : l < y := hlM.trans_lt hMy
          have hRy : Reach l y := by
            by_contra hnRy
            exact hmin y ⟨hly, hnRy⟩ hyz
          obtain ⟨f, rf⟩ := hRy.respond F fun x hx => (F.le_max' x hx).trans_lt hMy
          refine ⟨f, rf.mono, rf.fix, ?_, rf.bound, rf.keep⟩
          intro i hi hy
          obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
          exact absurd (hlow _ hy) (lt_irrefl _)
    exact hnRz₀ hRz₀
  obtain ⟨m₀, hcov⟩ := hex_pred
  have hlm₀ : l ≤ m₀ := hcov.le_of_lt hlz₀
  have hRm₀ : Reach l m₀ := by
    rcases hlm₀.eq_or_lt with rfl | hlt
    · exact refl_row ⟨fun _ _ hij hj => by omega, fun _ _ hij hj => by omega, fun _ _ => le_rfl⟩
    · by_contra hnRm₀
      exact hmin m₀ ⟨hlt, hnRm₀⟩ hcov.lt
  exact ⟨m₀, z₀, hlm₀, hcov, hz₀_le, hRm₀, hnRz₀⟩

/-- **Main Theorem 1 (Exact First Guard at Every Limit of Walls):**
At any non-wall limit of walls `l`, if `m₀ ⋖ z₀` with `l ≤ m₀`, `Reach l m₀`, and `¬ Reach l z₀`,
then `Guard m₀ m₀` and `Guard m₀ l` hold unconditionally (in any well-order `Ω`), and no point in
`[l, m₀)` is self-guarded. Hence `m₀` is the exact least guarded point `≥ l`. -/
theorem guard_of_first_unreached {l m₀ z₀ : Ω}
    (cof : ∀ e < l, ∃ w, e ≤ w ∧ w < l ∧ Wall w) (nW : ¬ Wall l)
    (hlm₀ : l ≤ m₀) (hcov : m₀ ⋖ z₀) (hR : Reach l m₀) (hnR : ¬ Reach l z₀) :
    Guard m₀ m₀ ∧ Guard m₀ l ∧ ∀ u, l ≤ u → u < m₀ → ¬ Guard u u := by
  classical
  have hsh : Shape 0 (fun _ => l) (fun _ => z₀) :=
    ⟨fun _ _ hij hj => by omega, fun _ _ hij hj => by omega, fun _ _ => hlm₀.trans hcov.le⟩
  have hnoresp : ∃ F : Finset Ω, (∀ z ∈ F, z < z₀) ∧
      ¬ ∃ f, Response 0 (fun _ => l) (fun _ => z₀) E E F f := by
    by_contra hall
    push Not at hall
    exact hnR (unfold_E.mpr ⟨hsh, hall⟩)
  obtain ⟨F, hlowF, hnoF⟩ := hnoresp
  -- Choose a wall `w₀ < l` above all elements of `F ∩ [0, l)`.
  have hex_w0 : ∃ w₀, w₀ < l ∧ Wall w₀ ∧ ∀ z ∈ F, z < l → z ≤ w₀ := by
    by_cases hne : (F.filter (· < l)).Nonempty
    · set M := (F.filter (· < l)).max' hne
      have hMl : M < l := (Finset.mem_filter.mp ((F.filter (· < l)).max'_mem hne)).2
      obtain ⟨w₀, hMw₀, hw₀l, W₀⟩ := cof M hMl
      exact ⟨w₀, hw₀l, W₀, fun z hz hzl =>
        ((F.filter (· < l)).le_max' z (Finset.mem_filter.mpr ⟨hz, hzl⟩)).trans hMw₀⟩
    · obtain ⟨e, hel⟩ := exists_lt_of_not_wall nW
      obtain ⟨w₀, _, hw₀l, W₀⟩ := cof e hel
      exact ⟨w₀, hw₀l, W₀, fun z hz hzl =>
        absurd ⟨z, Finset.mem_filter.mpr ⟨hz, hzl⟩⟩ hne⟩
  obtain ⟨w₀, hw₀l, W₀, hFw₀⟩ := hex_w0
  obtain ⟨D₀, hcov₀, hD₀l⟩ := exists_covBy_lt_of_cofinal_walls cof nW hw₀l
  obtain ⟨Vw, hwV, hlowVw, hgdVw⟩ := W₀.top
  let F' : Finset Ω := insert m₀ (insert D₀ (F ∪ Vw))
  have hm₀F' : m₀ ∈ F' := Finset.mem_insert_self _ _
  have hD₀F' : D₀ ∈ F' := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hFF' : F ⊆ F' := fun z hz =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))
  have hVF' : Vw ⊆ F' := fun z hz =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz))
  have hlowF' : ∀ z ∈ F', z ≤ m₀ := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact le_rfl
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hD₀l.le.trans hlm₀
      · rcases Finset.mem_union.mp hz with hz | hz
        · exact hcov.le_of_lt (hlowF z hz)
        · exact ((hlowVw z hz).trans hw₀l.le).trans hlm₀
  -- Step 1: No `PosMap F' g` can map `m₀` below `l` (by wall-gluing `Parts.row` at `w₀`).
  have hge_l : ∀ g, PosMap F' g → l ≤ g m₀ := by
    intro g hg
    by_contra hlt
    push Not at hlt
    have hw₀_le : w₀ ≤ g w₀ := hgdVw g (hg.sub hVF')
    have hbase : w₀ < g D₀ := hw₀_le.trans_lt (hg.mono w₀ (hVF' hwV) D₀ hD₀F' hcov₀.lt)
    have P : Parts w₀ D₀ w₀ F' id g :=
      ⟨hD₀F',
       fun k a d t inF => hg.keep k a d t fun i hi => (inF i hi).1,
       fun z hz w hw _ zw => hg.mono z hz w hw zw,
       hbase,
       fun _ _ _ _ zw _ => zw,
       fun _ _ zp => zp⟩
    refine hnoF ⟨glue w₀ id g, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun z hz w hw => P.mono hcov₀ z (hFF' hz) w (hFF' hw)
    · intro z hz hzl
      exact glue_low (hFw₀ z hz hzl)
    · intro i hi hy
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      exact absurd (hlowF _ hy) (lt_irrefl _)
    · intro z hz
      rcases le_or_gt z w₀ with hzw | hzw
      · rw [glue_low hzw]; exact hzw.trans_lt hw₀l
      · rw [glue_high hzw]
        have hzm₀ : z ≤ m₀ := hcov.le_of_lt (hlowF z hz)
        rcases hzm₀.eq_or_lt with rfl | hzm
        · exact hlt
        · exact (hg.mono z (hFF' hz) m₀ hm₀F' hzm).trans hlt
    · intro k a d t inF
      rcases le_or_gt (d k) w₀ with hdw | hdw
      · have hdl (i) (hk : i ≤ k) : d i ≤ w₀ := by
          rcases hk.eq_or_lt with rfl | h
          exacts [hdw, (t.shape.right i k h le_rfl).le.trans hdw]
        exact t.congr
          (fun i hk => (glue_low (g := id) ((t.shape.le i hk).trans (hdl i hk))).symm)
          (fun i hk => (glue_low (g := id) (hdl i hk)).symm)
      · exact P.row hcov₀ W₀ W₀ t (fun i hk => ⟨hFF' (inF i hk).1, hFF' (inF i hk).2⟩) hdw
  -- Step 2: Promote `l ≤ g m₀` to `m₀ ≤ g m₀` by composing with a response to `Reach l m₀`.
  have hguard_m₀ : Guard m₀ m₀ := by
    refine ⟨F', hm₀F', hlowF', fun g hg => ?_⟩
    by_contra hlt
    push Not at hlt
    have hlow_img : ∀ u ∈ F'.image g, u < m₀ := by
      intro u hu
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
      rcases (hlowF' z hz).eq_or_lt with rfl | hzm
      · exact hlt
      · exact (hg.mono z hz m₀ hm₀F' hzm).trans hlt
    obtain ⟨h, rh⟩ := hR.respond (F'.image g) hlow_img
    have hcomp : PosMap F' (h ∘ g) :=
      ⟨fun z hz w hw zw =>
        rh.mono _ (Finset.mem_image_of_mem g hz) _ (Finset.mem_image_of_mem g hw)
          (hg.mono z hz w hw zw),
       fun k a d t inF =>
        rh.keep k _ _ (hg.keep k a d t inF) fun i hk =>
          ⟨Finset.mem_image_of_mem g (inF i hk).1, Finset.mem_image_of_mem g (inF i hk).2⟩⟩
    exact (rh.bound (g m₀) (Finset.mem_image_of_mem g hm₀F')).not_ge (hge_l (h ∘ g) hcomp)
  -- Step 3: Deduce `Guard m₀ l` from `Guard m₀ m₀` and `Reach l m₀`.
  have hguard_l : Guard m₀ l := by
    refine ⟨insert l F', Finset.mem_insert_self _ _, fun z hz => ?_, fun g hg => ?_⟩
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hlm₀
      · exact hlowF' z hz
    · by_contra hgl
      push Not at hgl
      obtain ⟨w, hgw, hwl, W⟩ := cof (g l) hgl
      have hRg : Reach (g l) (g m₀) :=
        hg.keep 0 (fun _ => l) (fun _ => m₀) hR fun _ _ =>
          ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hm₀F'⟩
      have hgm₀' : m₀ ≤ g m₀ := by
        by_contra hlt'
        push Not at hlt'
        have hlow_img : ∀ u ∈ F'.image g, u < m₀ := by
          intro u hu
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
          rcases (hlowF' z hz).eq_or_lt with rfl | hzm
          · exact hlt'
          · exact (hg.mono z (Finset.mem_insert_of_mem hz) m₀
              (Finset.mem_insert_of_mem hm₀F') hzm).trans hlt'
        obtain ⟨h, rh⟩ := hR.respond (F'.image g) hlow_img
        have hgF' : PosMap F' g := hg.sub (Finset.subset_insert _ _)
        have hcomp : PosMap F' (h ∘ g) :=
          ⟨fun z hz w hw zw =>
            rh.mono _ (Finset.mem_image_of_mem g hz) _ (Finset.mem_image_of_mem g hw)
              (hgF'.mono z hz w hw zw),
           fun k a d t inF =>
            rh.keep k _ _ (hgF'.keep k a d t inF) fun i hk =>
              ⟨Finset.mem_image_of_mem g (inF i hk).1, Finset.mem_image_of_mem g (inF i hk).2⟩⟩
        exact (rh.bound (g m₀) (Finset.mem_image_of_mem g hm₀F')).not_ge (hge_l (h ∘ g) hcomp)
      exact (W.split hRg ((hwl.trans_le hlm₀).trans_le hgm₀')).1.not_ge hgw
  exact ⟨hguard_m₀, hguard_l, fun u hlu hum => not_guard_of_reach_lt hR hlu hum⟩

/-! ### Sharp structural dichotomy at the first guarded point `m₀` -/

/-- If `Guard m₀ (x i)` holds, no row with roof `> m₀` can move `x i < y i`. -/
theorem row_fixed_of_guard_source {m₀ : Ω} {n i : ℕ} {x y : ℕ → Ω}
    (r : E n x y) (htop : m₀ < y n) (hi : i < n) (G : Guard m₀ (x i)) :
    x i = y i := by
  classical
  refine (r.shape.le i hi.le).eq_or_lt.resolve_right fun hlt => ?_
  obtain ⟨V, hxV, hlowV, hgd⟩ := G
  obtain ⟨f, rf⟩ := r.respond (insert (y i) V) fun z hz => by
    rcases Finset.mem_insert.mp hz with rfl | hz
    exacts [r.shape.right i n hi le_rfl, (hlowV z hz).trans_lt htop]
  have hup := hgd f ((posMap_of_response rf).sub (Finset.subset_insert _ _))
  have hdn := rf.mono _ (Finset.mem_insert_of_mem hxV) _ (Finset.mem_insert_self _ _) hlt
  rw [rf.pin i hi.le (Finset.mem_insert_self _ _)] at hdn
  exact hdn.not_ge hup

/-- **Main Theorem 2 (Wall or Minimal Unguarded-Limit Obstruction at `m₀`):**
At a non-wall limit of walls `l` with first unreached predecessor `m₀ ⋖ z₀`, either `Wall m₀` holds,
or there exist:
- a least `y* ∈ (l, m₀)` with `¬ Guard m₀ y*`, which is a limit point (`∀ u < y*, ∃ v, u < v ∧ v < y*`),
  with `Guard m₀ u` for every `u ∈ [l, y*)`, and every row of roof `> m₀` fixing all entries `≤ y*`;
- a minimal roof `c₀ > m₀` of a row moving an entry `≤ m₀`, realized by some `E n x y` with
  `y n = c₀`, `i < n`, and `y* ≤ x i < y i < m₀`, such that every row with roof in `(m₀, c₀)`
  fixes all entries `≤ m₀`. -/
theorem wall_or_unguarded_limit_moved {l m₀ z₀ : Ω}
    (cof : ∀ e < l, ∃ w, e ≤ w ∧ w < l ∧ Wall w) (nW : ¬ Wall l)
    (hlm₀ : l ≤ m₀) (hcov : m₀ ⋖ z₀) (hR : Reach l m₀) (hnR : ¬ Reach l z₀) :
    Wall m₀ ∨
      ∃ y_star c₀ : Ω,
        l < y_star ∧ y_star < m₀ ∧ m₀ < c₀ ∧
        (∀ u < y_star, ∃ v, u < v ∧ v < y_star) ∧
        (∀ u, l ≤ u → u < y_star → Guard m₀ u) ∧
        ¬ Guard m₀ y_star ∧
        (∀ n x y, E n x y → m₀ < y n → ∀ i < n, y i ≤ y_star → x i = y i) ∧
        (∀ n x y, E n x y → m₀ < y n → y n < c₀ → ∀ i < n, y i ≤ m₀ → x i = y i) ∧
        ∃ n x y i, E n x y ∧ y n = c₀ ∧ i < n ∧ y_star ≤ x i ∧ x i < y i ∧ y i < m₀ := by
  classical
  obtain ⟨hGm₀, hGl, -⟩ := guard_of_first_unreached cof nW hlm₀ hcov hR hnR
  by_cases hWm₀ : Wall m₀
  · exact .inl hWm₀
  · right
    -- Every `x < l` is fixed by any row with roof `> m₀`.
    have hfix_lt_l : ∀ (n : ℕ) (x y : ℕ → Ω), E n x y → m₀ < y n → ∀ i < n, x i < l → x i = y i := by
      intro n x y r htop i hi hxil
      obtain ⟨w, hxw, hwl, W⟩ := cof (x i) hxil
      exact (W.split r ((hwl.trans_le hlm₀).trans htop)).2 i hi.le hxw
    -- Since `¬ Wall m₀`, some `y ∈ [l, m₀]` is not guarded by `m₀`.
    have hex_un : ∃ y, l ≤ y ∧ y ≤ m₀ ∧ ¬ Guard m₀ y := by
      by_contra hall
      push Not at hall
      refine hWm₀ ⟨hGm₀, fun n x y r htop i hi hyi => ?_⟩
      rcases lt_or_ge (x i) l with hxil | hlxi
      · exact hfix_lt_l n x y r htop i hi hxil
      · exact row_fixed_of_guard_source r htop hi
          (hall (x i) hlxi ((r.shape.le i hi.le).trans hyi))
    obtain ⟨y_star, ⟨hly_le, hym_le, hnGy⟩, hymin⟩ :=
      (wellFounded_lt : WellFounded ((· < ·) : Ω → Ω → Prop)).has_min
        {y : Ω | l ≤ y ∧ y ≤ m₀ ∧ ¬ Guard m₀ y} hex_un
    have hly : l < y_star := hly_le.lt_of_ne fun h => hnGy (h ▸ hGl)
    have hym : y_star < m₀ := hym_le.lt_of_ne fun h => hnGy (h ▸ hGm₀)
    have hG_below : ∀ u, l ≤ u → u < y_star → Guard m₀ u := by
      intro u hlu huy
      by_contra hnGu
      exact hymin u ⟨hlu, huy.le.trans hym_le, hnGu⟩ huy
    have hy_lim : ∀ u < y_star, ∃ v, u < v ∧ v < y_star := by
      intro u huy
      by_contra hnone
      push Not at hnone
      have hcov_u : u ⋖ y_star := ⟨huy, fun c huc => not_lt.mpr (hnone c huc)⟩
      have hlu : l ≤ u := hcov_u.le_of_lt hly
      obtain ⟨Vu, huV, hlowVu, hgdVu⟩ := hG_below u hlu huy
      refine hnGy ⟨insert y_star Vu, Finset.mem_insert_self _ _, fun z hz => ?_, fun g hg => ?_⟩
      · rcases Finset.mem_insert.mp hz with rfl | hz
        exacts [hym_le, hlowVu z hz]
      · have hup := hgdVu g (hg.sub (Finset.subset_insert _ _))
        have hlt := hg.mono u (Finset.mem_insert_of_mem huV) y_star (Finset.mem_insert_self _ _) huy
        exact hcov_u.ge_of_gt (hup.trans_lt hlt)
    have hfix_le_ystar : ∀ n x y, E n x y → m₀ < y n → ∀ i < n, y i ≤ y_star → x i = y i := by
      intro n x y r htop i hi hyi
      refine (r.shape.le i hi.le).eq_or_lt.resolve_right fun hlt => ?_
      have hx_lt : x i < y_star := hlt.trans_le hyi
      rcases lt_or_ge (x i) l with hxil | hlxi
      · exact hlt.ne (hfix_lt_l n x y r htop i hi hxil)
      · exact hlt.ne (row_fixed_of_guard_source r htop hi (hG_below (x i) hlxi hx_lt))
    -- Take the least roof `c₀ > m₀` of a row moving an entry `≤ m₀`.
    have hex_row : ∃ c, m₀ < c ∧ ∃ n x y i, E n x y ∧ y n = c ∧ i < n ∧ y i ≤ m₀ ∧ x i < y i := by
      by_contra hno
      push Not at hno
      refine hWm₀ ⟨hGm₀, fun n x y r htop i hi hyi => ?_⟩
      exact (r.shape.le i hi.le).eq_or_lt.resolve_right fun hlt =>
        (hno (y n) htop n x y i r rfl hi hyi).not_gt hlt
    obtain ⟨c₀, ⟨hmc₀, n, x, y, i, r, hyn, hi, hyi_le, hxy⟩, hcmin⟩ :=
      (wellFounded_lt : WellFounded ((· < ·) : Ω → Ω → Prop)).has_min
        {c : Ω | m₀ < c ∧ ∃ n x y i, E n x y ∧ y n = c ∧ i < n ∧ y i ≤ m₀ ∧ x i < y i} hex_row
    have hbelow_c₀ : ∀ n' x' y', E n' x' y' → m₀ < y' n' → y' n' < c₀ →
        ∀ j < n', y' j ≤ m₀ → x' j = y' j := by
      intro n' x' y' r' htop' hlt' j hj hyj
      refine (r'.shape.le j hj.le).eq_or_lt.resolve_right fun hxy' => ?_
      exact hcmin (y' n') ⟨htop', n', x', y', j, r', rfl, hj, hyj, hxy'⟩ hlt'
    have hy_star_le_xi : y_star ≤ x i := by
      by_contra hlt
      push Not at hlt
      rcases lt_or_ge (x i) l with hxil | hlxi
      · exact hxy.ne (hfix_lt_l n x y r (hyn ▸ hmc₀) i hi hxil)
      · exact hxy.ne (row_fixed_of_guard_source r (hyn ▸ hmc₀) hi (hG_below (x i) hlxi hlt))
    have hyi_lt_m₀ : y i < m₀ := by
      refine hyi_le.lt_of_ne fun heq => ?_
      obtain ⟨V, hmV, hlowV, hgd⟩ := hGm₀
      obtain ⟨f, rf⟩ := r.respond V fun z hz => (hlowV z hz).trans_lt (hyn ▸ hmc₀)
      have hup := hgd f (posMap_of_response rf)
      rw [← heq] at hup hmV
      rw [rf.pin i hi.le hmV] at hup
      exact hxy.not_ge hup
    exact ⟨y_star, c₀, hly, hym, hmc₀, hy_lim, hG_below, hnGy, hfix_le_ystar, hbelow_c₀,
      n, x, y, i, r, hyn, hi, hy_star_le_xi, hxy, hyi_lt_m₀⟩

/-! ### Consequence for CLOSURE on E (`S_E = C_E`) -/

/-- **Main Theorem 3 (Exact Single-Case Gap Obstruction):**
If `S_E < C_E` in any `OmegaRegular Ω`, then there exist `l < y* < m₀ < c₀` with `m₀ < S_E` where:
- `l` is a non-wall limit of walls with no wall in `[l, S_E)`;
- `m₀ ⋖ z₀` is the predecessor of the least point `z₀ > l` not reached by `l`, and is the exact
  least guarded point `≥ l` (`Guard m₀ m₀`, `Guard m₀ l`, `¬ Guard u u` on `[l, m₀)`);
- `y* ∈ (l, m₀)` is the least point in `[l, m₀]` not guarded by `m₀` (a limit point);
- `c₀ > m₀` is the minimal roof of a row moving an entry `≤ m₀`, realized by a row `E n x y`
  with `y n = c₀` and `y* ≤ x i < y i < m₀`. -/
theorem gap_exact_first_guard_obstruction (hreg : OmegaRegular Ω)
    (gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ l y_star m₀ z₀ c₀ : Ω,
      l < y_star ∧ y_star < m₀ ∧ m₀ < (iterCore hreg 1).1 ∧ m₀ ⋖ z₀ ∧ m₀ < c₀ ∧
      (∀ e < l, ∃ w, e ≤ w ∧ w < l ∧ Wall w) ∧
      (∀ t < (iterCore hreg 1).1, l ≤ t → ¬ Wall t) ∧
      Reach l m₀ ∧ ¬ Reach l z₀ ∧
      Guard m₀ m₀ ∧ Guard m₀ l ∧
      (∀ u, l ≤ u → u < m₀ → ¬ Guard u u) ∧
      (∀ u < y_star, ∃ v, u < v ∧ v < y_star) ∧
      (∀ u, l ≤ u → u < y_star → Guard m₀ u) ∧
      ¬ Guard m₀ y_star ∧
      (∀ n x y, E n x y → m₀ < y n → ∀ i < n, y i ≤ y_star → x i = y i) ∧
      (∀ n x y, E n x y → m₀ < y n → y n < c₀ → ∀ i < n, y i ≤ m₀ → x i = y i) ∧
      ∃ n x y i, E n x y ∧ y n = c₀ ∧ i < n ∧ y_star ≤ x i ∧ x i < y i ∧ y i < m₀ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨l, hlS, cof, hnone⟩ := gap_stuck hreg gap
  have hnWl : ¬ Wall l := (hnone l hlS le_rfl).1
  obtain ⟨t, hlt, htS, hGt⟩ := cofinal_guards_below_stageOne hreg l hlS
  obtain ⟨b, htb⟩ := exists_gt t
  obtain ⟨q, hcov_q, -⟩ := exists_covBy_of_lt htb
  have hnRq : ¬ Reach l q := not_reach_of_guard_lt hGt hlt hcov_q.lt
  obtain ⟨m₀, z₀, hlm₀, hcov, hz₀q, hRm₀, hnRz₀⟩ :=
    first_unreached_succ (hlt.trans_lt hcov_q.lt) hnRq
  have hm₀_le_t : m₀ ≤ t := hcov_q.le_of_lt (hcov.lt.trans_le hz₀q)
  have hm₀S : m₀ < (iterCore hreg 1).1 := hm₀_le_t.trans_lt htS
  have hnWm₀ : ¬ Wall m₀ := (hnone m₀ hm₀S hlm₀).1
  obtain ⟨hGm₀, hGl, hnoG⟩ := guard_of_first_unreached cof hnWl hlm₀ hcov hRm₀ hnRz₀
  have hobs := (wall_or_unguarded_limit_moved cof hnWl hlm₀ hcov hRm₀ hnRz₀).resolve_left hnWm₀
  obtain ⟨y_star, c₀, hly, hym, hmc₀, hy_lim, hG_below, hnGy, hfix_le, hbelow_c₀,
    n, x, y, i, r, hyn, hi, hy_le_xi, hxy, hyi_lt⟩ := hobs
  exact ⟨l, y_star, m₀, z₀, c₀, hly, hym, hm₀S, hcov, hmc₀, cof,
    fun s hs hls => (hnone s hs hls).1, hRm₀, hnRz₀, hGm₀, hGl, hnoG,
    hy_lim, hG_below, hnGy, hfix_le, hbelow_c₀, n, x, y, i, r, hyn, hi, hy_le_xi, hxy, hyi_lt⟩

/-- **Sufficient Condition for `S_E = C_E`:**
If at every non-wall limit of walls `l < S_E`, the predecessor `m₀` of the least point `z₀ > l`
not reached by `l` is a `Wall`, then `S_E = C_E`. -/
theorem stageOne_eq_coreLimit_of_limit_first_guard_wall (hreg : OmegaRegular Ω)
    (H : ∀ l < (iterCore hreg 1).1,
      (∀ e < l, ∃ w, e ≤ w ∧ w < l ∧ Wall w) → ¬ Wall l →
      ∀ m₀ z₀, l ≤ m₀ → m₀ < (iterCore hreg 1).1 → m₀ ⋖ z₀ →
        Reach l m₀ → ¬ Reach l z₀ → Wall m₀) :
    (iterCore hreg 1).1 = coreLimit hreg := by
  have hle := iterCore_le_core hreg (coreLimit_isCore hreg) 1
  refine hle.eq_or_lt.resolve_right fun gap => ?_
  obtain ⟨l, y_star, m₀, z₀, _, hly, hym, hm₀S, hcov, _, cof, hnone, hRm₀, hnRz₀, -⟩ :=
    gap_exact_first_guard_obstruction hreg gap
  have hlm₀ : l ≤ m₀ := (hly.trans hym).le
  have hlS : l < (iterCore hreg 1).1 := hlm₀.trans_lt hm₀S
  exact hnone m₀ hm₀S hlm₀ (H l hlS cof (hnone l hlS le_rfl) m₀ z₀ hlm₀ hm₀S hcov hRm₀ hnRz₀)

#print axioms first_unreached_succ
#print axioms guard_of_first_unreached
#print axioms wall_or_unguarded_limit_moved
#print axioms gap_exact_first_guard_obstruction
#print axioms stageOne_eq_coreLimit_of_limit_first_guard_wall

end LogicUnity.CrossRepo.JointPinsClosureWallLimit
