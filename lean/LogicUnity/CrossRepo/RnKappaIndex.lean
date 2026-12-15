import LogicUnity.CrossRepo.RnHardWall

/-!
# The κ-index law for pure order two: hard walls are the `lh` of `≤₁`-minimal ordinals

Lane: claudep F1 (`lanes/claudep/F1-kappa-index`).  Paper argument: steering consult
`lanes/claudep/S1-steering/REPORT.md` §0.

Write `≤₁` for row one.  `κ` is *`≤₁`-minimal* (`Min1`) if no `u < κ` has `u ≤₁ κ`;
`IsLh R κ H` says `H` is the greatest `y` with `κ ≤₁ y` (Wilken's `lh(κ)`).

The abstract part uses exactly four laws of row one (`Laws`): reflexivity, `a ≤₁ b → a ≤ b`,
transitivity and the interval property.  Existence of `lh` for a point of bounded reach
needs one more property, closure of the reach under limits (`Closed`); it is proved from
`presents` here (`rows1_closed`), as is transitivity (`rows1_trans`).

* (a) `hardWall_iff_lh`: `HardWall rows H ↔ ∃ κ, Min1 κ ∧ IsLh κ H`; the witness is
  `root H`, the least `κ` with `κ ≤₁ H`, and it is unique (`root_eq_of_isLh`).
  `exists_lh_iff_boundedReach`: `lh(κ)` exists iff `κ` has bounded reach.
* (b) `lh_lt_iff`: `κ ↦ lh(κ)` is strictly increasing on `≤₁`-minimal `κ`, both ways.
  `hardWallsBelowIso`: the hard walls below a hard wall `H` are order isomorphic to the
  `≤₁`-minimal ordinals below `root H` ("value index = κ-index").
* (c) `limit_min1`: a strict limit of hard walls is `≤₁`-minimal.
  `limit_lh_isLeast_ge`: its `lh` is the least hard wall at or above it.
  `limit_lh_isLeast_gt`: if the limit is not itself a hard wall, its `lh` is the least hard
  wall strictly above it.  (The four laws alone do not exclude a limit of walls being a
  wall: equality on ordinals satisfies them.  The exclusion below `coreBound` is in
  `RnKappaIndexValue`.)
-/

namespace LogicUnity.CrossRepo.RnKappaIndex

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows_refl)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)

/-! ### 1. The abstract law -/

/-- The four row-one laws the argument uses. -/
structure Laws (R : Ord → Ord → Prop) : Prop where
  refl : ∀ a, R a a
  le : ∀ {a b}, R a b → a ≤ b
  trans : ∀ {a b c}, R a b → R b c → R a c
  between : ∀ {a b c}, R a c → a ≤ b → b ≤ c → R a b

/-- The reach of every point is closed under limits. -/
def Closed (R : Ord → Ord → Prop) : Prop :=
  ∀ κ L, κ ≤ L → (∀ α < L, ∃ y, α < y ∧ y < L ∧ R κ y) → R κ L

/-- Abstract hard wall: no point at or below `H` reaches beyond `H`. -/
def Wall (R : Ord → Ord → Prop) (H : Ord) : Prop := ∀ u ≤ H, ∀ y, H < y → ¬ R u y

/-- `κ` is `≤₁`-minimal: nothing strictly below reaches it. -/
def Min1 (R : Ord → Ord → Prop) (κ : Ord) : Prop := ∀ u < κ, ¬ R u κ

/-- `H = lh(κ)`: the greatest point reached from `κ`. -/
def IsLh (R : Ord → Ord → Prop) (κ H : Ord) : Prop := IsGreatest {y | R κ y} H

/-- `κ` has bounded reach. -/
def BoundedReach (R : Ord → Ord → Prop) (κ : Ord) : Prop := ∃ c, κ < c ∧ ¬ R κ c

/-- The root of the `≤₁`-component of `H`: the least `κ` reaching `H`. -/
noncomputable def root (R : Ord → Ord → Prop) (H : Ord) : Ord := sInf {κ | R κ H}

/-- Strict limit of walls. -/
def LimitOfWalls (R : Ord → Ord → Prop) (σ : Ord) : Prop :=
  0 < σ ∧ ∀ α < σ, ∃ H, α < H ∧ H < σ ∧ Wall R H

/-- `ρ` is the `ξ`-th `≤₁`-minimal ordinal: it is `≤₁`-minimal and the `≤₁`-minimal ordinals
below it have order type `ξ`. -/
def IsKappaIndex (R : Ord → Ord → Prop) (ρ ξ : Ord) : Prop :=
  Min1 R ρ ∧ Nonempty ({κ : Ord // Min1 R κ ∧ κ < ρ} ≃o Set.Iio ξ)

variable {R : Ord → Ord → Prop}

theorem IsLh.unique {κ H H' : Ord} (h : IsLh R κ H) (h' : IsLh R κ H') : H = H' :=
  IsGreatest.unique h h'

theorem IsLh.boundedReach (L : Laws R) {κ H : Ord} (h : IsLh R κ H) : BoundedReach R κ :=
  ⟨Order.succ H, (L.le h.1).trans_lt (Order.lt_succ H),
    fun hr => (Order.lt_succ H).not_ge (h.2 hr)⟩

theorem boundedReach_of_wall_ge {κ H : Ord} (hW : Wall R H) (h : κ ≤ H) : BoundedReach R κ :=
  ⟨Order.succ H, h.trans_lt (Order.lt_succ H), hW κ h _ (Order.lt_succ H)⟩

theorem root_mem (L : Laws R) (H : Ord) : R (root R H) H :=
  csInf_mem (s := {κ | R κ H}) ⟨H, L.refl H⟩

theorem root_le_of {H κ : Ord} (h : R κ H) : root R H ≤ κ :=
  csInf_le' (s := {κ | R κ H}) h

theorem root_le (L : Laws R) (H : Ord) : root R H ≤ H := root_le_of (L.refl H)

/-- The root is `≤₁`-minimal (transitivity). -/
theorem root_min (L : Laws R) (H : Ord) : Min1 R (root R H) := fun _ hu h =>
  (root_le_of (L.trans h (root_mem L H))).not_gt hu

/-- (a, ⇒) A wall is the `lh` of its root. -/
theorem Wall.isLh_root (L : Laws R) {H : Ord} (hW : Wall R H) : IsLh R (root R H) H :=
  ⟨root_mem L H, fun y hy => not_lt.1 fun hlt => hW _ (root_le L H) y hlt hy⟩

/-- (a, ⇐) The `lh` of a `≤₁`-minimal point is a wall. -/
theorem wall_of_isLh (L : Laws R) {κ H : Ord} (hκ : Min1 R κ) (h : IsLh R κ H) : Wall R H := by
  intro u hu y hy huy
  rcases lt_or_ge u κ with hlt | hge
  · exact hκ u hlt (L.between huy hlt.le ((L.le h.1).trans hy.le))
  · exact (h.2 (L.trans (L.between h.1 hge hu) huy)).not_gt hy

/-- **(a), abstract.** -/
theorem wall_iff (L : Laws R) {H : Ord} : Wall R H ↔ ∃ κ, Min1 R κ ∧ IsLh R κ H :=
  ⟨fun hW => ⟨root R H, root_min L H, hW.isLh_root L⟩, fun ⟨_, hκ, h⟩ => wall_of_isLh L hκ h⟩

/-- **(b), abstract.** `lh` is strictly increasing into `≤₁`-minimal points. -/
theorem lh_lt_of_lt (L : Laws R) {κ κ' H H' : Ord} (hκ' : Min1 R κ') (h : IsLh R κ H)
    (h' : IsLh R κ' H') (hlt : κ < κ') : H < H' := by
  by_contra hle
  exact hκ' κ hlt (L.between h.1 hlt.le ((L.le h'.1).trans (not_lt.1 hle)))

theorem lh_lt_iff (L : Laws R) {κ κ' H H' : Ord} (hκ : Min1 R κ) (hκ' : Min1 R κ')
    (h : IsLh R κ H) (h' : IsLh R κ' H') : H < H' ↔ κ < κ' := by
  constructor
  · intro hlt
    rcases lt_trichotomy κ κ' with h1 | h1 | h1
    · exact h1
    · subst h1; exact absurd (h.unique h') hlt.ne
    · exact absurd (lh_lt_of_lt L hκ h' h h1) hlt.not_gt
  · exact lh_lt_of_lt L hκ' h h'

theorem lh_injective (L : Laws R) {κ κ' H : Ord} (hκ : Min1 R κ) (hκ' : Min1 R κ')
    (h : IsLh R κ H) (h' : IsLh R κ' H) : κ = κ' := by
  rcases lt_trichotomy κ κ' with h1 | h1 | h1
  · exact absurd (lh_lt_of_lt L hκ' h h' h1) (lt_irrefl _)
  · exact h1
  · exact absurd (lh_lt_of_lt L hκ h' h h1) (lt_irrefl _)

/-- The `≤₁`-minimal point whose `lh` is `H` is the root of `H`. -/
theorem root_eq_of_isLh (L : Laws R) {κ H : Ord} (hκ : Min1 R κ) (h : IsLh R κ H) :
    root R H = κ :=
  lh_injective L (root_min L H) hκ ((wall_of_isLh L hκ h).isLh_root L) h

/-- Walls are ordered as their roots. -/
theorem root_lt_root_iff (L : Laws R) {H H' : Ord} (hW : Wall R H) (hW' : Wall R H') :
    root R H < root R H' ↔ H < H' :=
  (lh_lt_iff L (root_min L H) (root_min L H') (hW.isLh_root L) (hW'.isLh_root L)).symm

/-- A point of bounded reach has an `lh` (uses closure of the reach under limits). -/
theorem exists_isLh (L : Laws R) (hC : Closed R) {κ : Ord} (hb : BoundedReach R κ) :
    ∃ H, IsLh R κ H := by
  obtain ⟨c, hc, hnc⟩ := hb
  have hne : ({y | R κ y} : Set Ord).Nonempty := ⟨κ, L.refl κ⟩
  have hbdd : BddAbove ({y | R κ y} : Set Ord) :=
    ⟨c, fun y hy => not_lt.1 fun hlt => hnc (L.between hy hc.le hlt.le)⟩
  have hmem : sSup {y | R κ y} ∈ ({y | R κ y} : Set Ord) := by
    by_contra hn
    apply hn
    refine hC κ _ (le_csSup hbdd (L.refl κ)) fun α hα => ?_
    obtain ⟨b, hb, hαb⟩ := exists_lt_of_lt_csSup hne hα
    exact ⟨b, hαb, lt_of_le_of_ne (le_csSup hbdd hb) (fun e => hn (e ▸ hb)), hb⟩
  exact ⟨_, hmem, fun y hy => le_csSup hbdd hy⟩

/-- Every `≤₁`-minimal point below the root of `H` is the root of a wall below `H`. -/
theorem exists_wall_of_min_lt_root (L : Laws R) (hC : Closed R) {κ H : Ord} (hκ : Min1 R κ)
    (hlt : κ < root R H) : ∃ H', Wall R H' ∧ H' < H ∧ root R H' = κ := by
  have hb : BoundedReach R κ := ⟨root R H, hlt, fun h => root_min L H κ hlt h⟩
  obtain ⟨H', hH'⟩ := exists_isLh L hC hb
  refine ⟨H', wall_of_isLh L hκ hH', ?_, root_eq_of_isLh L hκ hH'⟩
  exact (not_le.1 fun hle => root_min L H κ hlt (L.between hH'.1 hlt.le hle)).trans_le
    (root_le L H)

/-- **(b), order-type form.** The walls below a wall `H` are order isomorphic to the
`≤₁`-minimal points below `root H`, by `H' ↦ root H'`. -/
noncomputable def wallsBelowIso (L : Laws R) (hC : Closed R) {H : Ord} (hW : Wall R H) :
    {H' : Ord // Wall R H' ∧ H' < H} ≃o {κ : Ord // Min1 R κ ∧ κ < root R H} :=
  StrictMono.orderIsoOfSurjective
    (fun H' => ⟨root R H'.1, root_min L H'.1, (root_lt_root_iff L H'.2.1 hW).2 H'.2.2⟩)
    (fun a b hab => Subtype.mk_lt_mk.2
      ((root_lt_root_iff L a.2.1 b.2.1).2 (show a.1 < b.1 from hab)))
    (fun κ => by
      obtain ⟨H', hW', hlt, hr⟩ := exists_wall_of_min_lt_root L hC κ.2.1 κ.2.2
      exact ⟨⟨H', hW', hlt⟩, Subtype.ext hr⟩)

/-- All walls are order isomorphic to the `≤₁`-minimal points of bounded reach. -/
noncomputable def wallIso (L : Laws R) (hC : Closed R) :
    {H : Ord // Wall R H} ≃o {κ : Ord // Min1 R κ ∧ BoundedReach R κ} :=
  StrictMono.orderIsoOfSurjective
    (fun H => ⟨root R H.1, root_min L H.1, (H.2.isLh_root L).boundedReach L⟩)
    (fun a b hab => Subtype.mk_lt_mk.2
      ((root_lt_root_iff L a.2 b.2).2 (show a.1 < b.1 from hab)))
    (fun κ => by
      obtain ⟨H, hH⟩ := exists_isLh L hC κ.2.2
      exact ⟨⟨H, wall_of_isLh L κ.2.1 hH⟩, Subtype.ext (root_eq_of_isLh L κ.2.1 hH)⟩)

/-- The root of a wall `H` is the `ξ`-th `≤₁`-minimal point iff the walls below `H` have
order type `ξ`. -/
theorem isKappaIndex_root_iff (L : Laws R) (hC : Closed R) {H : Ord} (hW : Wall R H) (ξ : Ord) :
    IsKappaIndex R (root R H) ξ ↔ Nonempty ({H' : Ord // Wall R H' ∧ H' < H} ≃o Set.Iio ξ) :=
  ⟨fun h => h.2.map fun e => (wallsBelowIso L hC hW).trans e,
    fun h => ⟨root_min L H, h.map fun e => (wallsBelowIso L hC hW).symm.trans e⟩⟩

/-- Initial segments of the ordinals are isomorphic only when equal. -/
theorem Iio_iso_unique {ξ ξ' : Ord} (e : Set.Iio ξ ≃o Set.Iio ξ') : ξ = ξ' := by
  have e' : ξ.ToType ≃o ξ'.ToType :=
    (Ordinal.ToType.mk : Set.Iio ξ ≃o ξ.ToType).symm.trans
      (e.trans (Ordinal.ToType.mk : Set.Iio ξ' ≃o ξ'.ToType))
  have h := Ordinal.type_eq.2 ⟨e'.toRelIsoLT⟩
  simpa using h

/-- The κ-index of a point is unique. -/
theorem IsKappaIndex.unique {ρ ξ ξ' : Ord} (h : IsKappaIndex R ρ ξ) (h' : IsKappaIndex R ρ ξ') :
    ξ = ξ' := by
  obtain ⟨e⟩ := h.2
  obtain ⟨e'⟩ := h'.2
  exact Iio_iso_unique (e.symm.trans e')

/-- **(c1), abstract.** A strict limit of walls is `≤₁`-minimal. -/
theorem LimitOfWalls.min1 {σ : Ord} (h : LimitOfWalls R σ) : Min1 R σ := fun u hu hr => by
  obtain ⟨H, huH, hHσ, hW⟩ := h.2 u hu
  exact hW u huH.le σ hHσ hr

/-- **(c2), abstract.** For a `≤₁`-minimal `κ`, `lh(κ)` is the least wall at or above `κ`. -/
theorem isLeast_wall_ge (L : Laws R) {κ ν : Ord} (hκ : Min1 R κ) (h : IsLh R κ ν) :
    IsLeast {H | Wall R H ∧ κ ≤ H} ν :=
  ⟨⟨wall_of_isLh L hκ h, L.le h.1⟩, fun _ hH => not_lt.1 fun hlt => hH.1 κ hH.2 ν hlt h.1⟩

theorem lt_lh_of_not_wall (L : Laws R) {κ ν : Ord} (hκ : Min1 R κ) (h : IsLh R κ ν)
    (hn : ¬ Wall R κ) : κ < ν :=
  lt_of_le_of_ne (L.le h.1) fun e => hn (by rw [e]; exact wall_of_isLh L hκ h)

/-- **(c2), strict form.** If the `≤₁`-minimal `κ` is not itself a wall, `lh(κ)` is the least
wall strictly above `κ`. -/
theorem isLeast_wall_gt (L : Laws R) {κ ν : Ord} (hκ : Min1 R κ) (h : IsLh R κ ν)
    (hn : ¬ Wall R κ) : IsLeast {H | Wall R H ∧ κ < H} ν :=
  ⟨⟨wall_of_isLh L hκ h, lt_lh_of_not_wall L hκ h hn⟩,
    fun _ hH => (isLeast_wall_ge L hκ h).2 ⟨hH.1, hH.2.le⟩⟩

/-! ### 2. The laws from `presents` -/

section Presented

variable {rows : Rows}

/-- **Transitivity of row one**, directly from the presentation. -/
theorem rows1_trans (hR : presents (· ≤ 2) false rows) {a b c : Ord} (hab : rows 1 a b)
    (hbc : rows 1 b c) : rows 1 a c := by
  have h12 : (1 : ℕ) ≤ 2 := by decide
  have h1 := (hR.2 1 Nat.one_pos h12 a b).1 hab
  have h2 := (hR.2 1 Nat.one_pos h12 b c).1 hbc
  refine (hR.2 1 Nat.one_pos h12 a c).2 ⟨h1.1.trans h2.1, fun blocks hb n p hp v hv => ?_⟩
  exact (h1.2 blocks hb n p hp v hv).trans
    (h2.2 blocks hb n p hp v fun i hi => (hv i hi).trans_le h1.1)

/-- **Limit closure of row-one reach**, directly from the presentation: one existential
block has finitely many witnesses, which lie below some reached point. -/
theorem rows1_closed (hR : presents (· ≤ 2) false rows) {κ L : Ord} (hκL : κ ≤ L)
    (hcof : ∀ α < L, ∃ y, α < y ∧ y < L ∧ rows 1 κ y) : rows 1 κ L := by
  have h12 : (1 : ℕ) ≤ 2 := by decide
  refine (hR.2 1 Nat.one_pos h12 κ L).2 ⟨hκL, fun blocks hb n p hp v hv => ?_⟩
  match blocks, hb, hp with
  | [], _, _ => exact Iff.rfl
  | [k], _, hp =>
    constructor
    · rintro ⟨a, ha, hna⟩
      exact ⟨a, fun i => (ha i).trans_le hκL, hna⟩
    · rintro ⟨a, ha, hna⟩
      rcases hκL.eq_or_lt with heq | hlt
      · subst heq; exact ⟨a, ha, hna⟩
      · have hsup : Finset.univ.sup a < L :=
          (Finset.sup_lt_iff (bot_lt_of_lt hlt)).2 fun i _ => ha i
        obtain ⟨y, hy, -, hRy⟩ := hcof _ hsup
        have hy' := ((hR.2 1 Nat.one_pos h12 κ y).1 hRy).2 [k] (by simp) n p hp v hv
        exact hy'.2 ⟨a, fun i => (Finset.le_sup (Finset.mem_univ i)).trans_lt hy, hna⟩
  | _ :: _ :: _, hb, _ => exact absurd hb (by simp)

/-- Row one of a pure order-two presentation satisfies the four laws. -/
theorem laws (hR : presents (· ≤ 2) false rows) : Laws (rows 1) :=
  ⟨rows_refl hR Nat.one_pos (by decide), fun h => rows_le hR (by decide) h,
    fun h h' => rows1_trans hR h h',
    fun h hab hbc => Proofs.N61.rowOne_between hR (show (1 : ℕ) ≤ 2 by decide) hab hbc h⟩

theorem closed (hR : presents (· ≤ 2) false rows) : Closed (rows 1) :=
  fun _ _ h hc => rows1_closed hR h hc

theorem hardWall_iff_wall (H : Ord) : HardWall rows H ↔ Wall (rows 1) H := Iff.rfl

theorem isLimitOfHardWalls_iff (σ : Ord) :
    IsLimitOfHardWalls rows σ ↔ LimitOfWalls (rows 1) σ := Iff.rfl

/-! ### 3. Statements (a)–(c) for `HardWall` -/

/-- **(a)** `H` is a hard wall iff `H = lh(κ)` for some `≤₁`-minimal `κ`. -/
theorem hardWall_iff_lh (hR : presents (· ≤ 2) false rows) {H : Ord} :
    HardWall rows H ↔ ∃ κ, Min1 (rows 1) κ ∧ IsLh (rows 1) κ H :=
  wall_iff (laws hR)

/-- **(a)**, with bounded reach displayed. -/
theorem hardWall_iff_lh_bounded (hR : presents (· ≤ 2) false rows) {H : Ord} :
    HardWall rows H ↔
      ∃ κ, Min1 (rows 1) κ ∧ BoundedReach (rows 1) κ ∧ IsLh (rows 1) κ H :=
  (hardWall_iff_lh hR).trans
    ⟨fun ⟨κ, hκ, h⟩ => ⟨κ, hκ, h.boundedReach (laws hR), h⟩, fun ⟨κ, hκ, _, h⟩ => ⟨κ, hκ, h⟩⟩

/-- `lh(κ)` exists exactly when `κ` has bounded reach. -/
theorem exists_lh_iff_boundedReach (hR : presents (· ≤ 2) false rows) {κ : Ord} :
    (∃ H, IsLh (rows 1) κ H) ↔ BoundedReach (rows 1) κ :=
  ⟨fun ⟨_, h⟩ => h.boundedReach (laws hR), exists_isLh (laws hR) (closed hR)⟩

/-- **(a)**, the witness: a hard wall is the `lh` of its root, which is `≤₁`-minimal. -/
theorem hardWall_root (hR : presents (· ≤ 2) false rows) {H : Ord} (hH : HardWall rows H) :
    Min1 (rows 1) (root (rows 1) H) ∧ IsLh (rows 1) (root (rows 1) H) H :=
  ⟨root_min (laws hR) H, Wall.isLh_root (laws hR) hH⟩

/-- **(b)** `κ ↦ lh(κ)` is strictly increasing on `≤₁`-minimal ordinals (both directions). -/
theorem lh_strictMono (hR : presents (· ≤ 2) false rows) {κ κ' H H' : Ord}
    (hκ : Min1 (rows 1) κ) (hκ' : Min1 (rows 1) κ') (h : IsLh (rows 1) κ H)
    (h' : IsLh (rows 1) κ' H') : H < H' ↔ κ < κ' :=
  lh_lt_iff (laws hR) hκ hκ' h h'

/-- **(b)** Hard walls are ordered as their roots. -/
theorem hardWall_root_lt_iff (hR : presents (· ≤ 2) false rows) {H H' : Ord}
    (hH : HardWall rows H) (hH' : HardWall rows H') :
    root (rows 1) H < root (rows 1) H' ↔ H < H' :=
  root_lt_root_iff (laws hR) hH hH'

/-- **(b), "value index = κ-index".** The hard walls below a hard wall `H` are order
isomorphic to the `≤₁`-minimal ordinals below the root of `H`. -/
noncomputable def hardWallsBelowIso (hR : presents (· ≤ 2) false rows) {H : Ord}
    (hH : HardWall rows H) :
    {H' : Ord // HardWall rows H' ∧ H' < H} ≃o
      {κ : Ord // Min1 (rows 1) κ ∧ κ < root (rows 1) H} :=
  wallsBelowIso (laws hR) (closed hR) hH

/-- **(b)** The root of a hard wall `H` is the `ξ`-th `≤₁`-minimal ordinal iff `H` is the
`ξ`-th hard wall. -/
theorem isKappaIndex_root_iff_hardWalls (hR : presents (· ≤ 2) false rows) {H : Ord}
    (hH : HardWall rows H) (ξ : Ord) :
    IsKappaIndex (rows 1) (root (rows 1) H) ξ ↔
      Nonempty ({H' : Ord // HardWall rows H' ∧ H' < H} ≃o Set.Iio ξ) :=
  isKappaIndex_root_iff (laws hR) (closed hR) hH ξ

/-- **(c)** A strict limit of hard walls is `≤₁`-minimal. -/
theorem limit_min1 {σ : Ord} (hlim : IsLimitOfHardWalls rows σ) : Min1 (rows 1) σ :=
  LimitOfWalls.min1 hlim

/-- **(c)** `lh(σ)` is the least hard wall at or above a strict limit `σ` of hard walls. -/
theorem limit_lh_isLeast_ge (hR : presents (· ≤ 2) false rows) {σ ν : Ord}
    (hlim : IsLimitOfHardWalls rows σ) (h : IsLh (rows 1) σ ν) :
    IsLeast {H | HardWall rows H ∧ σ ≤ H} ν :=
  isLeast_wall_ge (laws hR) (limit_min1 hlim) h

/-- **(c)** If the strict limit `σ` of hard walls is not itself a hard wall, `lh(σ)` is the
least hard wall strictly above it. -/
theorem limit_lh_isLeast_gt (hR : presents (· ≤ 2) false rows) {σ ν : Ord}
    (hlim : IsLimitOfHardWalls rows σ) (hn : ¬ HardWall rows σ) (h : IsLh (rows 1) σ ν) :
    IsLeast {H | HardWall rows H ∧ σ < H} ν :=
  isLeast_wall_gt (laws hR) (limit_min1 hlim) h hn

end Presented

end LogicUnity.CrossRepo.RnKappaIndex

#print axioms LogicUnity.CrossRepo.RnKappaIndex.rows1_trans
#print axioms LogicUnity.CrossRepo.RnKappaIndex.rows1_closed
#print axioms LogicUnity.CrossRepo.RnKappaIndex.hardWall_iff_lh
#print axioms LogicUnity.CrossRepo.RnKappaIndex.hardWall_iff_lh_bounded
#print axioms LogicUnity.CrossRepo.RnKappaIndex.exists_lh_iff_boundedReach
#print axioms LogicUnity.CrossRepo.RnKappaIndex.lh_strictMono
#print axioms LogicUnity.CrossRepo.RnKappaIndex.hardWallsBelowIso
#print axioms LogicUnity.CrossRepo.RnKappaIndex.isKappaIndex_root_iff_hardWalls
#print axioms LogicUnity.CrossRepo.RnKappaIndex.IsKappaIndex.unique
#print axioms LogicUnity.CrossRepo.RnKappaIndex.limit_min1
#print axioms LogicUnity.CrossRepo.RnKappaIndex.limit_lh_isLeast_ge
#print axioms LogicUnity.CrossRepo.RnKappaIndex.limit_lh_isLeast_gt
