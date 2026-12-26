-- Origin: logic-unity, module LogicUnity.CrossRepo.RnKappaIndex; 161 of 372 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import LogicUnity.CrossRepo.RnHardWall

/-! # RnKappaIndex

34 of the 52 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnKappaIndex:
`Laws`, `Closed`, `Wall`, `Min1`, `IsLh`, `BoundedReach`, `root`, `LimitOfWalls`, `IsKappaIndex`,
`IsLh.boundedReach`, `boundedReach_of_wall_ge`, `root_mem`, `root_le_of`, `root_le`, `root_min`,
`Wall.isLh_root`, `wall_of_isLh`, `lh_lt_iff`, `root_eq_of_isLh`, `root_lt_root_iff` and 9 more.
-/

namespace LogicUnity.CrossRepo.RnKappaIndex

open OriginalProblems.Patterns Ordinal

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows_refl)

open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)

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

/-- **(a)**, the witness: a hard wall is the `lh` of its root, which is `≤₁`-minimal. -/
theorem hardWall_root (hR : presents (· ≤ 2) false rows) {H : Ord} (hH : HardWall rows H) :
    Min1 (rows 1) (root (rows 1) H) ∧ IsLh (rows 1) (root (rows 1) H) H :=
  ⟨root_min (laws hR) H, Wall.isLh_root (laws hR) hH⟩

/-- **(c)** A strict limit of hard walls is `≤₁`-minimal. -/
theorem limit_min1 {σ : Ord} (hlim : IsLimitOfHardWalls rows σ) : Min1 (rows 1) σ :=
  LimitOfWalls.min1 hlim

end Presented

end LogicUnity.CrossRepo.RnKappaIndex
