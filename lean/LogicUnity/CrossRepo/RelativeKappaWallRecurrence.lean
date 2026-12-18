import LogicUnity.CrossRepo.RelativeMinShift
import LogicUnity.CrossRepo.DotAnswerCoreWallGeometry
import LogicUnity.CrossRepo.DotWilkenHeightRelativePeriod
import LogicUnity.CrossRepo.DotWilkenHeightRelativeIndex
import LogicUnity.CrossRepo.RnKappaRecursion

/-!
# Relative `κ`-Enumeration, Cell Alignment, Shift-Additivity, and Second Recurrence (`A = C`, Link 2)

Uniformly for every positive (and, for the cell-alignment and recurrence laws, additively
indecomposable) ordinal `ρ : Ordinal.{0}`, this module builds Link 2 of the `A = C` programme
(`lanes/main/A-EQUALS-C-PLAN.md`) on top of Link 1 (`RelativeMinShift.min1_shift` and
`RelativeMinShift.reach_offset_wall`) and Dot's `relative_grid_restart` / `relativeIndex`:

1. **Relative `κ`-enumeration (`HasRelKappa`, `relKappa`, `relLh`)**:
   Intrinsic enumeration of `Min1 (rel1 ρ)` via `IsKappaIndex (rel1 ρ)`, bridged to
   `DotWilkenHeight.relativeIndex`, with uniqueness, strict monotonicity, downward closure,
   automatic bounded reach below any higher relative minimum, and normal recursion (`0`, `ξ + 1`,
   limit `iSup`).
2. **Cell alignment & divisibility (`AddIndec ρ`)**:
   After any bounded-reach `κ^ρ_ξ` with endpoint `e = relLh ρ (κ^ρ_ξ)`:
   - For `0 < r < ρ`: `κ^ρ_{ξ + r} = e + r` is non-divisible and a hard wall (`lh = e + r`).
   - At `r = ρ`: `κ^ρ_{ξ + ρ} = e + ρ = ρ * (e / ρ + 1)` is a divisible hard wall.
   - Globally: `ρ ∣ relKappa ρ ξ ↔ ρ ∣ ξ`.
3. **Divisible hard-wall shift-additivity**:
   At any divisible hard wall `d = relLh ρ (relKappa ρ α)`, `κ^ρ_{α + ξ} = d + κ^ρ_ξ` and
   `lh^ρ(κ^ρ_{α + ξ}) = d + lh^ρ(κ^ρ_ξ)` for `0 < ξ`. In particular, for `AddIndec ρ` and
   `β > 0`, `ρ * (q₀ + ω^β)` has the exact same component length as `ρ * ω^β`.
4. **Finite `R_ρ`-witnessing (`RelWitnessed`) & Reflection Lemma**:
   A finite `ρ`-closed set `S` with `w = max S` witnesses `w` if every `R_ρ`-covering `g` of `S`
   satisfies `w ≤ g w`. Using Link 1 (`min1_shift`), any `rel1 ρ κ (κ + w + 1)` at a divisible
   relative minimum `κ` reflects to a strictly smaller divisible relative minimum `κ' < κ` with
   `κ' + w ≤ relLh ρ κ'`.
5. **Relative Second Recurrence (Carlson Theorem 7.2 / Corollary 7.3 for general `AddIndec ρ`)**:
   - Unconditional lower bound: `relLh ρ (relKappa ρ β) ≤ relLh ρ (relKappa ρ (ρ * ω^β)) - relKappa ρ (ρ * ω^β)`.
   - Full equality below the first relative epsilon number (`BelowRelEps ρ ξ`, i.e.,
     `∀ η ≤ ξ, η < ρ * ω^η`): `HasRelKappa ρ ξ`, `BoundedReach (rel1 ρ) (relKappa ρ ξ)`,
     `RelWitnessed ρ (relLh ρ (relKappa ρ ξ))`,
     `relLh ρ (relKappa ρ (ρ * ω^β)) = relKappa ρ (ρ * ω^β) + relLh ρ (relKappa ρ β)`,
     and `relKappa ρ (ρ * ω^β) = ρ * ω^β`.
6. **`R1Calculator` `< ε₀` checks (`by decide`)** for the `ρ = 1` specialization.
-/

namespace LogicUnity.CrossRepo.RelativeKappaWallRecurrence

open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le rel2_le_rel1
  rel1_refl rel1_between proper_rel1_dvd rel1_laws rel1_closed no_proper_rel1_below_first_limit)
open RnKappaIndex (Laws Closed Min1 Wall IsLh BoundedReach root IsKappaIndex
  wall_of_isLh exists_isLh root_le root_min root_mem isLeast_wall_ge)
open RnKappaRecursion (min1_zero min1_succ_of_wall isLeast_min1_gt_wall isLeast_min1_gt_of_isLh)
open RnCarlson2016Part1Sec2 (AddIndec fOp fOp_zero fOp_zero_le fOp_zero_eq_self_iff_dvd
  rem rem_lt div_add_rem rem_eq_zero_iff_dvd div_rem_unique
  IsRhoClosed IsRhoEmb IsRhoCovering lemma_2_2_3_f0 lemma_2_4_1_imp_2 lemma_2_4_2_imp_3)
open LogicUnity.CrossRepo.DotWilkenHeight (MinBelow relativeIndex relativeIndex_eq_typein
  relativeIndex_monotone relativeIndex_strict relativeIndex_cofinal
  rel2_refl relative_fOp_shift_grid relative_grid_restart successor_multiple_no_proper_first)
open LogicUnity.CrossRepo.RelativeMinShift (rel2_eq_of_min1 no_rel1_across_min1
  no_rel2_across_min1 min1_shift reach_offset_wall)

/-! ### 1. Relative Component Theory & Intrinsic `κ`-Enumeration -/

section Enumeration

theorem rel_min1_zero (ρ : O) : Min1 (rel1 ρ) 0 :=
  fun _ hu => (not_lt_zero hu).elim

theorem rel_isLh_zero {ρ : O} (hρ : 0 < ρ) : IsLh (rel1 ρ) 0 0 := by
  refine ⟨rel1_refl ρ 0, fun y hy => ?_⟩
  by_contra h
  exact no_proper_rel1_below_first_limit hρ (mul_pos hρ Ordinal.omega0_pos)
    (lt_of_not_ge h) hy

theorem rel_wall_zero {ρ : O} (hρ : 0 < ρ) : Wall (rel1 ρ) 0 :=
  wall_of_isLh (rel1_laws hρ) (rel_min1_zero ρ) (rel_isLh_zero hρ)

theorem rel_isLh_self_of_not_dvd {ρ a : O} (hρ : 0 < ρ) (hnd : ¬ ρ ∣ a) :
    IsLh (rel1 ρ) a a := by
  refine ⟨rel1_refl ρ a, fun y hy => ?_⟩
  by_contra h
  exact hnd (proper_rel1_dvd hρ (lt_of_not_ge h) hy)

theorem rel_wall_of_min1_not_dvd {ρ a : O} (hρ : 0 < ρ) (hM : Min1 (rel1 ρ) a) (hnd : ¬ ρ ∣ a) :
    Wall (rel1 ρ) a :=
  wall_of_isLh (rel1_laws hρ) hM (rel_isLh_self_of_not_dvd hρ hnd)

theorem rel_isLh_succ_mul {ρ j : O} (hρ : 0 < ρ) :
    IsLh (rel1 ρ) (ρ * (j + 1)) (ρ * (j + 1)) := by
  refine ⟨rel1_refl ρ _, fun y hy => ?_⟩
  by_contra h
  exact successor_multiple_no_proper_first hρ (lt_of_not_ge h) hy

theorem rel_wall_of_min1_succ_mul {ρ j : O} (hρ : 0 < ρ) (hM : Min1 (rel1 ρ) (ρ * (j + 1))) :
    Wall (rel1 ρ) (ρ * (j + 1)) :=
  wall_of_isLh (rel1_laws hρ) hM (rel_isLh_succ_mul hρ)

private theorem type_Iio_eq_lift (ξ : O) :
    Ordinal.type (· < · : Set.Iio ξ → Set.Iio ξ → Prop) = Ordinal.lift.{1, 0} ξ := by
  let e : Set.Iio ξ ≃o ULift.{1, 0} ξ.ToType :=
    { toFun := fun x => ULift.up (Ordinal.ToType.mk x)
      invFun := fun x => Ordinal.ToType.mk.symm x.down
      left_inv := fun x => Ordinal.ToType.mk.symm_apply_apply x
      right_inv := fun x => by cases x; simp
      map_rel_iff' := fun {a b} => by
        change (Ordinal.ToType.mk a : ξ.ToType) ≤ Ordinal.ToType.mk b ↔ a ≤ b
        exact Ordinal.ToType.mk.map_rel_iff }
  have h := Ordinal.type_eq.2 ⟨e.toRelIsoLT⟩
  rw [h]
  change Ordinal.type (ULift.down ⁻¹'o (· < · : ξ.ToType → ξ.ToType → Prop)) = Ordinal.lift.{1, 0} ξ
  rw [Ordinal.type_ulift, Ordinal.type_toType]

/-- Bridge between `IsKappaIndex (rel1 ρ) κ ξ` and `DotWilkenHeight.relativeIndex ρ κ`. -/
theorem isKappaIndex_iff_relativeIndex {ρ κ ξ : O} :
    IsKappaIndex (rel1 ρ) κ ξ ↔ Min1 (rel1 ρ) κ ∧ relativeIndex ρ κ = Ordinal.lift.{1, 0} ξ := by
  let swap : {x : O // Min1 (rel1 ρ) x ∧ x < κ} ≃o MinBelow ρ κ :=
    { toFun := fun x => ⟨x.1, x.2.2, x.2.1⟩
      invFun := fun x => ⟨x.1, x.2.2, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hIio := type_Iio_eq_lift ξ
  constructor
  · rintro ⟨hM, ⟨e⟩⟩
    refine ⟨hM, ?_⟩
    have h1 : relativeIndex ρ κ = Ordinal.type (· < · : Set.Iio ξ → Set.Iio ξ → Prop) :=
      (swap.symm.trans e).ordinalType_congr
    exact h1.trans hIio
  · rintro ⟨hM, hidx⟩
    refine ⟨hM, ?_⟩
    have h1 : Ordinal.type (· < · : MinBelow ρ κ → MinBelow ρ κ → Prop) =
        Ordinal.type (· < · : Set.Iio ξ → Set.Iio ξ → Prop) := hidx.trans hIio.symm
    obtain ⟨r⟩ := Ordinal.type_eq.1 h1
    exact ⟨swap.trans (OrderIso.ofRelIsoLT r)⟩

theorem relativeIndex_le_lift (ρ b : O) : relativeIndex ρ b ≤ Ordinal.lift.{1, 0} b := by
  let f : (· < · : MinBelow ρ b → MinBelow ρ b → Prop) ↪r
      (· < · : Set.Iio b → Set.Iio b → Prop) :=
    { toFun := fun x => ⟨x.1, x.2.1⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (fun z : Set.Iio b => z.1) h)
      map_rel_iff' := Iff.rfl }
  exact f.ordinal_type_le.trans_eq (type_Iio_eq_lift b)

/-- Every `rel1 ρ`-minimal ordinal `κ` has a unique `κ`-index `ξ ≤ κ`. -/
theorem exists_isKappaIndex_of_min1 {ρ κ : O} (hM : Min1 (rel1 ρ) κ) :
    ∃ ξ : O, ξ ≤ κ ∧ IsKappaIndex (rel1 ρ) κ ξ := by
  have hle := relativeIndex_le_lift ρ κ
  have hlt : relativeIndex ρ κ < Ordinal.lift.{1, 0} (κ + 1) :=
    hle.trans_lt (Ordinal.lift_lt.2 (lt_add_one κ))
  obtain ⟨ξ, hξ⟩ := Ordinal.mem_range_lift_of_le hle
  refine ⟨ξ, Ordinal.lift_le.1 (hξ.symm ▸ hle), isKappaIndex_iff_relativeIndex.2 ⟨hM, hξ.symm⟩⟩

theorem isKappaIndex_strictMono {ρ κ₁ κ₂ ξ₁ ξ₂ : O}
    (h₁ : IsKappaIndex (rel1 ρ) κ₁ ξ₁) (h₂ : IsKappaIndex (rel1 ρ) κ₂ ξ₂) (hlt : κ₁ < κ₂) :
    ξ₁ < ξ₂ := by
  rw [isKappaIndex_iff_relativeIndex] at h₁ h₂
  apply Ordinal.lift_lt.1
  rw [← h₁.2, ← h₂.2]
  exact relativeIndex_strict hlt h₁.1

theorem isKappaIndex_unique {ρ κ₁ κ₂ ξ : O}
    (h₁ : IsKappaIndex (rel1 ρ) κ₁ ξ) (h₂ : IsKappaIndex (rel1 ρ) κ₂ ξ) : κ₁ = κ₂ := by
  rcases lt_trichotomy κ₁ κ₂ with hlt | rfl | hgt
  · exact ((isKappaIndex_strictMono h₁ h₂ hlt).ne rfl).elim
  · rfl
  · exact ((isKappaIndex_strictMono h₂ h₁ hgt).ne rfl).elim

/-- `HasRelKappa ρ ξ` means there exists a `rel1 ρ`-minimal ordinal of `κ`-index `ξ`. -/
def HasRelKappa (ρ ξ : O) : Prop :=
  ∃ κ : O, IsKappaIndex (rel1 ρ) κ ξ

/-- The `ξ`-th `rel1 ρ`-minimal ordinal (when `HasRelKappa ρ ξ`). -/
noncomputable def relKappa (ρ ξ : O) : O :=
  if h : HasRelKappa ρ ξ then Classical.choose h else 0

/-- The greatest `rel1 ρ`-reach of `κ` (when `BoundedReach (rel1 ρ) κ`). -/
noncomputable def relLh (ρ κ : O) : O :=
  sSup {y : O | rel1 ρ κ y}

theorem relKappa_spec {ρ ξ : O} (h : HasRelKappa ρ ξ) :
    IsKappaIndex (rel1 ρ) (relKappa ρ ξ) ξ := by
  simp only [relKappa, dif_pos h]
  exact Classical.choose_spec h

theorem relKappa_eq_of_isKappaIndex {ρ κ ξ : O} (h : IsKappaIndex (rel1 ρ) κ ξ) :
    relKappa ρ ξ = κ :=
  isKappaIndex_unique (relKappa_spec ⟨κ, h⟩) h

theorem relKappa_min1 {ρ ξ : O} (h : HasRelKappa ρ ξ) : Min1 (rel1 ρ) (relKappa ρ ξ) :=
  (relKappa_spec h).1

theorem relKappa_relativeIndex {ρ ξ : O} (h : HasRelKappa ρ ξ) :
    relativeIndex ρ (relKappa ρ ξ) = Ordinal.lift.{1, 0} ξ :=
  (isKappaIndex_iff_relativeIndex.1 (relKappa_spec h)).2

theorem hasRelKappa_of_lt {ρ η ξ : O} (h : HasRelKappa ρ ξ) (hlt : η < ξ) :
    HasRelKappa ρ η := by
  have hidx := relKappa_relativeIndex h
  have hlt1 : Ordinal.lift.{1, 0} η < relativeIndex ρ (relKappa ρ ξ) := by
    rw [hidx]; exact Ordinal.lift_lt.2 hlt
  obtain ⟨x, hx⟩ := Ordinal.typein_surj (α := MinBelow ρ (relKappa ρ ξ)) LT.lt hlt1
  refine ⟨x.1, isKappaIndex_iff_relativeIndex.2 ⟨x.2.2, ?_⟩⟩
  rw [relativeIndex_eq_typein x.2.1 x.2.2, hx]

theorem relKappa_strictMono {ρ η ξ : O} (h : HasRelKappa ρ ξ) (hlt : η < ξ) :
    relKappa ρ η < relKappa ρ ξ := by
  have hη := hasRelKappa_of_lt h hlt
  rcases lt_trichotomy (relKappa ρ η) (relKappa ρ ξ) with h1 | heq | h2
  · exact h1
  · exact (hlt.ne ((relKappa_spec hη).unique (heq ▸ relKappa_spec h))).elim
  · exact (hlt.asymm (isKappaIndex_strictMono (relKappa_spec h) (relKappa_spec hη) h2)).elim

theorem relKappa_mono {ρ η ξ : O} (h : HasRelKappa ρ ξ) (hle : η ≤ ξ) :
    relKappa ρ η ≤ relKappa ρ ξ := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact (relKappa_strictMono h hlt).le
  · exact le_rfl

theorem le_relKappa {ρ ξ : O} (h : HasRelKappa ρ ξ) : ξ ≤ relKappa ρ ξ := by
  apply Ordinal.lift_le.1
  rw [← relKappa_relativeIndex h]
  exact relativeIndex_le_lift ρ (relKappa ρ ξ)

/-- Every `relKappa ρ η` strictly below an existing `relKappa ρ ξ` automatically has bounded reach. -/
theorem boundedReach_of_lt_hasRelKappa {ρ η ξ : O} (h : HasRelKappa ρ ξ) (hlt : η < ξ) :
    BoundedReach (rel1 ρ) (relKappa ρ η) :=
  ⟨relKappa ρ ξ, relKappa_strictMono h hlt,
    fun r => relKappa_min1 h (relKappa ρ η) (relKappa_strictMono h hlt) r⟩

theorem relLh_spec {ρ κ : O} (hρ : 0 < ρ) (hb : BoundedReach (rel1 ρ) κ) :
    IsLh (rel1 ρ) κ (relLh ρ κ) := by
  obtain ⟨H, hH⟩ := exists_isLh (rel1_laws hρ) (rel1_closed ρ) hb
  have heq : relLh ρ κ = H := by
    apply le_antisymm
    · exact csSup_le ⟨κ, rel1_refl ρ κ⟩ fun y hy => hH.2 hy
    · exact le_csSup ⟨H, fun y hy => hH.2 hy⟩ hH.1
  rwa [heq]

theorem relLh_eq_of_isLh {ρ κ H : O} (hH : IsLh (rel1 ρ) κ H) : relLh ρ κ = H := by
  apply le_antisymm
  · exact csSup_le ⟨κ, rel1_refl ρ κ⟩ fun y hy => hH.2 hy
  · exact le_csSup ⟨H, fun y hy => hH.2 hy⟩ hH.1

theorem relLh_wall {ρ κ : O} (hρ : 0 < ρ) (hM : Min1 (rel1 ρ) κ)
    (hb : BoundedReach (rel1 ρ) κ) : Wall (rel1 ρ) (relLh ρ κ) :=
  wall_of_isLh (rel1_laws hρ) hM (relLh_spec hρ hb)

theorem relKappa_le_relLh {ρ κ : O} (hρ : 0 < ρ) (hb : BoundedReach (rel1 ρ) κ) :
    κ ≤ relLh ρ κ :=
  rel1_le (relLh_spec hρ hb).1

theorem relLh_lt_relKappa_of_lt {ρ η ξ : O} (hρ : 0 < ρ) (h : HasRelKappa ρ ξ) (hlt : η < ξ) :
    relLh ρ (relKappa ρ η) < relKappa ρ ξ := by
  have hb := boundedReach_of_lt_hasRelKappa h hlt
  by_contra hge
  have hle : relKappa ρ ξ ≤ relLh ρ (relKappa ρ η) := not_lt.1 hge
  exact relKappa_min1 h (relKappa ρ η) (relKappa_strictMono h hlt)
    (rel1_between (relKappa_strictMono h hlt).le hle (relLh_spec hρ hb).1)

theorem relLh_strictMono_kappa {ρ η ξ : O} (hρ : 0 < ρ) (h : HasRelKappa ρ ξ)
    (hbξ : BoundedReach (rel1 ρ) (relKappa ρ ξ)) (hlt : η < ξ) :
    relLh ρ (relKappa ρ η) < relLh ρ (relKappa ρ ξ) :=
  (relLh_lt_relKappa_of_lt hρ h hlt).trans_le (relKappa_le_relLh hρ hbξ)

/-- Recursion base: `κ^ρ_0 = 0`, `lh^ρ(0) = 0`. -/
theorem hasRelKappa_zero (ρ : O) : HasRelKappa ρ 0 := by
  refine ⟨0, isKappaIndex_iff_relativeIndex.2 ⟨rel_min1_zero ρ, ?_⟩⟩
  have hle := relativeIndex_le_lift ρ 0
  rw [Ordinal.lift_zero] at hle ⊢
  exact le_antisymm hle zero_le

theorem relKappa_zero (ρ : O) : relKappa ρ 0 = 0 := by
  apply relKappa_eq_of_isKappaIndex
  refine isKappaIndex_iff_relativeIndex.2 ⟨rel_min1_zero ρ, ?_⟩
  have hle := relativeIndex_le_lift ρ 0
  rw [Ordinal.lift_zero] at hle ⊢
  exact le_antisymm hle zero_le

theorem relLh_zero {ρ : O} (hρ : 0 < ρ) : relLh ρ 0 = 0 :=
  relLh_eq_of_isLh (rel_isLh_zero hρ)

/-- Recursion successor: if `κ^ρ_ξ` has bounded reach, `κ^ρ_{ξ + 1} = relLh ρ (κ^ρ_ξ) + 1`. -/
theorem isKappaIndex_succ {ρ ξ : O} (hρ : 0 < ρ) (h : HasRelKappa ρ ξ)
    (hb : BoundedReach (rel1 ρ) (relKappa ρ ξ)) :
    IsKappaIndex (rel1 ρ) (relLh ρ (relKappa ρ ξ) + 1) (ξ + 1) := by
  have hLh := relLh_spec hρ hb
  have hW := wall_of_isLh (rel1_laws hρ) (relKappa_min1 h) hLh
  have hM1 : Min1 (rel1 ρ) (relLh ρ (relKappa ρ ξ) + 1) :=
    min1_succ_of_wall hW
  have hlt : relKappa ρ ξ < relLh ρ (relKappa ρ ξ) + 1 :=
    (rel1_le hLh.1).trans_lt (lt_add_one _)
  -- Every `Min1` strictly below `relLh ρ (κ_ξ) + 1` is either `≤ relKappa ρ ξ`.
  have hno : ∀ x, relKappa ρ ξ < x → x < relLh ρ (relKappa ρ ξ) + 1 → ¬ Min1 (rel1 ρ) x := by
    intro x h1 h2 hMx
    exact hMx (relKappa ρ ξ) h1 (rel1_between h1.le (Order.lt_add_one_iff.1 h2) hLh.1)
  refine isKappaIndex_iff_relativeIndex.2 ⟨hM1, ?_⟩
  have hidx_eq : relativeIndex ρ (relLh ρ (relKappa ρ ξ) + 1) =
      relativeIndex ρ (relKappa ρ ξ) + 1 := by
    apply le_antisymm
    · apply le_of_forall_lt
      intro y hy
      obtain ⟨x, hx⟩ := Ordinal.typein_surj (α := MinBelow ρ (relLh ρ (relKappa ρ ξ) + 1)) LT.lt hy
      rw [← hx, ← relativeIndex_eq_typein x.2.1 x.2.2]
      rcases lt_trichotomy x.1 (relKappa ρ ξ) with h1 | h1 | h1
      · exact (relativeIndex_strict h1 x.2.2).trans (lt_add_one _)
      · rw [h1]; exact lt_add_one _
      · exact (hno x.1 h1 x.2.1 x.2.2).elim
    · exact Order.add_one_le_of_lt (relativeIndex_strict hlt (relKappa_min1 h))
  rw [hidx_eq, relKappa_relativeIndex h, Ordinal.lift_add, Ordinal.lift_one]

theorem hasRelKappa_succ {ρ ξ : O} (hρ : 0 < ρ) (h : HasRelKappa ρ ξ)
    (hb : BoundedReach (rel1 ρ) (relKappa ρ ξ)) : HasRelKappa ρ (ξ + 1) :=
  ⟨_, isKappaIndex_succ hρ h hb⟩

theorem relKappa_succ {ρ ξ : O} (hρ : 0 < ρ) (h : HasRelKappa ρ ξ)
    (hb : BoundedReach (rel1 ρ) (relKappa ρ ξ)) :
    relKappa ρ (ξ + 1) = relLh ρ (relKappa ρ ξ) + 1 :=
  relKappa_eq_of_isKappaIndex (isKappaIndex_succ hρ h hb)

private theorem bddAbove_range_Iio (ξ : O) (f : Set.Iio ξ → O) :
    BddAbove (Set.range f) := by
  haveI : Small.{0} (Set.Iio ξ) := small_of_injective Ordinal.ToType.mk.injective
  exact Ordinal.bddAbove_of_small

private theorem bddAbove_range_Iio_lift (ξ : O) (f : Set.Iio ξ → Ordinal.{1}) :
    BddAbove (Set.range f) := by
  haveI : Small.{1} (Set.Iio ξ) := small_self _
  exact Ordinal.bddAbove_of_small

/-- Recursion limit: if `Order.IsSuccLimit ξ` and `∀ η < ξ, HasRelKappa ρ η`, then `HasRelKappa ρ ξ`
and `relKappa ρ ξ = ⨆ η : Set.Iio ξ, relKappa ρ η.1`. -/
theorem isKappaIndex_limit {ρ ξ : O} (hlim : Order.IsSuccLimit ξ)
    (hbelow : ∀ η < ξ, HasRelKappa ρ η) :
    IsKappaIndex (rel1 ρ) (⨆ η : Set.Iio ξ, relKappa ρ η.1) ξ := by
  let L : O := ⨆ η : Set.Iio ξ, relKappa ρ η.1
  have hbdd : BddAbove (Set.range fun η : Set.Iio ξ => relKappa ρ η.1) :=
    bddAbove_range_Iio ξ _
  have hle_L : ∀ η : Set.Iio ξ, relKappa ρ η.1 ≤ L := fun η => le_ciSup hbdd η
  have hlt_L : ∀ η : Set.Iio ξ, relKappa ρ η.1 < L := fun η => by
    have hη1 : η.1 + 1 < ξ := by simpa [Order.succ_eq_add_one] using hlim.succ_lt η.2
    exact (relKappa_strictMono (hbelow _ hη1) (lt_add_one η.1)).trans_le (hle_L ⟨η.1 + 1, hη1⟩)
  have hcof : ∀ x < L, ∃ η : Set.Iio ξ, x < relKappa ρ η.1 := fun x hx =>
    Ordinal.lt_iSup_iff.1 hx
  have hML : Min1 (rel1 ρ) L := by
    intro u hu hr
    obtain ⟨η, hη⟩ := hcof u hu
    exact relKappa_min1 (hbelow η.1 η.2) u hη (rel1_between hη.le (hle_L η) hr)
  refine isKappaIndex_iff_relativeIndex.2 ⟨hML, ?_⟩
  have hidx := relativeIndex_cofinal (ι := Set.Iio ξ) (ρ := ρ) (fun η => relKappa ρ η.1) hle_L hcof
  rw [hidx]
  apply le_antisymm
  · exact Ordinal.iSup_le fun η => by
      rw [relKappa_relativeIndex (hbelow η.1 η.2)]
      exact (Ordinal.lift_lt.2 η.2).le
  · apply le_of_forall_lt
    intro y hy
    obtain ⟨η, hη⟩ := Ordinal.mem_range_lift_of_le hy.le
    have hη_lt : η < ξ := Ordinal.lift_lt.1 (hη.symm ▸ hy)
    have hη1 : η + 1 < ξ := by simpa [Order.succ_eq_add_one] using hlim.succ_lt hη_lt
    have h1 : y < relativeIndex ρ (relKappa ρ (η + 1)) := by
      rw [← hη, relKappa_relativeIndex (hbelow _ hη1)]
      exact Ordinal.lift_lt.2 (lt_add_one η)
    exact h1.trans_le (le_ciSup (bddAbove_range_Iio_lift ξ _) ⟨η + 1, hη1⟩)

theorem hasRelKappa_limit {ρ ξ : O} (hlim : Order.IsSuccLimit ξ)
    (hbelow : ∀ η < ξ, HasRelKappa ρ η) : HasRelKappa ρ ξ :=
  ⟨_, isKappaIndex_limit hlim hbelow⟩

theorem relKappa_limit {ρ ξ : O} (hlim : Order.IsSuccLimit ξ)
    (hbelow : ∀ η < ξ, HasRelKappa ρ η) :
    relKappa ρ ξ = ⨆ η : Set.Iio ξ, relKappa ρ η.1 :=
  relKappa_eq_of_isKappaIndex (isKappaIndex_limit hlim hbelow)

theorem relKappa_limit_eq_iSup_lh {ρ ξ : O} (hρ : 0 < ρ) (hlim : Order.IsSuccLimit ξ)
    (hbelow : ∀ η < ξ, HasRelKappa ρ η) :
    relKappa ρ ξ = ⨆ η : Set.Iio ξ, relLh ρ (relKappa ρ η.1) := by
  have hξ := hasRelKappa_limit hlim hbelow
  apply le_antisymm
  · rw [relKappa_limit hlim hbelow]
    refine Ordinal.iSup_le fun η => ?_
    exact (relKappa_le_relLh hρ (boundedReach_of_lt_hasRelKappa hξ η.2)).trans
      (le_ciSup (bddAbove_range_Iio ξ _) η)
  · refine Ordinal.iSup_le fun η => (relLh_lt_relKappa_of_lt hρ hξ η.2).le

end Enumeration

/-! ### 2. Cell Alignment & Divisibility Equivalence (`AddIndec ρ`) -/

section CellAlignment

private theorem isSuccLimit_add_right (a : O) {b : O} (hb : Order.IsSuccLimit b) :
    Order.IsSuccLimit (a + b) :=
  Ordinal.isSuccLimit_add a hb

private theorem isSuccLimit_mul_right {a b : O} (ha : 0 < a) (hb : Order.IsSuccLimit b) :
    Order.IsSuccLimit (a * b) := by
  refine ⟨not_isMin_iff.2 ⟨0, mul_pos ha (pos_iff_ne_zero.2 hb.ne_bot)⟩, fun c hc => ?_⟩
  have hdiv : c / a < b := (Ordinal.lt_mul_iff_div_lt ha.ne').1 hc.lt
  have hdiv1 : c / a + 1 < b := by simpa [Order.succ_eq_add_one] using hb.succ_lt hdiv
  have hlt1 : c < a * (c / a + 1) := (Ordinal.lt_mul_iff_div_lt ha.ne').2 (lt_add_one _)
  exact hc.2 hlt1 ((mul_lt_mul_iff_right₀ ha).2 hdiv1)

private theorem isSuccLimit_one_lt {a : O} (ha : Order.IsSuccLimit a) : (1 : O) < a := by
  have h0 : (0 : O) < a := pos_iff_ne_zero.2 ha.ne_bot
  simpa [Order.succ_eq_add_one] using ha.succ_lt h0

private theorem not_dvd_add_of_addIndec {ρ e r : O} (hρ : AddIndec ρ)
    (hr0 : 0 < r) (hr : r < ρ) : ¬ ρ ∣ (e + r) := by
  intro hd
  have hrem0 : rem ρ (e + r) = 0 := (rem_eq_zero_iff_dvd hρ.pos).2 hd
  have hm_lt : rem ρ e < ρ := rem_lt hρ.pos e
  have hsum_lt : rem ρ e + r < ρ := hρ.2 (rem ρ e) r hm_lt hr
  have heq : e + r = ρ * (e / ρ) + (rem ρ e + r) := by
    rw [← add_assoc, div_add_rem]
  have hrem_eq : rem ρ e + r = rem ρ (e + r) := (div_rem_unique hsum_lt heq).2
  rw [hrem0] at hrem_eq
  exact (lt_of_le_of_lt zero_le (lt_add_of_pos_right (rem ρ e) hr0)).ne' hrem_eq

private theorem add_rho_eq_mul_succ {ρ e : O} (hρ : AddIndec ρ) :
    e + ρ = ρ * (e / ρ + 1) := by
  calc e + ρ = (ρ * (e / ρ) + rem ρ e) + ρ := congrArg (· + ρ) (div_add_rem ρ e).symm
    _ = ρ * (e / ρ) + (rem ρ e + ρ) := add_assoc _ _ _
    _ = ρ * (e / ρ) + ρ := by rw [hρ.add_eq_self (rem_lt hρ.pos e)]
    _ = ρ * (e / ρ + 1) := by rw [mul_add, mul_one]

/-- **Cell interior (`0 < r < ρ`)**: After any bounded-reach `κ^ρ_ξ` with endpoint `e`,
every `ξ + r` (`0 < r < ρ`) has `κ^ρ_{ξ + r} = e + r`, non-divisible by `ρ`, with `lh = e + r`
and `Wall (rel1 ρ) (e + r)`. -/
theorem relKappa_cell_interior {ρ ξ : O} (hρ : AddIndec ρ) (hξ : HasRelKappa ρ ξ)
    (hb : BoundedReach (rel1 ρ) (relKappa ρ ξ)) :
    ∀ r, 0 < r → r < ρ →
      HasRelKappa ρ (ξ + r) ∧
      relKappa ρ (ξ + r) = relLh ρ (relKappa ρ ξ) + r ∧
      ¬ ρ ∣ (relLh ρ (relKappa ρ ξ) + r) ∧
      IsLh (rel1 ρ) (relLh ρ (relKappa ρ ξ) + r) (relLh ρ (relKappa ρ ξ) + r) ∧
      Wall (rel1 ρ) (relLh ρ (relKappa ρ ξ) + r) := by
  set e := relLh ρ (relKappa ρ ξ)
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro hr0 hr
    have hnd : ¬ ρ ∣ (e + r) := not_dvd_add_of_addIndec hρ hr0 hr
    have hisLh : IsLh (rel1 ρ) (e + r) (e + r) := rel_isLh_self_of_not_dvd hρ.pos hnd
    rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl | ⟨t, rfl⟩ | hlim
    · exact (lt_irrefl 0 hr0).elim
    · rw [Order.succ_eq_add_one] at hr0 hr hnd hisLh ⊢
      rcases eq_zero_or_pos t with rfl | ht0
      · -- `r = 1`
        rw [zero_add] at hnd hisLh ⊢
        have h1 : HasRelKappa ρ (ξ + 1) := hasRelKappa_succ hρ.pos hξ hb
        have heq : relKappa ρ (ξ + 1) = e + 1 := relKappa_succ hρ.pos hξ hb
        have hM : Min1 (rel1 ρ) (e + 1) := heq ▸ relKappa_min1 h1
        exact ⟨h1, heq, hnd, hisLh, wall_of_isLh (rel1_laws hρ.pos) hM hisLh⟩
      · -- `r = t + 1` with `0 < t`
        have ht_lt : t < Order.succ t := Order.lt_succ t
        have ht_ρ : t < ρ := by rw [Order.succ_eq_add_one] at ht_lt; exact ht_lt.trans hr
        obtain ⟨hξt, hκt, _, hLht, _⟩ := ih t ht_lt ht0 ht_ρ
        have hbt : BoundedReach (rel1 ρ) (relKappa ρ (ξ + t)) := by
          rw [hκt]; exact hLht.boundedReach (rel1_laws hρ.pos)
        have h1 : HasRelKappa ρ (ξ + (t + 1)) := by
          rw [← add_assoc]; exact hasRelKappa_succ hρ.pos hξt hbt
        have heq : relKappa ρ (ξ + (t + 1)) = e + (t + 1) := by
          rw [← add_assoc, relKappa_succ hρ.pos hξt hbt, hκt, relLh_eq_of_isLh hLht, add_assoc]
        have hM : Min1 (rel1 ρ) (e + (t + 1)) := heq ▸ relKappa_min1 h1
        exact ⟨h1, heq, hnd, hisLh, wall_of_isLh (rel1_laws hρ.pos) hM hisLh⟩
    · -- `r` is a limit ordinal `< ρ`
      have hlim_ξr : Order.IsSuccLimit (ξ + r) := isSuccLimit_add_right ξ hlim
      have hbelow : ∀ η < ξ + r, HasRelKappa ρ η := by
        intro η hη
        rcases lt_or_ge η ξ with h1 | h1
        · exact hasRelKappa_of_lt hξ h1
        · rcases h1.eq_or_lt with rfl | h2
          · exact hξ
          · have hsub : ξ + (η - ξ) = η := Ordinal.add_sub_cancel_of_le h2.le
            have hpos : 0 < η - ξ := by
              by_contra h0
              have h0' : η - ξ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
              rw [h0', add_zero] at hsub
              exact h2.ne hsub
            have hlt_r : η - ξ < r := by
              rw [← add_lt_add_iff_left ξ, hsub]; exact hη
            rw [← hsub]
            exact (ih (η - ξ) hlt_r hpos (hlt_r.trans hr)).1
      have hξr : HasRelKappa ρ (ξ + r) := hasRelKappa_limit hlim_ξr hbelow
      have heq : relKappa ρ (ξ + r) = e + r := by
        rw [relKappa_limit hlim_ξr hbelow]
        apply le_antisymm
        · refine Ordinal.iSup_le fun η => ?_
          rcases le_or_gt η.1 ξ with h1 | h1
          · exact (relKappa_mono hξ h1).trans
              ((relKappa_le_relLh hρ.pos hb).trans le_self_add)
          · have hsub : ξ + (η.1 - ξ) = η.1 := Ordinal.add_sub_cancel_of_le h1.le
            have hpos : 0 < η.1 - ξ := by
              by_contra h0
              have h0' : η.1 - ξ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
              rw [h0', add_zero] at hsub; exact h1.ne hsub
            have hlt_r : η.1 - ξ < r := by
              rw [← add_lt_add_iff_left ξ, hsub]; exact η.2
            rw [← hsub, (ih (η.1 - ξ) hlt_r hpos (hlt_r.trans hr)).2.1]
            exact (add_le_add_iff_left e).2 hlt_r.le
        · -- By normality of `e + ·` at limit `r`: `e + r = ⨆ t < r, e + t`
          have hnorm := (Order.isNormal_iff.1 (Ordinal.isNormal_add_right e)).2 r hlim
          apply hnorm
          intro t ht
          rcases eq_zero_or_pos t with rfl | ht0
          · rw [add_zero]
            have hξ1 : ξ + 1 < ξ + r := (add_lt_add_iff_left ξ).2 (isSuccLimit_one_lt hlim)
            exact (le_of_lt (lt_add_one e)).trans_eq
              (relKappa_succ hρ.pos hξ hb).symm |>.trans
              (le_ciSup (bddAbove_range_Iio (ξ + r) _) ⟨ξ + 1, hξ1⟩)
          · have hξt : ξ + t < ξ + r := (add_lt_add_iff_left ξ).2 ht
            have hκt := (ih t ht ht0 (ht.trans hr)).2.1
            exact hκt.symm.le.trans (le_ciSup (bddAbove_range_Iio (ξ + r) _) ⟨ξ + t, hξt⟩)
      have hM : Min1 (rel1 ρ) (e + r) := heq ▸ relKappa_min1 hξr
      exact ⟨hξr, heq, hnd, hisLh, wall_of_isLh (rel1_laws hρ.pos) hM hisLh⟩

/-- **Cell endpoint (`r = ρ`)**: After any bounded-reach `κ^ρ_ξ` with endpoint `e`,
`κ^ρ_{ξ + ρ} = e + ρ = ρ * (e / ρ + 1)` is a **divisible relative hard wall**
(`ρ ∣ (e + ρ)`, `IsLh (rel1 ρ) (e + ρ) (e + ρ)`, `Wall (rel1 ρ) (e + ρ)`). -/
theorem relKappa_cell_endpoint {ρ ξ : O} (hρ : AddIndec ρ) (hξ : HasRelKappa ρ ξ)
    (hb : BoundedReach (rel1 ρ) (relKappa ρ ξ)) :
    HasRelKappa ρ (ξ + ρ) ∧
    relKappa ρ (ξ + ρ) = relLh ρ (relKappa ρ ξ) + ρ ∧
    ρ ∣ (relLh ρ (relKappa ρ ξ) + ρ) ∧
    IsLh (rel1 ρ) (relLh ρ (relKappa ρ ξ) + ρ) (relLh ρ (relKappa ρ ξ) + ρ) ∧
    Wall (rel1 ρ) (relLh ρ (relKappa ρ ξ) + ρ) := by
  set e := relLh ρ (relKappa ρ ξ)
  have he_eq : e + ρ = ρ * (e / ρ + 1) := add_rho_eq_mul_succ hρ
  have hdvd : ρ ∣ (e + ρ) := ⟨e / ρ + 1, he_eq⟩
  have hisLh : IsLh (rel1 ρ) (e + ρ) (e + ρ) := he_eq.symm ▸ rel_isLh_succ_mul hρ.pos
  rcases eq_or_lt_of_le (Order.one_le_iff_pos.2 hρ.pos) with h1 | h1lt
  · -- `ρ = 1`
    have hρ1 : ρ = 1 := h1.symm
    subst hρ1
    have hξ1 := hasRelKappa_succ hρ.pos hξ hb
    have hκ1 := relKappa_succ hρ.pos hξ hb
    have hM : Min1 (rel1 1) (e + 1) := hκ1 ▸ relKappa_min1 hξ1
    exact ⟨hξ1, hκ1, hdvd, hisLh, wall_of_isLh (rel1_laws hρ.pos) hM hisLh⟩
  · -- `1 < ρ`, so `ρ` is a limit ordinal (since `AddIndec ρ`)
    have hlimρ : Order.IsSuccLimit ρ := by
      refine ⟨not_isMin_iff.2 ⟨0, hρ.pos⟩, fun b hb_lt => ?_⟩
      have hb1 : b + 1 < ρ := hρ.2 b 1 hb_lt.lt h1lt
      exact hb_lt.2 (lt_add_one b) hb1
    have hlim_ξρ : Order.IsSuccLimit (ξ + ρ) := isSuccLimit_add_right ξ hlimρ
    have hbelow : ∀ η < ξ + ρ, HasRelKappa ρ η := by
      intro η hη
      rcases lt_or_ge η ξ with h1 | h1
      · exact hasRelKappa_of_lt hξ h1
      · rcases h1.eq_or_lt with rfl | h2
        · exact hξ
        · have hsub : ξ + (η - ξ) = η := Ordinal.add_sub_cancel_of_le h2.le
          have hpos : 0 < η - ξ := by
            by_contra h0
            have h0' : η - ξ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
            rw [h0', add_zero] at hsub; exact h2.ne hsub
          have hlt_ρ : η - ξ < ρ := by rw [← add_lt_add_iff_left ξ, hsub]; exact hη
          rw [← hsub]
          exact (relKappa_cell_interior hρ hξ hb (η - ξ) hpos hlt_ρ).1
    have hξρ : HasRelKappa ρ (ξ + ρ) := hasRelKappa_limit hlim_ξρ hbelow
    have heq : relKappa ρ (ξ + ρ) = e + ρ := by
      rw [relKappa_limit hlim_ξρ hbelow]
      apply le_antisymm
      · refine Ordinal.iSup_le fun η => ?_
        rcases le_or_gt η.1 ξ with h1 | h1
        · exact (relKappa_mono hξ h1).trans
            ((relKappa_le_relLh hρ.pos hb).trans le_self_add)
        · have hsub : ξ + (η.1 - ξ) = η.1 := Ordinal.add_sub_cancel_of_le h1.le
          have hpos : 0 < η.1 - ξ := by
            by_contra h0
            have h0' : η.1 - ξ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
            rw [h0', add_zero] at hsub; exact h1.ne hsub
          have hlt_ρ : η.1 - ξ < ρ := by rw [← add_lt_add_iff_left ξ, hsub]; exact η.2
          rw [← hsub, (relKappa_cell_interior hρ hξ hb (η.1 - ξ) hpos hlt_ρ).2.1]
          exact (add_le_add_iff_left e).2 hlt_ρ.le
      · have hnorm := (Order.isNormal_iff.1 (Ordinal.isNormal_add_right e)).2 ρ hlimρ
        apply hnorm
        intro r hr
        rcases eq_zero_or_pos r with rfl | hr0
        · rw [add_zero]
          have hξ1 : ξ + 1 < ξ + ρ := (add_lt_add_iff_left ξ).2 h1lt
          exact (le_of_lt (lt_add_one e)).trans_eq
            (relKappa_succ hρ.pos hξ hb).symm |>.trans
            (le_ciSup (bddAbove_range_Iio (ξ + ρ) _) ⟨ξ + 1, hξ1⟩)
        · have hξr : ξ + r < ξ + ρ := (add_lt_add_iff_left ξ).2 hr
          have hκr := (relKappa_cell_interior hρ hξ hb r hr0 hr).2.1
          exact hκr.symm.le.trans (le_ciSup (bddAbove_range_Iio (ξ + ρ) _) ⟨ξ + r, hξr⟩)
    have hM : Min1 (rel1 ρ) (e + ρ) := heq ▸ relKappa_min1 hξρ
    exact ⟨hξρ, heq, hdvd, hisLh, wall_of_isLh (rel1_laws hρ.pos) hM hisLh⟩

/-- Initial cell (`ξ < ρ`): `κ^ρ_ξ = ξ`, `lh^ρ(ξ) = ξ`, and `Wall (rel1 ρ) ξ`. -/
theorem relKappa_of_lt_rho {ρ ξ : O} (hρ : AddIndec ρ) (hξ : ξ < ρ) :
    HasRelKappa ρ ξ ∧ relKappa ρ ξ = ξ ∧ IsLh (rel1 ρ) ξ ξ ∧ Wall (rel1 ρ) ξ := by
  rcases eq_zero_or_pos ξ with rfl | hξ0
  · exact ⟨hasRelKappa_zero ρ, relKappa_zero ρ, rel_isLh_zero hρ.pos, rel_wall_zero hρ.pos⟩
  · have hb0 : BoundedReach (rel1 ρ) (relKappa ρ 0) := by
      rw [relKappa_zero]; exact (rel_isLh_zero hρ.pos).boundedReach (rel1_laws hρ.pos)
    have h := relKappa_cell_interior hρ (hasRelKappa_zero ρ) hb0 ξ hξ0 hξ
    rw [zero_add, relKappa_zero, relLh_zero hρ.pos, zero_add] at h
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- At `ξ = ρ`: `κ^ρ_ρ = ρ`, `lh^ρ(ρ) = ρ`, and `Wall (rel1 ρ) ρ`. -/
theorem relKappa_rho {ρ : O} (hρ : AddIndec ρ) :
    HasRelKappa ρ ρ ∧ relKappa ρ ρ = ρ ∧ IsLh (rel1 ρ) ρ ρ ∧ Wall (rel1 ρ) ρ := by
  have hb0 : BoundedReach (rel1 ρ) (relKappa ρ 0) := by
    rw [relKappa_zero]; exact (rel_isLh_zero hρ.pos).boundedReach (rel1_laws hρ.pos)
  have h := relKappa_cell_endpoint hρ (hasRelKappa_zero ρ) hb0
  rw [zero_add, relKappa_zero, relLh_zero hρ.pos, zero_add] at h
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **Global divisibility equivalence (`AddIndec ρ`)**:
`ρ ∣ relKappa ρ ξ ↔ ρ ∣ ξ` for every `ξ` with `HasRelKappa ρ ξ`. -/
theorem relKappa_dvd_iff {ρ : O} (hρ : AddIndec ρ) :
    ∀ ξ, HasRelKappa ρ ξ → (ρ ∣ relKappa ρ ξ ↔ ρ ∣ ξ) := by
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro hξ
    have hdiv := div_add_rem ρ ξ
    rcases eq_zero_or_pos (rem ρ ξ) with hr0 | hrpos
    · -- `ρ ∣ ξ`, so `ξ = ρ * q`
      have hdξ : ρ ∣ ξ := (rem_eq_zero_iff_dvd hρ.pos).1 hr0
      refine iff_of_true ?_ hdξ
      set q := ξ / ρ
      have hξ_eq : ξ = ρ * q := by rw [← hdiv, hr0, add_zero]
      rcases Ordinal.zero_or_succ_or_isSuccLimit q with hq0 | ⟨q₀, hq⟩ | hqlim
      · rw [hξ_eq, hq0, mul_zero, relKappa_zero]; exact dvd_zero ρ
      · have hξ_eq' : ξ = ρ * q₀ + ρ := by
          rw [hξ_eq, ← hq, Order.succ_eq_add_one, mul_add, mul_one]
        have hlt : ρ * q₀ < ξ := by rw [hξ_eq']; exact lt_add_of_pos_right _ hρ.pos
        have hq₀ := hasRelKappa_of_lt hξ hlt
        have hbq₀ := boundedReach_of_lt_hasRelKappa hξ hlt
        have hend := relKappa_cell_endpoint hρ hq₀ hbq₀
        rw [hξ_eq', hend.2.1]
        exact hend.2.2.1
      · -- `q` is a limit ordinal, so `ξ = ρ * q` is a limit ordinal
        have hlimξ : Order.IsSuccLimit ξ := by
          rw [hξ_eq]
          exact isSuccLimit_mul_right hρ.pos hqlim
        have hbelow : ∀ η < ξ, HasRelKappa ρ η := fun η hη => hasRelKappa_of_lt hξ hη
        rw [relKappa_limit hlimξ hbelow]
        -- Show the iSup equals `ρ * (⨆ q' < q, relKappa ρ (ρ * q') / ρ)`
        have hsup_eq : (⨆ η : Set.Iio ξ, relKappa ρ η.1) =
            ρ * (⨆ q' : Set.Iio q, relKappa ρ (ρ * q'.1) / ρ) := by
          apply le_antisymm
          · refine Ordinal.iSup_le fun η => ?_
            have hη_lt : η.1 < ρ * q := hξ_eq ▸ η.2
            have hdiv_lt : η.1 / ρ < q := (Ordinal.lt_mul_iff_div_lt hρ.ne_zero).1 hη_lt
            have hq'1 : η.1 / ρ + 1 < q := by
              simpa [Order.succ_eq_add_one] using hqlim.succ_lt hdiv_lt
            have hη_le : η.1 ≤ ρ * (η.1 / ρ + 1) :=
              ((Ordinal.lt_mul_iff_div_lt hρ.ne_zero).2 (lt_add_one _)).le
            have hρq'_lt : ρ * (η.1 / ρ + 1) < ξ :=
              ((mul_lt_mul_iff_right₀ hρ.pos).2 hq'1).trans_eq hξ_eq.symm
            have hd_q' : ρ ∣ relKappa ρ (ρ * (η.1 / ρ + 1)) :=
              (ih _ hρq'_lt (hbelow _ hρq'_lt)).2 ⟨_, rfl⟩
            have hmul_div : relKappa ρ (ρ * (η.1 / ρ + 1)) =
                ρ * (relKappa ρ (ρ * (η.1 / ρ + 1)) / ρ) := by
              have h1 := div_add_rem ρ (relKappa ρ (ρ * (η.1 / ρ + 1)))
              rw [(rem_eq_zero_iff_dvd hρ.pos).2 hd_q', add_zero] at h1
              exact h1.symm
            calc relKappa ρ η.1 ≤ relKappa ρ (ρ * (η.1 / ρ + 1)) :=
                  relKappa_mono (hbelow _ hρq'_lt) hη_le
              _ = ρ * (relKappa ρ (ρ * (η.1 / ρ + 1)) / ρ) := hmul_div
              _ ≤ ρ * (⨆ q' : Set.Iio q, relKappa ρ (ρ * q'.1) / ρ) :=
                  mul_le_mul_right (le_ciSup (bddAbove_range_Iio q _) ⟨η.1 / ρ + 1, hq'1⟩) ρ
          · rw [Ordinal.mul_iSup]
            refine Ordinal.iSup_le fun q' => ?_
            have hρq'_lt : ρ * q'.1 < ξ := by
              rw [hξ_eq]; exact (mul_lt_mul_iff_right₀ hρ.pos).2 q'.2
            have hd_q' : ρ ∣ relKappa ρ (ρ * q'.1) :=
              (ih _ hρq'_lt (hbelow _ hρq'_lt)).2 ⟨_, rfl⟩
            have hmul_div : ρ * (relKappa ρ (ρ * q'.1) / ρ) = relKappa ρ (ρ * q'.1) := by
              have h1 := div_add_rem ρ (relKappa ρ (ρ * q'.1))
              rwa [(rem_eq_zero_iff_dvd hρ.pos).2 hd_q', add_zero] at h1
            rw [hmul_div]
            exact le_ciSup (bddAbove_range_Iio ξ _) ⟨ρ * q'.1, hρq'_lt⟩
        exact ⟨_, hsup_eq⟩
    · -- `0 < rem ρ ξ < ρ`, so `¬ ρ ∣ ξ`
      have hndξ : ¬ ρ ∣ ξ := fun hd => hrpos.ne' ((rem_eq_zero_iff_dvd hρ.pos).2 hd)
      refine iff_of_false ?_ hndξ
      have hlt : ρ * (ξ / ρ) < ξ :=
        (lt_add_of_pos_right (ρ * (ξ / ρ)) hrpos).trans_eq hdiv
      have hq := hasRelKappa_of_lt hξ hlt
      have hbq := boundedReach_of_lt_hasRelKappa hξ hlt
      have hint := relKappa_cell_interior hρ hq hbq (rem ρ ξ) hrpos (rem_lt hρ.pos ξ)
      rw [hdiv] at hint
      rw [hint.2.1]
      exact hint.2.2.1

end CellAlignment

/-! ### 3. Divisible Hard-Wall Shift-Additivity -/

section DivisibleWallShift

theorem rel_min1_add_iff_of_dvd_wall {ρ d a : O} (hρ : 0 < ρ) (hd : ρ ∣ d)
    (hW : Wall (rel1 ρ) d) (ha : 0 < a) :
    Min1 (rel1 ρ) (d + a) ↔ Min1 (rel1 ρ) a := by
  have hres := relative_grid_restart hρ hd hW
  constructor
  · intro hM u hu hr
    exact hM (d + u) ((add_lt_add_iff_left d).2 hu) ((hres u a).1.2 hr)
  · intro hM u hu hr
    rcases le_or_gt u d with hud | hdu
    · exact hW u hud (d + a) (lt_add_of_pos_right d ha) hr
    · have hsub : d + (u - d) = u := Ordinal.add_sub_cancel_of_le hdu.le
      rw [← hsub] at hu hr
      exact hM (u - d) ((add_lt_add_iff_left d).1 hu) ((hres (u - d) a).1.1 hr)

theorem rel_isLh_add_iff_of_dvd_wall {ρ d a b : O} (hρ : 0 < ρ) (hd : ρ ∣ d)
    (hW : Wall (rel1 ρ) d) :
    IsLh (rel1 ρ) (d + a) (d + b) ↔ IsLh (rel1 ρ) a b := by
  have hres := relative_grid_restart hρ hd hW
  constructor
  · intro hL
    refine ⟨(hres a b).1.1 hL.1, fun y hy => (add_le_add_iff_left d).1 (hL.2 ((hres a y).1.2 hy))⟩
  · intro hL
    refine ⟨(hres a b).1.2 hL.1, fun y hy => ?_⟩
    have hdy : d ≤ y := le_self_add.trans (rel1_le hy)
    have hsub : d + (y - d) = y := Ordinal.add_sub_cancel_of_le hdy
    rw [← hsub] at hy ⊢
    exact (add_le_add_iff_left d).2 (hL.2 ((hres a (y - d)).1.1 hy))

theorem rel_boundedReach_add_iff_of_dvd_wall {ρ d a : O} (hρ : 0 < ρ) (hd : ρ ∣ d)
    (hW : Wall (rel1 ρ) d) :
    BoundedReach (rel1 ρ) (d + a) ↔ BoundedReach (rel1 ρ) a := by
  have hres := relative_grid_restart hρ hd hW
  constructor
  · rintro ⟨c, hc, hnc⟩
    have hdc : d ≤ c := le_self_add.trans hc.le
    have hsub : d + (c - d) = c := Ordinal.add_sub_cancel_of_le hdc
    rw [← hsub] at hc hnc
    exact ⟨c - d, (add_lt_add_iff_left d).1 hc, fun r => hnc ((hres a (c - d)).1.2 r)⟩
  · rintro ⟨c, hc, hnc⟩
    exact ⟨d + c, (add_lt_add_iff_left d).2 hc, fun r => hnc ((hres a c).1.1 r)⟩

/-- **Divisible hard-wall shift-additivity for `relKappa` and `relLh`**:
If `d = relLh ρ (relKappa ρ α)` satisfies `ρ ∣ d` and `Wall (rel1 ρ) d`, then for every `ξ > 0`:
`HasRelKappa ρ (α + ξ) ↔ HasRelKappa ρ ξ`, and when `HasRelKappa ρ ξ`:
`relKappa ρ (α + ξ) = d + relKappa ρ ξ` and (if bounded) `relLh ρ (relKappa ρ (α + ξ)) = d + relLh ρ (relKappa ρ ξ)`. -/
theorem relKappa_add_of_dvd_wall {ρ α : O} (hρ : 0 < ρ) (hα : HasRelKappa ρ α)
    (hbα : BoundedReach (rel1 ρ) (relKappa ρ α))
    (hd : ρ ∣ relLh ρ (relKappa ρ α)) :
    ∀ ξ, 0 < ξ →
      (HasRelKappa ρ (α + ξ) ↔ HasRelKappa ρ ξ) ∧
      (HasRelKappa ρ ξ → relKappa ρ (α + ξ) = relLh ρ (relKappa ρ α) + relKappa ρ ξ) := by
  set d := relLh ρ (relKappa ρ α)
  have hW : Wall (rel1 ρ) d := relLh_wall hρ (relKappa_min1 hα) hbα
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro hξ0
    rcases Ordinal.zero_or_succ_or_isSuccLimit ξ with rfl | ⟨η, rfl⟩ | hlim
    · exact (lt_irrefl 0 hξ0).elim
    · rw [Order.succ_eq_add_one] at hξ0 ⊢
      rcases eq_zero_or_pos η with rfl | hη0
      · -- `ξ = 1`
        rw [zero_add]
        have h1 : HasRelKappa ρ 1 := by
          have hb0 : BoundedReach (rel1 ρ) (relKappa ρ 0) := by
            rw [relKappa_zero]; exact (rel_isLh_zero hρ).boundedReach (rel1_laws hρ)
          simpa using hasRelKappa_succ hρ (hasRelKappa_zero ρ) hb0
        have hκ1 : relKappa ρ 1 = 1 := by
          have hb0 : BoundedReach (rel1 ρ) (relKappa ρ 0) := by
            rw [relKappa_zero]; exact (rel_isLh_zero hρ).boundedReach (rel1_laws hρ)
          have h := relKappa_succ hρ (hasRelKappa_zero ρ) hb0
          rwa [zero_add, relKappa_zero, relLh_zero hρ, zero_add] at h
        refine ⟨iff_of_true (hasRelKappa_succ hρ hα hbα) h1, fun _ => ?_⟩
        rw [relKappa_succ hρ hα hbα, hκ1]
      · -- `ξ = η + 1` with `0 < η`
        have ⟨hiff, heq⟩ := ih η (Order.lt_succ η) hη0
        have hiff_succ : HasRelKappa ρ (α + (η + 1)) ↔ HasRelKappa ρ (η + 1) := by
          constructor
          · intro h
            have hαη : HasRelKappa ρ (α + η) :=
              hasRelKappa_of_lt h (by rw [← add_assoc]; exact lt_add_one _)
            have hb_αη : BoundedReach (rel1 ρ) (relKappa ρ (α + η)) :=
              boundedReach_of_lt_hasRelKappa h (by rw [← add_assoc]; exact lt_add_one _)
            have hη : HasRelKappa ρ η := hiff.1 hαη
            rw [heq hη] at hb_αη
            exact hasRelKappa_succ hρ hη ((rel_boundedReach_add_iff_of_dvd_wall hρ hd hW).1 hb_αη)
          · intro h
            have hη : HasRelKappa ρ η := hasRelKappa_of_lt h (lt_add_one η)
            have hbη : BoundedReach (rel1 ρ) (relKappa ρ η) :=
              boundedReach_of_lt_hasRelKappa h (lt_add_one η)
            have hαη : HasRelKappa ρ (α + η) := hiff.2 hη
            have hb_αη : BoundedReach (rel1 ρ) (relKappa ρ (α + η)) := by
              rw [heq hη]; exact (rel_boundedReach_add_iff_of_dvd_wall hρ hd hW).2 hbη
            rw [← add_assoc]
            exact hasRelKappa_succ hρ hαη hb_αη
        refine ⟨hiff_succ, fun hη1 => ?_⟩
        have hη : HasRelKappa ρ η := hasRelKappa_of_lt hη1 (lt_add_one η)
        have hbη : BoundedReach (rel1 ρ) (relKappa ρ η) :=
          boundedReach_of_lt_hasRelKappa hη1 (lt_add_one η)
        have hαη : HasRelKappa ρ (α + η) := hiff.2 hη
        have hb_αη : BoundedReach (rel1 ρ) (relKappa ρ (α + η)) := by
          rw [heq hη]; exact (rel_boundedReach_add_iff_of_dvd_wall hρ hd hW).2 hbη
        have hlh_shift : relLh ρ (d + relKappa ρ η) = d + relLh ρ (relKappa ρ η) :=
          relLh_eq_of_isLh ((rel_isLh_add_iff_of_dvd_wall hρ hd hW).2 (relLh_spec hρ hbη))
        rw [← add_assoc, relKappa_succ hρ hαη hb_αη, heq hη, hlh_shift,
          relKappa_succ hρ hη hbη, add_assoc]
    · -- `ξ` is a limit ordinal
      have hlim_αξ : Order.IsSuccLimit (α + ξ) := isSuccLimit_add_right α hlim
      have hiff_lim : HasRelKappa ρ (α + ξ) ↔ HasRelKappa ρ ξ := by
        constructor
        · intro h
          refine hasRelKappa_limit hlim fun η hη => ?_
          rcases eq_zero_or_pos η with rfl | hη0
          · exact hasRelKappa_zero ρ
          · exact (ih η hη hη0).1.1 (hasRelKappa_of_lt h ((add_lt_add_iff_left α).2 hη))
        · intro h
          refine hasRelKappa_limit hlim_αξ fun γ hγ => ?_
          rcases le_or_gt γ α with h1 | h1
          · rcases h1.lt_or_eq with h2 | rfl
            · exact hasRelKappa_of_lt hα h2
            · exact hα
          · have hsub : α + (γ - α) = γ := Ordinal.add_sub_cancel_of_le h1.le
            have hpos : 0 < γ - α := by
              by_contra h0
              have h0' : γ - α = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
              rw [h0', add_zero] at hsub; exact h1.ne hsub
            have hlt : γ - α < ξ := by rw [← add_lt_add_iff_left α, hsub]; exact hγ
            rw [← hsub]
            exact (ih (γ - α) hlt hpos).1.2 (hasRelKappa_of_lt h hlt)
      refine ⟨hiff_lim, fun hξ => ?_⟩
      have hbelow_ξ : ∀ η < ξ, HasRelKappa ρ η := fun η hη => hasRelKappa_of_lt hξ hη
      have hbelow_αξ : ∀ γ < α + ξ, HasRelKappa ρ γ := fun γ hγ =>
        hasRelKappa_of_lt (hiff_lim.2 hξ) hγ
      rw [relKappa_limit hlim_αξ hbelow_αξ, relKappa_limit hlim hbelow_ξ]
      have hnorm : d + ⨆ η : Set.Iio ξ, relKappa ρ η.1 =
          ⨆ η : Set.Iio ξ, (d + relKappa ρ η.1) := by
        have hne : Nonempty (Set.Iio ξ) := ⟨⟨0, hξ0⟩⟩
        exact Ordinal.add_iSup _ _
      rw [hnorm]
      apply le_antisymm
      · refine Ordinal.iSup_le fun γ => ?_
        rcases le_or_gt γ.1 α with h1 | h1
        · exact (relKappa_mono hα h1).trans
            ((relKappa_le_relLh hρ hbα).trans
              (le_self_add.trans (le_ciSup (bddAbove_range_Iio ξ _) ⟨0, hξ0⟩)))
        · have hsub : α + (γ.1 - α) = γ.1 := Ordinal.add_sub_cancel_of_le h1.le
          have hpos : 0 < γ.1 - α := by
            by_contra h0
            have h0' : γ.1 - α = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
            rw [h0', add_zero] at hsub; exact h1.ne hsub
          have hlt : γ.1 - α < ξ := by rw [← add_lt_add_iff_left α, hsub]; exact γ.2
          rw [← hsub, (ih (γ.1 - α) hlt hpos).2 (hbelow_ξ _ hlt)]
          exact le_ciSup (bddAbove_range_Iio ξ _) ⟨γ.1 - α, hlt⟩
      · refine Ordinal.iSup_le fun η => ?_
        rcases eq_zero_or_pos η.1 with h0 | hη0
        · rw [h0, relKappa_zero, add_zero]
          have hα1 : α + 1 < α + ξ := (add_lt_add_iff_left α).2 (isSuccLimit_one_lt hlim)
          exact (le_of_lt (lt_add_one d)).trans_eq (relKappa_succ hρ hα hbα).symm |>.trans
            (le_ciSup (bddAbove_range_Iio (α + ξ) _) ⟨α + 1, hα1⟩)
        · rw [← (ih η.1 η.2 hη0).2 (hbelow_ξ η.1 η.2)]
          exact le_ciSup (bddAbove_range_Iio (α + ξ) _) ⟨α + η.1, (add_lt_add_iff_left α).2 η.2⟩

theorem relLh_add_of_dvd_wall {ρ α ξ : O} (hρ : 0 < ρ) (hα : HasRelKappa ρ α)
    (hbα : BoundedReach (rel1 ρ) (relKappa ρ α))
    (hd : ρ ∣ relLh ρ (relKappa ρ α)) (hξ0 : 0 < ξ) (hξ : HasRelKappa ρ ξ)
    (hbξ : BoundedReach (rel1 ρ) (relKappa ρ ξ)) :
    relLh ρ (relKappa ρ (α + ξ)) = relLh ρ (relKappa ρ α) + relLh ρ (relKappa ρ ξ) := by
  have hW : Wall (rel1 ρ) (relLh ρ (relKappa ρ α)) := relLh_wall hρ (relKappa_min1 hα) hbα
  rw [(relKappa_add_of_dvd_wall hρ hα hbα hd ξ hξ0).2 hξ]
  exact relLh_eq_of_isLh ((rel_isLh_add_iff_of_dvd_wall hρ hd hW).2 (relLh_spec hρ hbξ))

/-- **Reduction of `ρ * (q₀ + ω^β)` to `ρ * ω^β`** (`AddIndec ρ`, `0 < β`):
Since `d₀ = relKappa ρ (ρ * (q₀ + 1))` is a divisible hard wall and `(q₀ + 1) + ω^β = q₀ + ω^β`,
the component at `ρ * (q₀ + ω^β)` is an exact translate of the component at `ρ * ω^β` by `d₀`,
hence has the exact same length `relLh - relKappa`. -/
theorem relKappa_mul_add_opow_shift {ρ q₀ β : O} (hρ : AddIndec ρ) (hβ0 : 0 < β)
    (hq₀ : HasRelKappa ρ (ρ * q₀)) (hbq₀ : BoundedReach (rel1 ρ) (relKappa ρ (ρ * q₀))) :
    (HasRelKappa ρ (ρ * (q₀ + (ω : O) ^ β)) ↔ HasRelKappa ρ (ρ * (ω : O) ^ β)) ∧
    (HasRelKappa ρ (ρ * (ω : O) ^ β) →
      relKappa ρ (ρ * (q₀ + (ω : O) ^ β)) =
        relKappa ρ (ρ * (q₀ + 1)) + relKappa ρ (ρ * (ω : O) ^ β)) := by
  have hend := relKappa_cell_endpoint hρ hq₀ hbq₀
  have h1eq : ρ * q₀ + ρ = ρ * (q₀ + 1) := by rw [mul_add, mul_one]
  rw [h1eq] at hend
  have hα := hend.1
  have hLhd : relLh ρ (relKappa ρ (ρ * (q₀ + 1))) = relKappa ρ (ρ * (q₀ + 1)) := by
    rw [hend.2.1]; exact relLh_eq_of_isLh hend.2.2.2.1
  have hbα : BoundedReach (rel1 ρ) (relKappa ρ (ρ * (q₀ + 1))) := by
    rw [hend.2.1]; exact hend.2.2.2.1.boundedReach (rel1_laws hρ.pos)
  have hd : ρ ∣ relLh ρ (relKappa ρ (ρ * (q₀ + 1))) := by
    rw [hLhd, hend.2.1]; exact hend.2.2.1
  have h1_lt : (1 : O) < (ω : O) ^ β := by
    calc (1 : O) = (ω : O) ^ (0 : O) := (Ordinal.opow_zero _).symm
      _ < (ω : O) ^ β := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hβ0
  have hadd_eq : (1 : O) + (ω : O) ^ β = (ω : O) ^ β :=
    (Ordinal.isPrincipal_add_omega0_opow β).add_eq_right h1_lt
  have hidx_eq : ρ * (q₀ + (ω : O) ^ β) = ρ * (q₀ + 1) + ρ * (ω : O) ^ β := by
    rw [← mul_add, add_assoc, hadd_eq]
  have hpos : 0 < ρ * (ω : O) ^ β := mul_pos hρ.pos (Ordinal.opow_pos β Ordinal.omega0_pos)
  have hsh := relKappa_add_of_dvd_wall hρ.pos hα hbα hd (ρ * (ω : O) ^ β) hpos
  rw [hLhd] at hsh
  rwa [hidx_eq]

theorem relLh_mul_add_opow_shift {ρ q₀ β : O} (hρ : AddIndec ρ) (hβ0 : 0 < β)
    (hq₀ : HasRelKappa ρ (ρ * q₀)) (hbq₀ : BoundedReach (rel1 ρ) (relKappa ρ (ρ * q₀)))
    (hpow : HasRelKappa ρ (ρ * (ω : O) ^ β))
    (hbpow : BoundedReach (rel1 ρ) (relKappa ρ (ρ * (ω : O) ^ β))) :
    relLh ρ (relKappa ρ (ρ * (q₀ + (ω : O) ^ β))) =
      relKappa ρ (ρ * (q₀ + 1)) + relLh ρ (relKappa ρ (ρ * (ω : O) ^ β)) ∧
    relLh ρ (relKappa ρ (ρ * (q₀ + (ω : O) ^ β))) - relKappa ρ (ρ * (q₀ + (ω : O) ^ β)) =
      relLh ρ (relKappa ρ (ρ * (ω : O) ^ β)) - relKappa ρ (ρ * (ω : O) ^ β) := by
  have hend := relKappa_cell_endpoint hρ hq₀ hbq₀
  have h1eq : ρ * q₀ + ρ = ρ * (q₀ + 1) := by rw [mul_add, mul_one]
  rw [h1eq] at hend
  have hα := hend.1
  have hLhd : relLh ρ (relKappa ρ (ρ * (q₀ + 1))) = relKappa ρ (ρ * (q₀ + 1)) := by
    rw [hend.2.1]; exact relLh_eq_of_isLh hend.2.2.2.1
  have hbα : BoundedReach (rel1 ρ) (relKappa ρ (ρ * (q₀ + 1))) := by
    rw [hend.2.1]; exact hend.2.2.2.1.boundedReach (rel1_laws hρ.pos)
  have hd : ρ ∣ relLh ρ (relKappa ρ (ρ * (q₀ + 1))) := by
    rw [hLhd, hend.2.1]; exact hend.2.2.1
  have h1_lt : (1 : O) < (ω : O) ^ β := by
    calc (1 : O) = (ω : O) ^ (0 : O) := (Ordinal.opow_zero _).symm
      _ < (ω : O) ^ β := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hβ0
  have hadd_eq : (1 : O) + (ω : O) ^ β = (ω : O) ^ β :=
    (Ordinal.isPrincipal_add_omega0_opow β).add_eq_right h1_lt
  have hidx_eq : ρ * (q₀ + (ω : O) ^ β) = ρ * (q₀ + 1) + ρ * (ω : O) ^ β := by
    rw [← mul_add, add_assoc, hadd_eq]
  have hpos : 0 < ρ * (ω : O) ^ β := mul_pos hρ.pos (Ordinal.opow_pos β Ordinal.omega0_pos)
  have hκ_eq := (relKappa_mul_add_opow_shift hρ hβ0 hq₀ hbq₀).2 hpow
  have hLh_eq : relLh ρ (relKappa ρ (ρ * (q₀ + (ω : O) ^ β))) =
      relKappa ρ (ρ * (q₀ + 1)) + relLh ρ (relKappa ρ (ρ * (ω : O) ^ β)) := by
    rw [hidx_eq, relLh_add_of_dvd_wall hρ.pos hα hbα hd hpos hpow hbpow, hLhd]
  refine ⟨hLh_eq, ?_⟩
  have hsub_pow : relKappa ρ (ρ * (ω : O) ^ β) +
      (relLh ρ (relKappa ρ (ρ * (ω : O) ^ β)) - relKappa ρ (ρ * (ω : O) ^ β)) =
      relLh ρ (relKappa ρ (ρ * (ω : O) ^ β)) :=
    Ordinal.add_sub_cancel_of_le (relKappa_le_relLh hρ.pos hbpow)
  rw [hLh_eq, hκ_eq, ← hsub_pow, ← add_assoc, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel]

end DivisibleWallShift

/-! ### 4. Finite `R_ρ`-Witnessing (`RelWitnessed`) & Reflection Lemma -/

section WitnessingAndReflection

/-- `RelWitnessed ρ w` holds when a finite `ρ`-closed set `S` with maximum `w` forces
`w ≤ g w` under every `R_ρ`-covering `g` of `S`. -/
def RelWitnessed (ρ w : O) : Prop :=
  ∃ S : Finset O, IsRhoClosed ρ (↑S : Set O) ∧ w ∈ S ∧ (∀ s ∈ S, s ≤ w) ∧
    ∀ g : O → O, IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S : Set O) g → w ≤ g w

theorem relWitnessed_zero {ρ : O} (hρ : 0 < ρ) : RelWitnessed ρ 0 := by
  refine ⟨{0}, ?_, by simp, by simp, fun _ _ => zero_le⟩
  refine (lemma_2_2_3_f0 hρ).2 fun x hx => ?_
  have hx0 : x = 0 := by simpa using hx
  subst hx0
  simp [fOp_zero]

/-- Adding a remainder `r < ρ` to a `RelWitnessed` point `e` preserves `RelWitnessed`
(for `AddIndec ρ`). -/
theorem relWitnessed_add_rem {ρ e r : O} (hρ : AddIndec ρ) (he : RelWitnessed ρ e)
    (_hr0 : 0 < r) (hr : r < ρ) : RelWitnessed ρ (e + r) := by
  obtain ⟨S, hScl, heS, hSmax, hSwit⟩ := he
  let S' : Finset O := insert (e + r) S
  have hm_lt : rem ρ e < ρ := rem_lt hρ.pos e
  have hmr_lt : rem ρ e + r < ρ := hρ.2 (rem ρ e) r hm_lt hr
  have hf0_er : fOp ρ 0 (e + r) = fOp ρ 0 e := by
    have heq : e + r = ρ * (e / ρ) + (rem ρ e + r) := by rw [← add_assoc, div_add_rem]
    have hdiv_eq : (e + r) / ρ = e / ρ := (div_rem_unique hmr_lt heq).1.symm
    rw [fOp_zero, fOp_zero, hdiv_eq]
  have hS'cl : IsRhoClosed ρ (↑S' : Set O) := by
    refine (lemma_2_2_3_f0 hρ.pos).2 fun x hx => ?_
    rcases Finset.mem_insert.1 hx with rfl | hxS
    · rw [hf0_er]
      exact Finset.mem_insert_of_mem ((lemma_2_2_3_f0 hρ.pos).1 hScl e heS)
    · exact Finset.mem_insert_of_mem ((lemma_2_2_3_f0 hρ.pos).1 hScl x hxS)
  refine ⟨S', hS'cl, Finset.mem_insert_self _ _, fun s hs => ?_, fun g hg => ?_⟩
  · rcases Finset.mem_insert.1 hs with rfl | hsS
    · exact le_rfl
    · exact (hSmax s hsS).trans le_self_add
  · have hgS : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S : Set O) g :=
      ⟨hScl, ⟨hg.2.1.1.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)),
        fun a ha b hb i hi => hg.2.1.2 a (Finset.mem_insert_of_mem ha) b
          (Finset.mem_insert_of_mem hb) i hi⟩,
        fun a ha b hb => hg.2.2 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)⟩
    have hge : e ≤ g e := hSwit g hgS
    set σ := ρ * (e / ρ)
    have hσ_dvd : ρ ∣ σ := ⟨e / ρ, rfl⟩
    have hσ_eq_e : σ + rem ρ e = e := div_add_rem ρ e
    have hσ_eq_er : σ + (rem ρ e + r) = e + r := by rw [← add_assoc, hσ_eq_e]
    have hmem_e : σ + rem ρ e ∈ (↑S' : Set O) := by
      rw [hσ_eq_e]; exact Finset.mem_insert_of_mem heS
    have hmem_er : σ + (rem ρ e + r) ∈ (↑S' : Set O) := by
      rw [hσ_eq_er]; exact Finset.mem_insert_self _ _
    have hge_eq := (lemma_2_4_1_imp_2 hρ.pos hS'cl hg.2.1 σ (rem ρ e) hσ_dvd hm_lt hmem_e).1
    have hger_eq := (lemma_2_4_1_imp_2 hρ.pos hS'cl hg.2.1 σ (rem ρ e + r) hσ_dvd hmr_lt hmem_er).1
    rw [hσ_eq_e] at hge_eq
    rw [hσ_eq_er] at hger_eq
    have hσ_le : σ ≤ g σ := by
      by_contra hlt
      have hlt' : g σ < σ := lt_of_not_ge hlt
      -- Since `ρ ∣ g σ` and `ρ ∣ σ`, `g σ / ρ < e / ρ`, so `g σ + rem ρ e < σ ≤ e`
      have hd_gσ := (lemma_2_4_1_imp_2 hρ.pos hS'cl hg.2.1 σ (rem ρ e) hσ_dvd hm_lt hmem_e).2
      obtain ⟨k, hk⟩ := hd_gσ
      have hk_lt : k < e / ρ := (mul_lt_mul_iff_right₀ hρ.pos).1 (hk ▸ hlt')
      have hbad : g e < σ := by
        rw [hge_eq, hk]
        calc ρ * k + rem ρ e < ρ * k + ρ := (add_lt_add_iff_left _).2 hm_lt
          _ = ρ * (k + 1) := by rw [mul_add, mul_one]
          _ ≤ ρ * (e / ρ) := mul_le_mul_right (Order.add_one_le_of_lt hk_lt) ρ
      exact (hbad.trans_le (by rw [← hσ_eq_e]; exact le_self_add)).not_ge hge
    calc e + r = σ + (rem ρ e + r) := hσ_eq_er.symm
      _ ≤ g σ + (rem ρ e + r) := add_le_add_left hσ_le _
      _ = g (e + r) := hger_eq.symm

/-- Adding `ρ` to a `RelWitnessed` point `e` preserves `RelWitnessed` (for `AddIndec ρ`). -/
theorem relWitnessed_add_rho {ρ e : O} (hρ : AddIndec ρ) (he : RelWitnessed ρ e) :
    RelWitnessed ρ (e + ρ) := by
  obtain ⟨S, hScl, heS, hSmax, hSwit⟩ := he
  let S' : Finset O := insert (e + ρ) S
  have he_eq : e + ρ = ρ * (e / ρ + 1) := add_rho_eq_mul_succ hρ
  have hdvd : ρ ∣ (e + ρ) := ⟨e / ρ + 1, he_eq⟩
  have hS'cl : IsRhoClosed ρ (↑S' : Set O) := by
    refine (lemma_2_2_3_f0 hρ.pos).2 fun x hx => ?_
    rcases Finset.mem_insert.1 hx with rfl | hxS
    · rw [(fOp_zero_eq_self_iff_dvd hρ.pos).2 hdvd]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((lemma_2_2_3_f0 hρ.pos).1 hScl x hxS)
  refine ⟨S', hS'cl, Finset.mem_insert_self _ _, fun s hs => ?_, fun g hg => ?_⟩
  · rcases Finset.mem_insert.1 hs with rfl | hsS
    · exact le_rfl
    · exact (hSmax s hsS).trans le_self_add
  · have hgS : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S : Set O) g :=
      ⟨hScl, ⟨hg.2.1.1.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)),
        fun a ha b hb i hi => hg.2.1.2 a (Finset.mem_insert_of_mem ha) b
          (Finset.mem_insert_of_mem hb) i hi⟩,
        fun a ha b hb => hg.2.2 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)⟩
    have hge : e ≤ g e := hSwit g hgS
    have hlt : g e < g (e + ρ) :=
      hg.2.1.1 (Finset.mem_insert_of_mem heS) (Finset.mem_insert_self _ _)
        (lt_add_of_pos_right e hρ.pos)
    have he_lt : e < g (e + ρ) := hge.trans_lt hlt
    have hd_g : ρ ∣ g (e + ρ) :=
      (lemma_2_4_1_imp_2 hρ.pos hS'cl hg.2.1 (e + ρ) 0 hdvd hρ.pos
        (by rw [add_zero]; exact Finset.mem_insert_self _ _)).2
    obtain ⟨k, hk⟩ := hd_g
    have hdiv_lt : e / ρ < k := (Ordinal.lt_mul_iff_div_lt hρ.ne_zero).1 (hk ▸ he_lt)
    rw [hk, he_eq]
    exact mul_le_mul_right (Order.add_one_le_of_lt hdiv_lt) ρ

/-- **Core shifting helper**: if `f` is an `R_ρ`-covering of `insert κ (S.image (κ + ·))`
with `Min1 (rel1 ρ) κ`, `ρ ∣ κ`, `rel1 ρ κ (κ + s)` for all `s ∈ S`, and `κ' = root (rel1 ρ) (f κ)`,
then `g s := f (κ + s) - κ'` is an `R_ρ`-covering of `S`, `ρ ∣ κ'`, and `κ' + g s = f (κ + s)`. -/
theorem shift_covering_of_min1 {ρ κ : O} (hρ : 0 < ρ) (hMin : Min1 (rel1 ρ) κ) (hDvd : ρ ∣ κ)
    {S : Finset O} (hScl : IsRhoClosed ρ (↑S : Set O))
    (hreachS : ∀ s ∈ S, rel1 ρ κ (κ + s))
    {f : O → O} (hf : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑(insert κ (S.image (fun s => κ + s))) : Set O) f) :
    let κ' := root (rel1 ρ) (f κ)
    Min1 (rel1 ρ) κ' ∧ ρ ∣ κ' ∧
    (∀ s ∈ S, rel1 ρ κ' (f (κ + s)) ∧ κ' + (f (κ + s) - κ') = f (κ + s)) ∧
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S : Set O) (fun s => f (κ + s) - κ') := by
  intro κ'
  let Y : Finset O := insert κ (S.image (fun s => κ + s))
  have hYcl : IsRhoClosed ρ (↑Y : Set O) := hf.1
  have hMin' : Min1 (rel1 ρ) κ' := root_min (rel1_laws hρ) (f κ)
  have hr_root : rel1 ρ κ' (f κ) := root_mem (rel1_laws hρ) (f κ)
  have hκ'_le_fκ : κ' ≤ f κ := rel1_le hr_root
  have hDvd_fκ : ρ ∣ f κ :=
    (lemma_2_4_1_imp_2 hρ hYcl hf.2.1 κ 0 hDvd hρ
      (by rw [add_zero]; exact Finset.mem_insert_self _ _)).2
  have hDvd' : ρ ∣ κ' := by
    rcases hκ'_le_fκ.eq_or_lt with heq | hlt
    · exact heq ▸ hDvd_fκ
    · exact proper_rel1_dvd hρ hlt hr_root
  have hmemY : ∀ s ∈ S, κ + s ∈ (↑Y : Set O) := fun s hs =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs)
  have hκ'_reach : ∀ s ∈ S, rel1 ρ κ' (f (κ + s)) := fun s hs =>
    (rel1_laws hρ).trans hr_root
      ((hf.2.2 κ (Finset.mem_insert_self _ _) (κ + s) (hmemY s hs)).1 (hreachS s hs))
  have hadd_cancel : ∀ s ∈ S, κ' + (f (κ + s) - κ') = f (κ + s) := fun s hs =>
    Ordinal.add_sub_cancel_of_le (rel1_le (hκ'_reach s hs))
  refine ⟨hMin', hDvd', fun s hs => ⟨hκ'_reach s hs, hadd_cancel s hs⟩, ?_⟩
  let g : O → O := fun s => f (κ + s) - κ'
  have hmono : StrictMonoOn g (↑S : Set O) := by
    intro a ha b hb hab
    apply (add_lt_add_iff_left κ').1
    rw [hadd_cancel a ha, hadd_cancel b hb]
    exact hf.2.1.1 (hmemY a ha) (hmemY b hb) ((add_lt_add_iff_left κ).2 hab)
  have hfOp : ∀ a ∈ (↑S : Set O), ∀ b ∈ (↑S : Set O), ∀ i < ρ,
      fOp ρ i a = b ↔ fOp ρ i (g a) = g b := by
    intro a ha b hb i hi
    have h1 : fOp ρ i a = b ↔ fOp ρ i (κ + a) = κ + b := by
      rw [relative_fOp_shift_grid hρ hDvd, add_right_inj]
    have h2 : fOp ρ i (κ + a) = κ + b ↔ fOp ρ i (f (κ + a)) = f (κ + b) :=
      hf.2.1.2 (κ + a) (hmemY a ha) (κ + b) (hmemY b hb) i hi
    have h3 : fOp ρ i (f (κ + a)) = f (κ + b) ↔ fOp ρ i (g a) = g b := by
      rw [← hadd_cancel a ha, ← hadd_cancel b hb, relative_fOp_shift_grid hρ hDvd', add_right_inj]
    exact h1.trans (h2.trans h3)
  refine ⟨hScl, ⟨hmono, hfOp⟩, fun a ha b hb => ?_⟩
  rcases eq_zero_or_pos a with rfl | ha0
  · refine ⟨fun r1 => ?_, fun r2 => ?_⟩
    · have hb0 : b = 0 := by
        by_contra hne
        exact rel_wall_zero hρ 0 le_rfl b (pos_iff_ne_zero.2 hne) r1
      subst hb0; exact rel1_refl ρ _
    · have hb0 : b = 0 := by
        by_contra hne
        exact rel_wall_zero hρ 0 le_rfl b (pos_iff_ne_zero.2 hne) (rel2_le_rel1 r2)
      subst hb0; exact rel2_refl ρ _
  · have hga0 : 0 < g a := by
      apply (add_lt_add_iff_left κ').1
      rw [add_zero, hadd_cancel a ha]
      exact hκ'_le_fκ.trans_lt
        (hf.2.1.1 (Finset.mem_insert_self _ _) (hmemY a ha) (lt_add_of_pos_right κ ha0))
    have hsh1 := min1_shift hρ hDvd hMin b a ha0
    have hsh2 := min1_shift hρ hDvd' hMin' (g b) (g a) hga0
    have hf_rel := hf.2.2 (κ + a) (hmemY a ha) (κ + b) (hmemY b hb)
    rw [← hadd_cancel a ha, ← hadd_cancel b hb] at hf_rel
    exact ⟨fun r1 => hsh2.1.1 (hf_rel.1 (hsh1.1.2 r1)),
      fun r2 => hsh2.2.1 (hf_rel.2 (hsh1.2.2 r2))⟩

/-- Helper: `insert κ (S.image (κ + ·))` is `ρ`-closed when `ρ ∣ κ` and `S` is `ρ`-closed. -/
private theorem isRhoClosed_insert_image_add {ρ κ : O} (hρ : 0 < ρ) (hDvd : ρ ∣ κ)
    {S : Finset O} (hScl : IsRhoClosed ρ (↑S : Set O)) :
    IsRhoClosed ρ (↑(insert κ (S.image (fun s => κ + s))) : Set O) := by
  refine (lemma_2_2_3_f0 hρ).2 fun x hx => ?_
  rcases Finset.mem_insert.1 hx with rfl | hx_im
  · rw [(fOp_zero_eq_self_iff_dvd hρ).2 hDvd]
    exact Finset.mem_insert_self _ _
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx_im
    rw [relative_fOp_shift_grid hρ hDvd]
    exact Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ ((lemma_2_2_3_f0 hρ).1 hScl s hs))

/-- **Reflection Lemma (`exists_smaller_component_ge_of_relWitnessed`)**:
If `Min1 (rel1 ρ) κ`, `ρ ∣ κ`, `0 < w`, `RelWitnessed ρ w`, and `rel1 ρ κ (κ + w + 1)`,
then there exists `κ' < κ` with `Min1 (rel1 ρ) κ'`, `ρ ∣ κ'`, `0 < κ'`, and
`∃ y, rel1 ρ κ' y ∧ κ' + w ≤ y`. -/
theorem exists_smaller_component_ge_of_relWitnessed {ρ κ w : O} (hρ : 0 < ρ)
    (hMin : Min1 (rel1 ρ) κ) (hDvd : ρ ∣ κ) (hw0 : 0 < w)
    (hWit : RelWitnessed ρ w) (hReach : rel1 ρ κ (κ + w + 1)) :
    ∃ κ' < κ, Min1 (rel1 ρ) κ' ∧ ρ ∣ κ' ∧ 0 < κ' ∧ ∃ y, rel1 ρ κ' y ∧ κ' + w ≤ y := by
  obtain ⟨S, hScl, hwS, hSmax, hSwit⟩ := hWit
  let Y : Finset O := insert κ (S.image (fun s => κ + s))
  have hYcl : IsRhoClosed ρ (↑((∅ : Finset O) ∪ Y) : Set O) := by
    rw [Finset.empty_union]; exact isRhoClosed_insert_image_add hρ hDvd hScl
  have hY_in : ∀ y ∈ Y, κ ≤ y ∧ y < κ + w + 1 := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy_im
    · exact ⟨le_rfl, le_self_add.trans_lt (lt_add_one _)⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy_im
      exact ⟨le_self_add, ((add_le_add_iff_left κ).2 (hSmax s hs)).trans_lt (lt_add_one _)⟩
  obtain ⟨f, ⟨hf, _⟩, _, hf_lt, _⟩ := (rel1_spec.1 hReach).2 ∅ Y (by simp) hY_in hYcl
  rw [Finset.empty_union] at hf
  have hreachS : ∀ s ∈ S, rel1 ρ κ (κ + s) := fun s hs =>
    rel1_between le_self_add
      (((add_le_add_iff_left κ).2 (hSmax s hs)).trans (lt_add_one _).le) hReach
  obtain ⟨hMin', hDvd', hreach', hgc⟩ := shift_covering_of_min1 hρ hMin hDvd hScl hreachS hf
  set κ' := root (rel1 ρ) (f κ)
  have hκ'_lt : κ' < κ :=
    (root_le (rel1_laws hρ) (f κ)).trans_lt (hf_lt κ (Finset.mem_insert_self _ _))
  have hw_le : w ≤ f (κ + w) - κ' := hSwit (fun s => f (κ + s) - κ') hgc
  have hκ'w_le : κ' + w ≤ f (κ + w) := by
    calc κ' + w ≤ κ' + (f (κ + w) - κ') := (add_le_add_iff_left κ').2 hw_le
      _ = f (κ + w) := (hreach' w hwS).2
  have hκ'_pos : 0 < κ' := by
    by_contra h0
    have h0' : κ' = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    rw [h0', zero_add] at hκ'w_le
    exact rel_wall_zero hρ 0 le_rfl (f (κ + w)) (hw0.trans_le hκ'w_le)
      (h0' ▸ (hreach' w hwS).1)
  exact ⟨κ', hκ'_lt, hMin', hDvd', hκ'_pos, f (κ + w), (hreach' w hwS).1, hκ'w_le⟩

end WitnessingAndReflection

/-! ### 5. Direct Component-Length Strict Monotonicity & Unconditional Lower Bound -/

section DirectLowerBound

/-- **Direct reach at `ρ * ω^{β₂}`**:
If `AddIndec ρ`, `β₁ < β₂`, and `HasRelKappa ρ (ρ * ω^{β₂})`, then `relKappa ρ (ρ * ω^{β₂})`
reaches strictly past `relKappa ρ (ρ * ω^{β₂}) + (relLh ρ (relKappa ρ (ρ * ω^{β₁})) - relKappa ρ (ρ * ω^{β₁}))`.
This proof is completely elementary and unconditional (uses only Link 1 `min1_shift` and
`relative_grid_restart`, with no witnessing hypothesis). -/
theorem rel1_opow_reach_succ_of_lt {ρ β₁ β₂ : O} (hρ : AddIndec ρ)
    (hβ : β₁ < β₂) (hα₂ : HasRelKappa ρ (ρ * (ω : O) ^ β₂)) :
    rel1 ρ (relKappa ρ (ρ * (ω : O) ^ β₂))
      (relKappa ρ (ρ * (ω : O) ^ β₂) +
        (relLh ρ (relKappa ρ (ρ * (ω : O) ^ β₁)) - relKappa ρ (ρ * (ω : O) ^ β₁)) + 1) := by
  have hpow_lt : (ω : O) ^ β₁ < (ω : O) ^ β₂ :=
    (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hβ
  have hα_lt : ρ * (ω : O) ^ β₁ < ρ * (ω : O) ^ β₂ :=
    (mul_lt_mul_iff_right₀ hρ.pos).2 hpow_lt
  have hα₁ : HasRelKappa ρ (ρ * (ω : O) ^ β₁) := hasRelKappa_of_lt hα₂ hα_lt
  have hbα₁ : BoundedReach (rel1 ρ) (relKappa ρ (ρ * (ω : O) ^ β₁)) :=
    boundedReach_of_lt_hasRelKappa hα₂ hα_lt
  set κ₂ := relKappa ρ (ρ * (ω : O) ^ β₂)
  set L₁ := relLh ρ (relKappa ρ (ρ * (ω : O) ^ β₁)) - relKappa ρ (ρ * (ω : O) ^ β₁)
  have hMin₂ : Min1 (rel1 ρ) κ₂ := relKappa_min1 hα₂
  have hDvd₂ : ρ ∣ κ₂ := (relKappa_dvd_iff hρ _ hα₂).2 ⟨_, rfl⟩
  have hβ₂_pos : 0 < β₂ := zero_le.trans_lt hβ
  have hlim_pow : Order.IsSuccLimit ((ω : O) ^ β₂) :=
    Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hβ₂_pos.ne'
  have hlim_α₂ : Order.IsSuccLimit (ρ * (ω : O) ^ β₂) :=
    isSuccLimit_mul_right hρ.pos hlim_pow
  refine rel1_spec.2 ⟨le_self_add.trans le_self_add, fun X Y hX hY hXYcl => ?_⟩
  -- Find `q₀ < ω^{β₂}` with every `x ∈ X` strictly below `relKappa ρ (ρ * q₀)`.
  have hq₀_ex : ∃ q₀ < (ω : O) ^ β₂, ∀ x ∈ X, x < relKappa ρ (ρ * q₀) := by
    by_cases hne : X.Nonempty
    · let m := X.max' hne
      have hm : m < relKappa ρ (ρ * (ω : O) ^ β₂) := hX m (Finset.max'_mem X hne)
      rw [relKappa_limit hlim_α₂ (fun η hη => hasRelKappa_of_lt hα₂ hη)] at hm
      obtain ⟨⟨η, hη⟩, hmη⟩ := Ordinal.lt_iSup_iff.1 hm
      have hdiv : η / ρ < (ω : O) ^ β₂ := (Ordinal.lt_mul_iff_div_lt hρ.ne_zero).1 hη
      have hq₀ : η / ρ + 1 < (ω : O) ^ β₂ := by
        simpa [Order.succ_eq_add_one] using hlim_pow.succ_lt hdiv
      have hη_le : η ≤ ρ * (η / ρ + 1) :=
        ((Ordinal.lt_mul_iff_div_lt hρ.ne_zero).2 (lt_add_one _)).le
      have hρq₀_lt : ρ * (η / ρ + 1) < ρ * (ω : O) ^ β₂ :=
        (mul_lt_mul_iff_right₀ hρ.pos).2 hq₀
      refine ⟨η / ρ + 1, hq₀, fun x hx => ?_⟩
      exact ((Finset.le_max' X x hx).trans_lt hmη).trans_le
        (relKappa_mono (hasRelKappa_of_lt hα₂ hρq₀_lt) hη_le)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, Ordinal.opow_pos β₂ Ordinal.omega0_pos, by simp [hne]⟩
  obtain ⟨q₀, hq₀_lt, hX_lt⟩ := hq₀_ex
  have hρq₀_lt : ρ * q₀ < ρ * (ω : O) ^ β₂ := (mul_lt_mul_iff_right₀ hρ.pos).2 hq₀_lt
  have hq₀ : HasRelKappa ρ (ρ * q₀) := hasRelKappa_of_lt hα₂ hρq₀_lt
  have hbq₀ : BoundedReach (rel1 ρ) (relKappa ρ (ρ * q₀)) :=
    boundedReach_of_lt_hasRelKappa hα₂ hρq₀_lt
  have hend := relKappa_cell_endpoint hρ hq₀ hbq₀
  have h1eq : ρ * q₀ + ρ = ρ * (q₀ + 1) := by rw [mul_add, mul_one]
  rw [h1eq] at hend
  set d₀ := relKappa ρ (ρ * (q₀ + 1))
  have hd₀_dvd : ρ ∣ d₀ := by rw [hend.2.1]; exact hend.2.2.1
  have hd₀_wall : Wall (rel1 ρ) d₀ := by rw [hend.2.1]; exact hend.2.2.2.2
  have hX_lt_d₀ : ∀ x ∈ X, x < d₀ := fun x hx =>
    (hX_lt x hx).trans (relKappa_strictMono hend.1
      ((mul_lt_mul_iff_right₀ hρ.pos).2 (lt_add_one q₀)))
  -- Place `κ' = d₀ + relKappa ρ (ρ * ω^{β₁}) = relKappa ρ (ρ * (q₀ + 1 + ω^{β₁}))` below `κ₂`.
  have hq₁_lt : (q₀ + 1) + (ω : O) ^ β₁ < (ω : O) ^ β₂ := by
    have hq₀1 : q₀ + 1 < (ω : O) ^ β₂ := by
      simpa [Order.succ_eq_add_one] using hlim_pow.succ_lt hq₀_lt
    exact Ordinal.isPrincipal_add_omega0_opow β₂ hq₀1 hpow_lt
  have hρq₁_lt : ρ * ((q₀ + 1) + (ω : O) ^ β₁) < ρ * (ω : O) ^ β₂ :=
    (mul_lt_mul_iff_right₀ hρ.pos).2 hq₁_lt
  have hLhd₀ : relLh ρ d₀ = d₀ := by rw [hend.2.1]; exact relLh_eq_of_isLh hend.2.2.2.1
  have hbd₀ : BoundedReach (rel1 ρ) d₀ := by
    rw [hend.2.1]; exact hend.2.2.2.1.boundedReach (rel1_laws hρ.pos)
  have hα₁_pos : 0 < ρ * (ω : O) ^ β₁ :=
    mul_pos hρ.pos (Ordinal.opow_pos β₁ Ordinal.omega0_pos)
  have hidx_eq : ρ * ((q₀ + 1) + (ω : O) ^ β₁) = ρ * (q₀ + 1) + ρ * (ω : O) ^ β₁ :=
    mul_add ρ (q₀ + 1) ((ω : O) ^ β₁)
  set κ' := relKappa ρ (ρ * ((q₀ + 1) + (ω : O) ^ β₁))
  have hκ'_eq : κ' = d₀ + relKappa ρ (ρ * (ω : O) ^ β₁) := by
    have h := (relKappa_add_of_dvd_wall hρ.pos hend.1 hbd₀ (hLhd₀.symm ▸ hd₀_dvd)
      (ρ * (ω : O) ^ β₁) hα₁_pos).2 hα₁
    rwa [hLhd₀, ← hidx_eq] at h
  have hLh'_eq : relLh ρ κ' = κ' + L₁ := by
    have h := relLh_add_of_dvd_wall hρ.pos hend.1 hbd₀ (hLhd₀.symm ▸ hd₀_dvd)
      hα₁_pos hα₁ hbα₁
    rw [hLhd₀, ← hidx_eq] at h
    rw [h, hκ'_eq, add_assoc, Ordinal.add_sub_cancel_of_le (relKappa_le_relLh hρ.pos hbα₁)]
  have hMin' : Min1 (rel1 ρ) κ' := relKappa_min1 (hasRelKappa_of_lt hα₂ hρq₁_lt)
  have hDvd' : ρ ∣ κ' := (relKappa_dvd_iff hρ _ (hasRelKappa_of_lt hα₂ hρq₁_lt)).2 ⟨_, rfl⟩
  have hb' : BoundedReach (rel1 ρ) κ' := boundedReach_of_lt_hasRelKappa hα₂ hρq₁_lt
  have hLh'_lt_κ₂ : relLh ρ κ' < κ₂ := relLh_lt_relKappa_of_lt hρ.pos hα₂ hρq₁_lt
  have hd₀_le_κ' : d₀ ≤ κ' := by rw [hκ'_eq]; exact le_self_add
  -- Define `f(z) = if z < κ₂ then z else κ' + (z - κ₂)`.
  let f : O → O := fun z => if z < κ₂ then z else κ' + (z - κ₂)
  have hfX : ∀ x ∈ X, f x = x := fun x hx => if_pos (hX x hx)
  have hfY : ∀ y ∈ Y, f y = κ' + (y - κ₂) := fun y hy => if_neg (hY y hy).1.not_gt
  have hy_sub_le : ∀ y ∈ Y, y - κ₂ ≤ L₁ := fun y hy => by
    have hle : κ₂ + (y - κ₂) ≤ κ₂ + L₁ := by
      rw [Ordinal.add_sub_cancel_of_le (hY y hy).1]
      exact Order.lt_add_one_iff.1 (hY y hy).2
    exact (add_le_add_iff_left κ₂).1 hle
  have hfY_lt : ∀ y ∈ Y, f y < κ₂ := fun y hy => by
    rw [hfY y hy]
    calc κ' + (y - κ₂) ≤ κ' + L₁ := (add_le_add_iff_left κ').2 (hy_sub_le y hy)
      _ = relLh ρ κ' := hLh'_eq.symm
      _ < κ₂ := hLh'_lt_κ₂
  have hf_gt_X : ∀ x ∈ X, ∀ y ∈ Y, x < f y := fun x hx y hy => by
    rw [hfY y hy]
    exact (hX_lt_d₀ x hx).trans_le (hd₀_le_κ'.trans le_self_add)
  -- Verify `IsRhoCovering` for `f` on `X ∪ Y`.
  have hmono : StrictMonoOn f (↑(X ∪ Y) : Set O) := by
    intro a ha b hb hab
    rcases Finset.mem_union.1 ha with haX | haY <;>
    rcases Finset.mem_union.1 hb with hbX | hbY
    · rw [hfX a haX, hfX b hbX]; exact hab
    · rw [hfX a haX]; exact hf_gt_X a haX b hbY
    · exact ((hX b hbX).trans_le (hY a haY).1).not_gt hab |>.elim
    · rw [hfY a haY, hfY b hbY]
      refine (add_lt_add_iff_left κ').2 ((add_lt_add_iff_left κ₂).1 ?_)
      rwa [Ordinal.add_sub_cancel_of_le (hY a haY).1, Ordinal.add_sub_cancel_of_le (hY b hbY).1]
  have hfOp : ∀ a ∈ (↑(X ∪ Y) : Set O), ∀ b ∈ (↑(X ∪ Y) : Set O), ∀ i < ρ,
      fOp ρ i a = b ↔ fOp ρ i (f a) = f b := by
    intro a ha b hb i hi
    rcases Finset.mem_union.1 ha with haX | haY <;>
    rcases Finset.mem_union.1 hb with hbX | hbY
    · rw [hfX a haX, hfX b hbX]
    · rw [hfX a haX, hfY b hbY]
      have hlt_a : fOp ρ i a < d₀ := by
        have hlt_d₀ := hX_lt_d₀ a haX
        have hdiv_lt : a / ρ < d₀ / ρ := by
          have hd₀_eq : d₀ = ρ * (d₀ / ρ) := by
            have h1 := div_add_rem ρ d₀
            rw [(rem_eq_zero_iff_dvd hρ.pos).2 hd₀_dvd, add_zero] at h1; exact h1.symm
          exact (Ordinal.lt_mul_iff_div_lt hρ.ne_zero).1 (hd₀_eq ▸ hlt_d₀)
        have hle1 : fOp ρ i a < ρ * (a / ρ + 1) := by
          unfold fOp
          split_ifs with hr
          · have ha_eq : a = ρ * (a / ρ) := by
              have h1 := div_add_rem ρ a; rw [hr, add_zero] at h1; exact h1.symm
            calc a + i = ρ * (a / ρ) + i := congrArg (· + i) ha_eq
              _ < ρ * (a / ρ) + ρ := (add_lt_add_iff_left _).2 hi
              _ = ρ * (a / ρ + 1) := by rw [mul_add, mul_one]
          · exact (mul_lt_mul_iff_right₀ hρ.pos).2 (lt_add_one _)
        have hd₀_eq : d₀ = ρ * (d₀ / ρ) := by
          have h1 := div_add_rem ρ d₀
          rw [(rem_eq_zero_iff_dvd hρ.pos).2 hd₀_dvd, add_zero] at h1; exact h1.symm
        exact hle1.trans_le (hd₀_eq ▸ mul_le_mul_right (Order.add_one_le_of_lt hdiv_lt) ρ)
      have h1 : fOp ρ i a < b :=
        hlt_a.trans_le (hd₀_le_κ'.trans ((relKappa_le_relLh hρ.pos hb').trans
          (hLh'_lt_κ₂.le.trans (hY b hbY).1)))
      have h2 : fOp ρ i a < κ' + (b - κ₂) := hlt_a.trans_le (hd₀_le_κ'.trans le_self_add)
      exact iff_of_false h1.ne h2.ne
    · rw [hfY a haY, hfX b hbX]
      have h1 : b < fOp ρ i a := by
        have ha_ge : κ₂ ≤ fOp ρ i a := by
          rw [← Ordinal.add_sub_cancel_of_le (hY a haY).1, relative_fOp_shift_grid hρ.pos hDvd₂]
          exact le_self_add
        exact (hX b hbX).trans_le ha_ge
      have h2 : b < fOp ρ i (κ' + (a - κ₂)) := by
        rw [relative_fOp_shift_grid hρ.pos hDvd']
        exact (hX_lt_d₀ b hbX).trans_le (hd₀_le_κ'.trans le_self_add)
      exact iff_of_false h1.ne' h2.ne'
    · rw [hfY a haY, hfY b hbY]
      have ha_eq : κ₂ + (a - κ₂) = a := Ordinal.add_sub_cancel_of_le (hY a haY).1
      have hb_eq : κ₂ + (b - κ₂) = b := Ordinal.add_sub_cancel_of_le (hY b hbY).1
      rw [← ha_eq, ← hb_eq, relative_fOp_shift_grid hρ.pos hDvd₂,
        relative_fOp_shift_grid hρ.pos hDvd', add_right_inj, add_right_inj]
      simp [Ordinal.add_sub_cancel]
  have hrel : ∀ a ∈ (↑(X ∪ Y) : Set O), ∀ b ∈ (↑(X ∪ Y) : Set O),
      (rel1 ρ a b → rel1 ρ (f a) (f b)) ∧ (rel2 ρ a b → rel2 ρ (f a) (f b)) := by
    intro a ha b hb
    rcases Finset.mem_union.1 ha with haX | haY <;>
    rcases Finset.mem_union.1 hb with hbX | hbY
    · rw [hfX a haX, hfX b hbX]; exact ⟨id, id⟩
    · exact ⟨fun r1 => (no_rel1_across_min1 hMin₂ (hX a haX) (hY b hbY).1 r1).elim,
        fun r2 => (no_rel2_across_min1 hMin₂ (hX a haX) (hY b hbY).1 r2).elim⟩
    · exact ⟨fun r1 => ((hX b hbX).trans_le (hY a haY).1).not_ge (rel1_le r1) |>.elim,
        fun r2 => ((hX b hbX).trans_le (hY a haY).1).not_ge (rel2_le r2) |>.elim⟩
    · rw [hfY a haY, hfY b hbY]
      rcases eq_zero_or_pos (a - κ₂) with ha0 | ha_pos
      · have ha_eq : a = κ₂ := by
          have h1 := Ordinal.add_sub_cancel_of_le (hY a haY).1
          rw [ha0, add_zero] at h1; exact h1.symm
        rw [ha0, add_zero]
        refine ⟨fun _ => ?_, fun r2 => ?_⟩
        · have hle : κ' + (b - κ₂) ≤ relLh ρ κ' := by
            rw [hLh'_eq]; exact (add_le_add_iff_left κ').2 (hy_sub_le b hbY)
          exact rel1_between le_self_add hle (relLh_spec hρ.pos hb').1
        · rw [ha_eq] at r2
          have hb_eq : b = κ₂ := (rel2_eq_of_min1 hρ.pos hMin₂ r2).symm
          rw [hb_eq, Ordinal.sub_self, add_zero]
          exact rel2_refl ρ κ'
      · have ha_eq : κ₂ + (a - κ₂) = a := Ordinal.add_sub_cancel_of_le (hY a haY).1
        have hb_eq : κ₂ + (b - κ₂) = b := Ordinal.add_sub_cancel_of_le (hY b hbY).1
        have hsh2 := min1_shift hρ.pos hDvd₂ hMin₂ (b - κ₂) (a - κ₂) ha_pos
        have hsh' := min1_shift hρ.pos hDvd' hMin' (b - κ₂) (a - κ₂) ha_pos
        rw [ha_eq, hb_eq] at hsh2
        exact ⟨fun r1 => hsh'.1.2 (hsh2.1.1 r1), fun r2 => hsh'.2.2 (hsh2.2.1 r2)⟩
  exact ⟨f, ⟨⟨hXYcl, ⟨hmono, hfOp⟩, hrel⟩, hfX⟩, hf_gt_X, hfY_lt, fun _ _ => trivial⟩

/-- **Strict monotonicity of component lengths at `ρ * ω^β`** (unconditional for `AddIndec ρ`):
If `β₁ < β₂` and `relKappa ρ (ρ * ω^{β₂})` has bounded reach, then
`L(β₁) < L(β₂)` where `L(β) = relLh ρ (relKappa ρ (ρ * ω^β)) - relKappa ρ (ρ * ω^β)`. -/
theorem relLh_sub_relKappa_strictMono {ρ β₁ β₂ : O} (hρ : AddIndec ρ)
    (hβ : β₁ < β₂) (hα₂ : HasRelKappa ρ (ρ * (ω : O) ^ β₂))
    (hb₂ : BoundedReach (rel1 ρ) (relKappa ρ (ρ * (ω : O) ^ β₂))) :
    relLh ρ (relKappa ρ (ρ * (ω : O) ^ β₁)) - relKappa ρ (ρ * (ω : O) ^ β₁) <
    relLh ρ (relKappa ρ (ρ * (ω : O) ^ β₂)) - relKappa ρ (ρ * (ω : O) ^ β₂) := by
  have hr := rel1_opow_reach_succ_of_lt hρ hβ hα₂
  have hle : relKappa ρ (ρ * (ω : O) ^ β₂) +
      (relLh ρ (relKappa ρ (ρ * (ω : O) ^ β₁)) - relKappa ρ (ρ * (ω : O) ^ β₁)) + 1 ≤
      relLh ρ (relKappa ρ (ρ * (ω : O) ^ β₂)) :=
    (relLh_spec hρ.pos hb₂).2 hr
  rw [add_assoc] at hle
  have hsub := Ordinal.add_sub_cancel_of_le (relKappa_le_relLh hρ.pos hb₂)
  rw [← hsub] at hle
  exact (lt_add_one _).trans_le ((add_le_add_iff_left _).1 hle)

/-- **Unconditional lower bound for the Relative Second Recurrence (`AddIndec ρ`)**:
For every `β` such that `relKappa ρ (ρ * ω^β)` exists and has bounded reach:
`HasRelKappa ρ β`, `BoundedReach (rel1 ρ) (relKappa ρ β)`, and
`relKappa ρ (ρ * ω^β) + relLh ρ (relKappa ρ β) ≤ relLh ρ (relKappa ρ (ρ * ω^β))`. -/
theorem relLh_le_relLh_sub_relKappa {ρ : O} (hρ : AddIndec ρ) :
    ∀ β, HasRelKappa ρ (ρ * (ω : O) ^ β) →
      BoundedReach (rel1 ρ) (relKappa ρ (ρ * (ω : O) ^ β)) →
      HasRelKappa ρ β ∧ BoundedReach (rel1 ρ) (relKappa ρ β) ∧
      relLh ρ (relKappa ρ β) ≤
        relLh ρ (relKappa ρ (ρ * (ω : O) ^ β)) - relKappa ρ (ρ * (ω : O) ^ β) := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hα hbα
    set κ := relKappa ρ (ρ * (ω : O) ^ β)
    set L := relLh ρ κ - κ
    have hMin : Min1 (rel1 ρ) κ := relKappa_min1 hα
    have hDvd : ρ ∣ κ := (relKappa_dvd_iff hρ _ hα).2 ⟨_, rfl⟩
    have hLh_eq : κ + L = relLh ρ κ := Ordinal.add_sub_cancel_of_le (relKappa_le_relLh hρ.pos hbα)
    have hW_L : Wall (rel1 ρ) L :=
      reach_offset_wall hρ.pos hDvd hMin (hLh_eq.symm ▸ relLh_spec hρ.pos hbα)
    have hβ_le_α : β ≤ ρ * (ω : O) ^ β :=
      (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans
        (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.2 hρ.pos))
    have hβ : HasRelKappa ρ β := by
      rcases hβ_le_α.lt_or_eq with hlt | heq
      · exact hasRelKappa_of_lt hα hlt
      · exact heq ▸ hα
    have hbelow_lt : ∀ β' < β, relLh ρ (relKappa ρ β') < L := by
      intro β' hβ'
      have hα'_lt : ρ * (ω : O) ^ β' < ρ * (ω : O) ^ β :=
        (mul_lt_mul_iff_right₀ hρ.pos).2
          ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hβ')
      have hα' := hasRelKappa_of_lt hα hα'_lt
      have hbα' := boundedReach_of_lt_hasRelKappa hα hα'_lt
      have hih := (ih β' hβ' hα' hbα').2.2
      exact hih.trans_lt (relLh_sub_relKappa_strictMono hρ hβ' hα hbα)
    have hκβ_le_L : relKappa ρ β ≤ L := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨β₀, rfl⟩ | hlim
      · rw [relKappa_zero]; exact zero_le
      · rw [Order.succ_eq_add_one] at hbelow_lt ⊢
        have hβ₀_lt : β₀ < β₀ + 1 := lt_add_one β₀
        have hβ₀ : HasRelKappa ρ β₀ := hasRelKappa_of_lt hβ hβ₀_lt
        have hbβ₀ : BoundedReach (rel1 ρ) (relKappa ρ β₀) :=
          boundedReach_of_lt_hasRelKappa hβ hβ₀_lt
        rw [relKappa_succ hρ.pos hβ₀ hbβ₀]
        exact Order.add_one_le_of_lt (hbelow_lt β₀ hβ₀_lt)
      · rw [relKappa_limit_eq_iSup_lh hρ.pos hlim (fun η hη => hasRelKappa_of_lt hβ hη)]
        exact Ordinal.iSup_le fun η => (hbelow_lt η.1 η.2).le
    have hbβ : BoundedReach (rel1 ρ) (relKappa ρ β) :=
      ⟨L + 1, hκβ_le_L.trans_lt (lt_add_one L), fun r => hW_L _ hκβ_le_L _ (lt_add_one L) r⟩
    have hlh_le : relLh ρ (relKappa ρ β) ≤ L := by
      by_contra hgt
      exact hW_L (relKappa ρ β) hκβ_le_L (relLh ρ (relKappa ρ β)) (lt_of_not_ge hgt)
        (relLh_spec hρ.pos hbβ).1
    exact ⟨hβ, hbβ, hlh_le⟩

end DirectLowerBound

/-! ### 6. Main Theorem: Relative Second Recurrence & Fixed-Point Calibration below `ε(ρ)` -/

section RelativeSecondRecurrence

/-- Cantor normal form last-term decomposition for any limit ordinal `q`:
either `q = ω^β` with `0 < β`, or `q = q₀ + ω^β` with `0 < β`, `q₀ < q`, and `ω^β < q`. -/
private theorem limit_cnf_last_term : ∀ q : O, Order.IsSuccLimit q →
    (∃ β : O, 0 < β ∧ q = (ω : O) ^ β) ∨
    (∃ q₀ β : O, 0 < β ∧ q₀ < q ∧ (ω : O) ^ β < q ∧ q = q₀ + (ω : O) ^ β) := by
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro hlim
    have hq0 : q ≠ 0 := hlim.ne_bot
    set β := Ordinal.log ω q
    have hpow_pos : 0 < (ω : O) ^ β := Ordinal.opow_pos β Ordinal.omega0_pos
    have hpow_le : (ω : O) ^ β ≤ q := Ordinal.opow_log_le_self ω hq0
    have hq_lt : q < (ω : O) ^ (β + 1) := by
      simpa [Order.succ_eq_add_one] using Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 q
    have hβ0 : 0 < β := by
      by_contra h0
      have h0' : β = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
      rw [h0', zero_add, Ordinal.opow_one] at hq_lt
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hq_lt
      cases n with
      | zero => exact hq0 rfl
      | succ k =>
        have hlt_succ : (k : O) < ((k + 1 : ℕ) : O) := by
          rw [Nat.cast_succ]; exact lt_add_one (k : O)
        have hbad := hlim.succ_lt hlt_succ
        rw [Order.succ_eq_add_one, ← Nat.cast_succ] at hbad
        exact lt_irrefl _ hbad
    -- Divide `q` by `ω^β`: `q = ω^β * d + r` with `r < ω^β` and `0 < d < ω`.
    have hd_lt_ω : q / (ω : O) ^ β < ω := by
      have h1 : q < (ω : O) ^ β * ω := by
        simpa [Ordinal.opow_add, Ordinal.opow_one] using hq_lt
      exact (Ordinal.lt_mul_iff_div_lt hpow_pos.ne').1 h1
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hd_lt_ω
    have hn_pos : 0 < n := by
      by_contra h0
      have h0' : n = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', Nat.cast_zero] at hn
      have hlt : q < (ω : O) ^ β := by
        have hdiv := Ordinal.div_add_mod q ((ω : O) ^ β)
        rw [hn, mul_zero, zero_add] at hdiv
        exact hdiv ▸ Ordinal.mod_lt q hpow_pos.ne'
      exact hlt.not_ge hpow_le
    set r := q % (ω : O) ^ β
    have hr_lt : r < (ω : O) ^ β := Ordinal.mod_lt q hpow_pos.ne'
    have hdiv_eq : (ω : O) ^ β * (n : O) + r = q := by
      rw [← hn]; exact Ordinal.div_add_mod q ((ω : O) ^ β)
    rcases eq_zero_or_pos r with hr0 | hr_pos
    · -- `r = 0`, so `q = ω^β * n`
      rw [hr0, add_zero] at hdiv_eq
      rcases Nat.eq_or_lt_of_le hn_pos with rfl | h1lt
      · left; exact ⟨β, hβ0, by simpa using hdiv_eq.symm⟩
      · right
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn_pos).symm⟩
        have hk_pos : 0 < k := by omega
        have hq₀_lt : (ω : O) ^ β * (k : O) < q := by
          rw [← hdiv_eq]
          exact (mul_lt_mul_iff_right₀ hpow_pos).2 (by exact_mod_cast Nat.lt_succ_self k)
        have hpow_lt : (ω : O) ^ β < q := by
          rw [← hdiv_eq]
          calc (ω : O) ^ β = (ω : O) ^ β * 1 := (mul_one _).symm
            _ < (ω : O) ^ β * ((k + 1 : ℕ) : O) :=
                (mul_lt_mul_iff_right₀ hpow_pos).2 (by exact_mod_cast h1lt)
        refine ⟨(ω : O) ^ β * (k : O), β, hβ0, hq₀_lt, hpow_lt, ?_⟩
        rw [← hdiv_eq, Nat.cast_succ, mul_add, mul_one]
    · -- `0 < r < ω^β ≤ q`: `r` must be a limit ordinal since `q = ω^β * n + r` is a limit!
      have hr_lim : Order.IsSuccLimit r := by
        refine ⟨not_isMin_iff.2 ⟨0, hr_pos⟩, fun b hb => ?_⟩
        have hlt_q : (ω : O) ^ β * (n : O) + b < q := by
          rw [← hdiv_eq]; exact (add_lt_add_iff_left _).2 hb.lt
        have hsucc_lt : (ω : O) ^ β * (n : O) + b + 1 < q := by
          simpa [Order.succ_eq_add_one] using hlim.succ_lt hlt_q
        rw [add_assoc, ← hdiv_eq, add_lt_add_iff_left] at hsucc_lt
        exact hb.2 (lt_add_one b) hsucc_lt
      have hr_lt_q : r < q := hr_lt.trans_le hpow_le
      rcases ih r hr_lt_q hr_lim with ⟨β', hβ'0, hr_eq⟩ | ⟨r₀, β', hβ'0, hr₀_lt, hpow'_lt, hr_eq⟩
      · right
        have hq₀_lt : (ω : O) ^ β * (n : O) < q := by
          rw [← hdiv_eq]; exact lt_add_of_pos_right _ hr_pos
        exact ⟨(ω : O) ^ β * (n : O), β', hβ'0, hq₀_lt, hr_eq ▸ hr_lt_q,
          by rw [← hdiv_eq, hr_eq]⟩
      · right
        have hq₀_lt : (ω : O) ^ β * (n : O) + r₀ < q := by
          rw [← hdiv_eq]; exact (add_lt_add_iff_left _).2 hr₀_lt
        exact ⟨(ω : O) ^ β * (n : O) + r₀, β', hβ'0, hq₀_lt, hpow'_lt.trans hr_lt_q,
          by rw [← hdiv_eq, hr_eq, add_assoc]⟩

/-- `BelowRelEps ρ ξ` holds when `ξ` lies strictly below the first fixed point of
`η ↦ ρ * ω^η` (equivalently `ξ < ε₀` for `ρ = 1`, and `ξ < least ε-number > ρ` for `ρ ≥ ω`). -/
def BelowRelEps (ρ ξ : O) : Prop :=
  ∀ η ≤ ξ, η < ρ * (ω : O) ^ η

theorem belowRelEps_of_le {ρ η ξ : O} (h : BelowRelEps ρ ξ) (hle : η ≤ ξ) : BelowRelEps ρ η :=
  fun ζ hζ => h ζ (hζ.trans hle)

/-- Helper: lifting `RelWitnessed` from `w` to `κ + w` when `κ = relKappa ρ (ρ * ω^β)` (`β > 0`),
assuming all strictly smaller divisible components below `κ` have length `< w`. -/
private theorem relWitnessed_opow_top {ρ β : O} (hρ : AddIndec ρ) (_hβ0 : 0 < β)
    (hα : HasRelKappa ρ (ρ * (ω : O) ^ β)) (hbα : BoundedReach (rel1 ρ) (relKappa ρ (ρ * (ω : O) ^ β)))
    (_hβ : HasRelKappa ρ β) (_hbβ : BoundedReach (rel1 ρ) (relKappa ρ β))
    (hLh_eq : relLh ρ (relKappa ρ (ρ * (ω : O) ^ β)) =
      relKappa ρ (ρ * (ω : O) ^ β) + relLh ρ (relKappa ρ β))
    (hWit_w : RelWitnessed ρ (relLh ρ (relKappa ρ β)))
    (hsmaller : ∀ ξ' < ρ * (ω : O) ^ β, ρ ∣ ξ' →
      relLh ρ (relKappa ρ ξ') - relKappa ρ ξ' < relLh ρ (relKappa ρ β)) :
    RelWitnessed ρ (relLh ρ (relKappa ρ (ρ * (ω : O) ^ β))) := by
  set κ := relKappa ρ (ρ * (ω : O) ^ β)
  set w := relLh ρ (relKappa ρ β)
  have hMin : Min1 (rel1 ρ) κ := relKappa_min1 hα
  have hDvd : ρ ∣ κ := (relKappa_dvd_iff hρ _ hα).2 ⟨_, rfl⟩
  obtain ⟨Sw, hSw_cl, hwSw, hSw_max, hSw_wit⟩ := hWit_w
  let S : Finset O := insert κ (Sw.image (fun s => κ + s))
  have hScl : IsRhoClosed ρ (↑S : Set O) := isRhoClosed_insert_image_add hρ.pos hDvd hSw_cl
  have hmem_top : κ + w ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hwSw)
  have hSmax : ∀ s ∈ S, s ≤ κ + w := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs_im
    · exact le_self_add
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs_im
      exact (add_le_add_iff_left κ).2 (hSw_max t ht)
  have hreachSw : ∀ s ∈ Sw, rel1 ρ κ (κ + s) := fun s hs =>
    rel1_between le_self_add
      (by rw [hLh_eq]; exact (add_le_add_iff_left κ).2 (hSw_max s hs))
      (relLh_spec hρ.pos hbα).1
  rw [hLh_eq]
  refine ⟨S, hScl, hmem_top, hSmax, fun f hf => ?_⟩
  obtain ⟨hMin', hDvd', hreach', hgc⟩ := shift_covering_of_min1 hρ.pos hMin hDvd hSw_cl hreachSw hf
  set κ' := root (rel1 ρ) (f κ)
  have hw_le : w ≤ f (κ + w) - κ' := hSw_wit (fun s => f (κ + s) - κ') hgc
  have hκ'w_le : κ' + w ≤ f (κ + w) := by
    calc κ' + w ≤ κ' + (f (κ + w) - κ') := (add_le_add_iff_left κ').2 hw_le
      _ = f (κ + w) := (hreach' w hwSw).2
  have hκ_le_κ' : κ ≤ κ' := by
    by_contra hlt
    have hκ'_lt : κ' < κ := lt_of_not_ge hlt
    obtain ⟨ξ', _, hidx'⟩ := exists_isKappaIndex_of_min1 hMin'
    have hξ'_lt : ξ' < ρ * (ω : O) ^ β := isKappaIndex_strictMono hidx' (relKappa_spec hα) hκ'_lt
    have hκ'_eq : relKappa ρ ξ' = κ' := relKappa_eq_of_isKappaIndex hidx'
    have hdξ' : ρ ∣ ξ' := (relKappa_dvd_iff hρ ξ' ⟨κ', hidx'⟩).1 (hκ'_eq.symm ▸ hDvd')
    have hb' : BoundedReach (rel1 ρ) κ' := hκ'_eq ▸ boundedReach_of_lt_hasRelKappa hα hξ'_lt
    have hle_lh' : f (κ + w) ≤ relLh ρ κ' := (relLh_spec hρ.pos hb').2 (hreach' w hwSw).1
    have hsub_le : w ≤ relLh ρ κ' - κ' := by
      have h1 : κ' + w ≤ κ' + (relLh ρ κ' - κ') := by
        rw [Ordinal.add_sub_cancel_of_le (relKappa_le_relLh hρ.pos hb')]
        exact hκ'w_le.trans hle_lh'
      exact (add_le_add_iff_left κ').1 h1
    exact (hsmaller ξ' hξ'_lt hdξ').not_ge (hκ'_eq ▸ hsub_le)
  exact (add_le_add_left hκ_le_κ' w).trans hκ'w_le

/-- Helper: lifting `RelWitnessed` to a shifted component `κ = d₀ + relKappa ρ (ρ * ω^β)`. -/
private theorem relWitnessed_shifted_opow_top {ρ q₀ β : O} (hρ : AddIndec ρ) (hβ0 : 0 < β)
    (hq₀ : HasRelKappa ρ (ρ * q₀)) (hbq₀ : BoundedReach (rel1 ρ) (relKappa ρ (ρ * q₀)))
    (hWit_d₀ : RelWitnessed ρ (relKappa ρ (ρ * (q₀ + 1))))
    (hpow : HasRelKappa ρ (ρ * (ω : O) ^ β))
    (hbpow : BoundedReach (rel1 ρ) (relKappa ρ (ρ * (ω : O) ^ β)))
    (_hβ : HasRelKappa ρ β) (_hbβ : BoundedReach (rel1 ρ) (relKappa ρ β))
    (hLh_pow : relLh ρ (relKappa ρ (ρ * (ω : O) ^ β)) =
      relKappa ρ (ρ * (ω : O) ^ β) + relLh ρ (relKappa ρ β))
    (hWit_w : RelWitnessed ρ (relLh ρ (relKappa ρ β)))
    (hsmaller : ∀ ξ' < ρ * (ω : O) ^ β, ρ ∣ ξ' →
      relLh ρ (relKappa ρ ξ') - relKappa ρ ξ' < relLh ρ (relKappa ρ β)) :
    RelWitnessed ρ (relLh ρ (relKappa ρ (ρ * (q₀ + (ω : O) ^ β)))) := by
  have hend := relKappa_cell_endpoint hρ hq₀ hbq₀
  have h1eq : ρ * q₀ + ρ = ρ * (q₀ + 1) := by rw [mul_add, mul_one]
  rw [h1eq] at hend
  set d₀ := relKappa ρ (ρ * (q₀ + 1))
  have hd₀_dvd : ρ ∣ d₀ := by rw [hend.2.1]; exact hend.2.2.1
  have hd₀_wall : Wall (rel1 ρ) d₀ := by rw [hend.2.1]; exact hend.2.2.2.2
  have hsh_κ := relKappa_mul_add_opow_shift hρ hβ0 hq₀ hbq₀
  have hsh_lh := relLh_mul_add_opow_shift hρ hβ0 hq₀ hbq₀ hpow hbpow
  have hξ : HasRelKappa ρ (ρ * (q₀ + (ω : O) ^ β)) := hsh_κ.1.2 hpow
  set κ := relKappa ρ (ρ * (q₀ + (ω : O) ^ β))
  set w := relLh ρ (relKappa ρ β)
  have hκ_eq : κ = d₀ + relKappa ρ (ρ * (ω : O) ^ β) := hsh_κ.2 hpow
  have hLh_eq : relLh ρ κ = κ + w := by
    rw [hsh_lh.1, hLh_pow, hκ_eq, add_assoc]
  have hMin : Min1 (rel1 ρ) κ := relKappa_min1 hξ
  have hDvd : ρ ∣ κ := (relKappa_dvd_iff hρ _ hξ).2 ⟨_, rfl⟩
  have hbκ : BoundedReach (rel1 ρ) κ := by
    rw [hκ_eq]
    exact (rel_boundedReach_add_iff_of_dvd_wall hρ.pos hd₀_dvd hd₀_wall).2 hbpow
  have hd₀_lt_κ : d₀ < κ := by
    have h1_lt : (1 : O) < (ω : O) ^ β := by
      calc (1 : O) = (ω : O) ^ (0 : O) := (Ordinal.opow_zero _).symm
        _ < (ω : O) ^ β := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hβ0
    exact relKappa_strictMono hξ ((mul_lt_mul_iff_right₀ hρ.pos).2 ((add_lt_add_iff_left q₀).2 h1_lt))
  obtain ⟨S₀, hS₀_cl, hd₀S₀, hS₀_max, hS₀_wit⟩ := hWit_d₀
  obtain ⟨Sw, hSw_cl, hwSw, hSw_max, hSw_wit⟩ := hWit_w
  let S₁ : Finset O := insert κ (Sw.image (fun s => κ + s))
  let S : Finset O := S₀ ∪ S₁
  have hS₁_cl : IsRhoClosed ρ (↑S₁ : Set O) := isRhoClosed_insert_image_add hρ.pos hDvd hSw_cl
  have hScl : IsRhoClosed ρ (↑S : Set O) := by
    rw [Finset.coe_union]; exact RnCarlson2016Part1Sec2.lemma_2_2_4_union hS₀_cl hS₁_cl
  have hmem_top : κ + w ∈ S :=
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hwSw))
  have hSmax : ∀ s ∈ S, s ≤ κ + w := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs₀ | hs₁
    · exact (hS₀_max s hs₀).trans (hd₀_lt_κ.le.trans le_self_add)
    · rcases Finset.mem_insert.1 hs₁ with rfl | hs_im
      · exact le_self_add
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs_im
        exact (add_le_add_iff_left κ).2 (hSw_max t ht)
  have hreachSw : ∀ s ∈ Sw, rel1 ρ κ (κ + s) := fun s hs =>
    rel1_between le_self_add
      (by rw [hLh_eq]; exact (add_le_add_iff_left κ).2 (hSw_max s hs))
      (relLh_spec hρ.pos hbκ).1
  rw [hLh_eq]
  refine ⟨S, hScl, hmem_top, hSmax, fun f hf => ?_⟩
  have hf₀ : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S₀ : Set O) f :=
    ⟨hS₀_cl, ⟨hf.2.1.1.mono (Finset.coe_subset.2 Finset.subset_union_left),
      fun a ha b hb i hi => hf.2.1.2 a (Finset.mem_union_left _ ha) b
        (Finset.mem_union_left _ hb) i hi⟩,
      fun a ha b hb => hf.2.2 a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb)⟩
  have hf₁ : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S₁ : Set O) f :=
    ⟨hS₁_cl, ⟨hf.2.1.1.mono (Finset.coe_subset.2 Finset.subset_union_right),
      fun a ha b hb i hi => hf.2.1.2 a (Finset.mem_union_right _ ha) b
        (Finset.mem_union_right _ hb) i hi⟩,
      fun a ha b hb => hf.2.2 a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb)⟩
  have hd₀_le_fd₀ : d₀ ≤ f d₀ := hS₀_wit f hf₀
  have hd₀_lt_fκ : d₀ < f κ :=
    hd₀_le_fd₀.trans_lt (hf.2.1.1 (Finset.mem_union_left _ hd₀S₀)
      (Finset.mem_union_right _ (Finset.mem_insert_self _ _)) hd₀_lt_κ)
  obtain ⟨hMin', hDvd', hreach', hgc⟩ := shift_covering_of_min1 hρ.pos hMin hDvd hSw_cl hreachSw hf₁
  set κ' := root (rel1 ρ) (f κ)
  have hw_le : w ≤ f (κ + w) - κ' := hSw_wit (fun s => f (κ + s) - κ') hgc
  have hκ'w_le : κ' + w ≤ f (κ + w) := by
    calc κ' + w ≤ κ' + (f (κ + w) - κ') := (add_le_add_iff_left κ').2 hw_le
      _ = f (κ + w) := (hreach' w hwSw).2
  -- Because `Wall (rel1 ρ) d₀` and `d₀ < f κ`, `root (rel1 ρ) (f κ)` must satisfy `d₀ < κ'`.
  have hd₀_lt_κ' : d₀ < κ' := by
    by_contra hle
    exact hd₀_wall κ' (not_lt.1 hle) (f κ) hd₀_lt_fκ (root_mem (rel1_laws hρ.pos) (f κ))
  have hκ_le_κ' : κ ≤ κ' := by
    by_contra hlt
    have hκ'_lt : κ' < κ := lt_of_not_ge hlt
    set κ₁' := κ' - d₀
    have hκ'_add : d₀ + κ₁' = κ' := Ordinal.add_sub_cancel_of_le hd₀_lt_κ'.le
    have hκ₁'_pos : 0 < κ₁' := by
      by_contra h0
      have h0' : κ₁' = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
      rw [h0', add_zero] at hκ'_add; exact hd₀_lt_κ'.ne hκ'_add
    have hκ₁'_lt : κ₁' < relKappa ρ (ρ * (ω : O) ^ β) := by
      apply (add_lt_add_iff_left d₀).1
      rw [hκ'_add, ← hκ_eq]; exact hκ'_lt
    have hMin₁' : Min1 (rel1 ρ) κ₁' :=
      (rel_min1_add_iff_of_dvd_wall hρ.pos hd₀_dvd hd₀_wall hκ₁'_pos).1 (hκ'_add.symm ▸ hMin')
    obtain ⟨ξ', _, hidx'⟩ := exists_isKappaIndex_of_min1 hMin₁'
    have hξ'_lt : ξ' < ρ * (ω : O) ^ β := isKappaIndex_strictMono hidx' (relKappa_spec hpow) hκ₁'_lt
    have hκ₁'_eq : relKappa ρ ξ' = κ₁' := relKappa_eq_of_isKappaIndex hidx'
    have hDvd₁' : ρ ∣ κ₁' := by
      obtain ⟨a, ha⟩ := hd₀_dvd
      obtain ⟨b, hb⟩ := hDvd'
      have hle_ab : a ≤ b := by
        by_contra hgt
        have := (mul_lt_mul_iff_right₀ hρ.pos).2 (lt_of_not_ge hgt)
        rw [← ha, ← hb] at this; exact this.not_ge hd₀_lt_κ'.le
      refine ⟨b - a, ?_⟩
      apply (add_right_inj d₀).1
      rw [hκ'_add, ha, hb, ← mul_add, Ordinal.add_sub_cancel_of_le hle_ab]
    have hdξ' : ρ ∣ ξ' := (relKappa_dvd_iff hρ ξ' ⟨κ₁', hidx'⟩).1 (hκ₁'_eq.symm ▸ hDvd₁')
    have hb₁' : BoundedReach (rel1 ρ) κ₁' := hκ₁'_eq ▸ boundedReach_of_lt_hasRelKappa hpow hξ'_lt
    have hb' : BoundedReach (rel1 ρ) κ' :=
      hκ'_add ▸ (rel_boundedReach_add_iff_of_dvd_wall hρ.pos hd₀_dvd hd₀_wall).2 hb₁'
    have hLh'_eq : relLh ρ κ' = d₀ + relLh ρ κ₁' := by
      rw [← hκ'_add]
      exact relLh_eq_of_isLh ((rel_isLh_add_iff_of_dvd_wall hρ.pos hd₀_dvd hd₀_wall).2
        (relLh_spec hρ.pos hb₁'))
    have hle_lh' : f (κ + w) ≤ relLh ρ κ' := (relLh_spec hρ.pos hb').2 (hreach' w hwSw).1
    have hsub_le : w ≤ relLh ρ κ₁' - κ₁' := by
      have h1 : d₀ + (κ₁' + w) ≤ d₀ + (κ₁' + (relLh ρ κ₁' - κ₁')) := by
        rw [Ordinal.add_sub_cancel_of_le (relKappa_le_relLh hρ.pos hb₁'), ← hLh'_eq,
          ← add_assoc, hκ'_add]
        exact hκ'w_le.trans hle_lh'
      exact (add_le_add_iff_left κ₁').1 ((add_le_add_iff_left d₀).1 h1)
    exact (hsmaller ξ' hξ'_lt hdξ').not_ge (hκ₁'_eq ▸ hsub_le)
  exact (add_le_add_left hκ_le_κ' w).trans hκ'w_le

/-- **Master Induction below the first relative epsilon number `ε(ρ)` (`AddIndec ρ`)**:
For every `ξ` with `BelowRelEps ρ ξ` (`∀ η ≤ ξ, η < ρ * ω^η`):
1. `HasRelKappa ρ ξ`
2. `BoundedReach (rel1 ρ) (relKappa ρ ξ)`
3. `RelWitnessed ρ (relLh ρ (relKappa ρ ξ))`
4. Component-length formula for divisible `ξ = ρ * q`:
   - if `q = 0` or `q = q₀ + 1`: `relLh ρ (relKappa ρ ξ) = relKappa ρ ξ`
   - if `q = q₀ + ω^β` with `0 < β`: `relLh ρ (relKappa ρ ξ) = relKappa ρ ξ + relLh ρ (relKappa ρ β)`. -/
theorem master_below_relEps {ρ : O} (hρ : AddIndec ρ) :
    ∀ ξ, BelowRelEps ρ ξ →
      HasRelKappa ρ ξ ∧
      BoundedReach (rel1 ρ) (relKappa ρ ξ) ∧
      RelWitnessed ρ (relLh ρ (relKappa ρ ξ)) ∧
      (∀ q₀ β, 0 < β → ξ = ρ * (q₀ + (ω : O) ^ β) →
        relLh ρ (relKappa ρ ξ) = relKappa ρ ξ + relLh ρ (relKappa ρ β)) ∧
      (∀ β, ξ = ρ * (ω : O) ^ β →
        relLh ρ (relKappa ρ ξ) = relKappa ρ ξ + relLh ρ (relKappa ρ β)) := by
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro hEps
    -- Helper: length strictly below `w = relLh ρ (relKappa ρ β)` for all divisible `ξ' < ρ * ω^β`.
    have hsmaller_of_ih : ∀ β, ρ * (ω : O) ^ β ≤ ξ → 0 < β →
        (∀ η < ρ * (ω : O) ^ β, HasRelKappa ρ η ∧ BoundedReach (rel1 ρ) (relKappa ρ η) ∧
          (∀ q₀ β', 0 < β' → η = ρ * (q₀ + (ω : O) ^ β') →
            relLh ρ (relKappa ρ η) = relKappa ρ η + relLh ρ (relKappa ρ β')) ∧
          (∀ β', η = ρ * (ω : O) ^ β' →
            relLh ρ (relKappa ρ η) = relKappa ρ η + relLh ρ (relKappa ρ β'))) →
        HasRelKappa ρ β → BoundedReach (rel1 ρ) (relKappa ρ β) →
        ∀ ξ' < ρ * (ω : O) ^ β, ρ ∣ ξ' →
          relLh ρ (relKappa ρ ξ') - relKappa ρ ξ' < relLh ρ (relKappa ρ β) := by
      intro β _ hβ0 hlt_ih hβ hbβ ξ' hξ'_lt hdξ'
      have hw_pos : 0 < relLh ρ (relKappa ρ β) := by
        have h0lt : relLh ρ (relKappa ρ 0) < relLh ρ (relKappa ρ β) :=
          relLh_strictMono_kappa hρ.pos hβ hbβ hβ0
        rwa [relKappa_zero, relLh_zero hρ.pos] at h0lt
      obtain ⟨q', hq'⟩ := hdξ'
      rcases Ordinal.zero_or_succ_or_isSuccLimit q' with rfl | ⟨q₀', rfl⟩ | hq'_lim
      · rw [hq', mul_zero, relKappa_zero, relLh_zero hρ.pos, Ordinal.sub_self]; exact hw_pos
      · rw [Order.succ_eq_add_one] at hq'
        have hq₀'_lt : ρ * q₀' < ρ * (ω : O) ^ β := by
          calc ρ * q₀' < ρ * (q₀' + 1) := (mul_lt_mul_iff_right₀ hρ.pos).2 (lt_add_one q₀')
            _ = ξ' := hq'.symm
            _ < ρ * (ω : O) ^ β := hξ'_lt
        have hend := relKappa_cell_endpoint hρ (hlt_ih _ hq₀'_lt).1 (hlt_ih _ hq₀'_lt).2.1
        have h1eq : ρ * q₀' + ρ = ξ' := by rw [hq', mul_add, mul_one]
        rw [h1eq] at hend
        have hlh_self : relLh ρ (relKappa ρ ξ') = relKappa ρ ξ' := by
          rw [hend.2.1]; exact relLh_eq_of_isLh hend.2.2.2.1
        rw [hlh_self, Ordinal.sub_self]; exact hw_pos
      · have hq'_lt_pow : q' < (ω : O) ^ β := (mul_lt_mul_iff_right₀ hρ.pos).1 (hq' ▸ hξ'_lt)
        rcases limit_cnf_last_term q' hq'_lim with ⟨β', hβ'0, hq'_eq⟩ | ⟨q₀', β', hβ'0, _, hpow'_lt, hq'_eq⟩
        · have hβ'_lt : β' < β :=
            (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 (hq'_eq ▸ hq'_lt_pow)
          have hLh' := (hlt_ih ξ' hξ'_lt).2.2.2 β' (hq'.trans (congrArg (ρ * ·) hq'_eq))
          rw [hLh', Ordinal.add_sub_cancel]
          exact relLh_strictMono_kappa hρ.pos hβ hbβ hβ'_lt
        · have hβ'_lt : β' < β :=
            (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 (hpow'_lt.trans hq'_lt_pow)
          have hLh' := (hlt_ih ξ' hξ'_lt).2.2.1 q₀' β' hβ'0 (hq'.trans (congrArg (ρ * ·) hq'_eq))
          rw [hLh', Ordinal.add_sub_cancel]
          exact relLh_strictMono_kappa hρ.pos hβ hbβ hβ'_lt
    -- Split on `rem ρ ξ`
    have hdiv := div_add_rem ρ ξ
    rcases eq_zero_or_pos (rem ρ ξ) with hr0 | hr_pos
    · -- `ρ ∣ ξ`: write `ξ = ρ * q`
      set q := ξ / ρ
      have hξ_eq : ξ = ρ * q := by rw [← hdiv, hr0, add_zero]
      rcases Ordinal.zero_or_succ_or_isSuccLimit q with hq0 | ⟨q₀, hq⟩ | hqlim
      · -- `q = 0`, `ξ = 0`
        have hξ0 : ξ = 0 := by rw [hξ_eq, hq0, mul_zero]
        subst hξ0
        refine ⟨hasRelKappa_zero ρ, ?_, ?_, ?_, ?_⟩
        · rw [relKappa_zero]; exact (rel_isLh_zero hρ.pos).boundedReach (rel1_laws hρ.pos)
        · rw [relKappa_zero, relLh_zero hρ.pos]; exact relWitnessed_zero hρ.pos
        · intro q₀ β _ h0
          have hpos : 0 < ρ * (q₀ + (ω : O) ^ β) :=
            mul_pos hρ.pos (lt_of_le_of_lt zero_le
              (lt_of_lt_of_le (Ordinal.opow_pos β Ordinal.omega0_pos) le_add_self))
          exact (hpos.ne h0).elim
        · intro β h0
          exact ((mul_pos hρ.pos (Ordinal.opow_pos β Ordinal.omega0_pos)).ne h0).elim
      · -- `q = q₀ + 1`, `ξ = ρ * q₀ + ρ`
        have hξ_eq' : ξ = ρ * q₀ + ρ := by
          rw [hξ_eq, ← hq, Order.succ_eq_add_one, mul_add, mul_one]
        have hlt : ρ * q₀ < ξ := by rw [hξ_eq']; exact lt_add_of_pos_right _ hρ.pos
        have ih0 := ih (ρ * q₀) hlt (belowRelEps_of_le hEps hlt.le)
        have hend := relKappa_cell_endpoint hρ ih0.1 ih0.2.1
        rw [← hξ_eq'] at hend
        have hLheq : relLh ρ (relKappa ρ ξ) = relKappa ρ ξ := by
          rw [hend.2.1]; exact relLh_eq_of_isLh hend.2.2.2.1
        refine ⟨hend.1, ?_, ?_, ?_, ?_⟩
        · rw [hend.2.1]; exact hend.2.2.2.1.boundedReach (rel1_laws hρ.pos)
        · rw [hLheq, hend.2.1]; exact relWitnessed_add_rho hρ ih0.2.2.1
        · intro q₁ β hβ0 heq
          have hq_eq : q₀ + 1 = q₁ + (ω : O) ^ β :=
            (mul_right_inj' hρ.ne_zero).1 (by rw [hξ_eq, ← hq, Order.succ_eq_add_one] at heq; exact heq)
          have hlim_rhs : Order.IsSuccLimit (q₁ + (ω : O) ^ β) :=
            isSuccLimit_add_right q₁ (Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hβ0.ne')
          rw [← hq_eq] at hlim_rhs
          have hbad := hlim_rhs.succ_lt (lt_add_one q₀)
          rw [Order.succ_eq_add_one] at hbad
          exact (lt_irrefl _ hbad).elim
        · intro β heq
          have hq_eq : q₀ + 1 = (ω : O) ^ β :=
            (mul_right_inj' hρ.ne_zero).1 (by rw [hξ_eq, ← hq, Order.succ_eq_add_one] at heq; exact heq)
          rcases eq_zero_or_pos β with rfl | hβ0
          · rw [relKappa_zero, relLh_zero hρ.pos, add_zero]; exact hLheq
          · have hlim_rhs : Order.IsSuccLimit ((ω : O) ^ β) :=
              Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hβ0.ne'
            rw [← hq_eq] at hlim_rhs
            have hbad := hlim_rhs.succ_lt (lt_add_one q₀)
            rw [Order.succ_eq_add_one] at hbad
            exact (lt_irrefl _ hbad).elim
      · -- `q` is a limit ordinal
        have hlimξ : Order.IsSuccLimit ξ := hξ_eq ▸ isSuccLimit_mul_right hρ.pos hqlim
        have hξ_has : HasRelKappa ρ ξ := hasRelKappa_limit hlimξ fun η hη =>
          (ih η hη (belowRelEps_of_le hEps hη.le)).1
        -- Split `q` by `limit_cnf_last_term`
        rcases limit_cnf_last_term q hqlim with ⟨β, hβ0, hq_eq⟩ | ⟨q₀, β, hβ0, hq₀_lt, hpow_lt, hq_eq⟩
        · -- Subcase A: `ξ = ρ * ω^β` with `0 < β`
          have hξ_pow : ξ = ρ * (ω : O) ^ β := hξ_eq.trans (congrArg (ρ * ·) hq_eq)
          -- Key: `β < ρ * ω^β = ξ` by `BelowRelEps ρ ξ`!
          have hβ_le_ξ : β ≤ ξ := by
            rw [hξ_pow]
            exact (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans
              (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.2 hρ.pos))
          have hβ_lt_ξ : β < ξ := by
            rw [hξ_pow]; exact hEps β hβ_le_ξ
          have ihβ := ih β hβ_lt_ξ (belowRelEps_of_le hEps hβ_lt_ξ.le)
          set κ := relKappa ρ ξ
          set w := relLh ρ (relKappa ρ β)
          have hMin : Min1 (rel1 ρ) κ := relKappa_min1 hξ_has
          have hDvd : ρ ∣ κ := (relKappa_dvd_iff hρ ξ hξ_has).2 ⟨q, hξ_eq⟩
          have hw_pos : 0 < w := by
            have h0lt := relLh_strictMono_kappa hρ.pos ihβ.1 ihβ.2.1 hβ0
            rwa [relKappa_zero, relLh_zero hρ.pos] at h0lt
          have hsmaller : ∀ ξ' < ρ * (ω : O) ^ β, ρ ∣ ξ' →
              relLh ρ (relKappa ρ ξ') - relKappa ρ ξ' < w :=
            hsmaller_of_ih β hξ_pow.ge hβ0
              (fun η hη => by
                have h := ih η (hη.trans_eq hξ_pow.symm)
                  (belowRelEps_of_le hEps (hη.trans_eq hξ_pow.symm).le)
                exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩)
              ihβ.1 ihβ.2.1
          -- Step 1: Upper bound `¬ rel1 ρ κ (κ + w + 1)` via Reflection Lemma!
          have hnot_reach : ¬ rel1 ρ κ (κ + w + 1) := by
            intro hr
            obtain ⟨κ', hκ'_lt, hMin', hDvd', _, y, hκ'y, hκ'w_le⟩ :=
              exists_smaller_component_ge_of_relWitnessed hρ.pos hMin hDvd hw_pos ihβ.2.2.1 hr
            obtain ⟨ξ', _, hidx'⟩ := exists_isKappaIndex_of_min1 hMin'
            have hξ'_lt : ξ' < ξ := isKappaIndex_strictMono hidx' (relKappa_spec hξ_has) hκ'_lt
            have hκ'_eq : relKappa ρ ξ' = κ' := relKappa_eq_of_isKappaIndex hidx'
            have hdξ' : ρ ∣ ξ' := (relKappa_dvd_iff hρ ξ' ⟨κ', hidx'⟩).1 (hκ'_eq.symm ▸ hDvd')
            have hb' : BoundedReach (rel1 ρ) κ' := hκ'_eq ▸ boundedReach_of_lt_hasRelKappa hξ_has hξ'_lt
            have hy_le : y ≤ relLh ρ κ' := (relLh_spec hρ.pos hb').2 hκ'y
            have hw_le : w ≤ relLh ρ κ' - κ' := by
              have h1 : κ' + w ≤ κ' + (relLh ρ κ' - κ') := by
                rw [Ordinal.add_sub_cancel_of_le (relKappa_le_relLh hρ.pos hb')]
                exact hκ'w_le.trans hy_le
              exact (add_le_add_iff_left κ').1 h1
            exact (hsmaller ξ' (hξ_pow ▸ hξ'_lt) hdξ').not_ge (hκ'_eq ▸ hw_le)
          have hbξ : BoundedReach (rel1 ρ) κ :=
            ⟨κ + w + 1, le_self_add.trans_lt (lt_add_one _), hnot_reach⟩
          -- Step 2: Combine upper bound (`relLh ρ κ ≤ κ + w`) with unconditional lower bound!
          have hLh_le : relLh ρ κ ≤ κ + w := by
            by_contra hgt
            have hle : κ + w + 1 ≤ relLh ρ κ := Order.add_one_le_of_lt (lt_of_not_ge hgt)
            exact hnot_reach (rel1_between (le_self_add.trans le_self_add) hle (relLh_spec hρ.pos hbξ).1)
          have hlb := (relLh_le_relLh_sub_relKappa hρ β (hξ_pow ▸ hξ_has) (hξ_pow ▸ hbξ)).2.2
          have hLh_ge : κ + w ≤ relLh ρ κ := by
            rw [← hξ_pow] at hlb
            calc κ + w ≤ κ + (relLh ρ κ - κ) := (add_le_add_iff_left κ).2 hlb
              _ = relLh ρ κ := Ordinal.add_sub_cancel_of_le (relKappa_le_relLh hρ.pos hbξ)
          have hLh_eq : relLh ρ κ = κ + w := le_antisymm hLh_le hLh_ge
          -- Step 3: Lift `RelWitnessed`!
          have hWit : RelWitnessed ρ (relLh ρ κ) := by
            dsimp only [κ] at hbξ hLh_eq ⊢
            rw [hξ_pow] at hξ_has hbξ hLh_eq ⊢
            exact relWitnessed_opow_top hρ hβ0 hξ_has hbξ ihβ.1 ihβ.2.1 hLh_eq ihβ.2.2.1 hsmaller
          refine ⟨hξ_has, hbξ, hWit, ?_, ?_⟩
          · intro q₁ β₁ hβ₁0 heq
            have hq_eq1 : (ω : O) ^ β = q₁ + (ω : O) ^ β₁ :=
              (mul_right_inj' hρ.ne_zero).1 (hξ_pow.symm.trans heq)
            -- Since `ω^β` is additively indecomposable, `β₁ = β`!
            have hβ₁_eq : β₁ = β := by
              rcases lt_trichotomy β₁ β with h1 | rfl | h2
              · have hpow1 : (ω : O) ^ β₁ < (ω : O) ^ β :=
                  (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 h1
                have hq₁_lt : q₁ < (ω : O) ^ β := by
                  rw [hq_eq1]; exact lt_add_of_pos_right q₁ (Ordinal.opow_pos β₁ Ordinal.omega0_pos)
                exact (Ordinal.isPrincipal_add_omega0_opow β hq₁_lt hpow1).ne hq_eq1.symm |>.elim
              · rfl
              · have hpow2 : (ω : O) ^ β < (ω : O) ^ β₁ :=
                  (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 h2
                exact (hpow2.trans_le (le_add_self.trans_eq hq_eq1.symm)).false.elim
            subst hβ₁_eq; exact hLh_eq
          · intro β₁ heq
            have hβ₁_eq : β₁ = β :=
              (Ordinal.opow_right_inj Ordinal.one_lt_omega0).1
                ((mul_right_inj' hρ.ne_zero).1 (hξ_pow.symm.trans heq)).symm
            subst hβ₁_eq; exact hLh_eq
        · -- Subcase B: `ξ = ρ * (q₀ + ω^β)` with `0 < β`, `q₀ < q`, `ω^β < q`
          have hξ_add : ξ = ρ * (q₀ + (ω : O) ^ β) := hξ_eq.trans (congrArg (ρ * ·) hq_eq)
          have hρq₀_lt : ρ * q₀ < ξ :=
            ((mul_lt_mul_iff_right₀ hρ.pos).2 hq₀_lt).trans_eq hξ_eq.symm
          have h1_lt_pow : (1 : O) < (ω : O) ^ β := by
            calc (1 : O) = (ω : O) ^ (0 : O) := (Ordinal.opow_zero _).symm
              _ < (ω : O) ^ β := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hβ0
          have hρq₀1_lt : ρ * (q₀ + 1) < ξ := by
            rw [hξ_add]; exact (mul_lt_mul_iff_right₀ hρ.pos).2 ((add_lt_add_iff_left q₀).2 h1_lt_pow)
          have hρpow_lt : ρ * (ω : O) ^ β < ξ :=
            ((mul_lt_mul_iff_right₀ hρ.pos).2 hpow_lt).trans_eq hξ_eq.symm
          have hβ_lt_ξ : β < ξ :=
            ((Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans
              (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.2 hρ.pos))).trans_lt hρpow_lt
          have ih_q₀ := ih (ρ * q₀) hρq₀_lt (belowRelEps_of_le hEps hρq₀_lt.le)
          have ih_q₀1 := ih (ρ * (q₀ + 1)) hρq₀1_lt (belowRelEps_of_le hEps hρq₀1_lt.le)
          have ih_pow := ih (ρ * (ω : O) ^ β) hρpow_lt (belowRelEps_of_le hEps hρpow_lt.le)
          have ih_β := ih β hβ_lt_ξ (belowRelEps_of_le hEps hβ_lt_ξ.le)
          have hLh_pow : relLh ρ (relKappa ρ (ρ * (ω : O) ^ β)) =
              relKappa ρ (ρ * (ω : O) ^ β) + relLh ρ (relKappa ρ β) := ih_pow.2.2.2.2 β rfl
          have hsh_κ := relKappa_mul_add_opow_shift hρ hβ0 ih_q₀.1 ih_q₀.2.1
          have hsh_lh := relLh_mul_add_opow_shift hρ hβ0 ih_q₀.1 ih_q₀.2.1 ih_pow.1 ih_pow.2.1
          have hend := relKappa_cell_endpoint hρ ih_q₀.1 ih_q₀.2.1
          have h1eq : ρ * q₀ + ρ = ρ * (q₀ + 1) := by rw [mul_add, mul_one]
          rw [h1eq] at hend
          have hd₀_dvd : ρ ∣ relKappa ρ (ρ * (q₀ + 1)) := by rw [hend.2.1]; exact hend.2.2.1
          have hd₀_wall : Wall (rel1 ρ) (relKappa ρ (ρ * (q₀ + 1))) := by
            rw [hend.2.1]; exact hend.2.2.2.2
          have hbξ : BoundedReach (rel1 ρ) (relKappa ρ ξ) := by
            rw [hξ_add, hsh_κ.2 ih_pow.1]
            exact (rel_boundedReach_add_iff_of_dvd_wall hρ.pos hd₀_dvd hd₀_wall).2 ih_pow.2.1
          have hLh_eq : relLh ρ (relKappa ρ ξ) = relKappa ρ ξ + relLh ρ (relKappa ρ β) := by
            rw [hξ_add, hsh_lh.1, hsh_κ.2 ih_pow.1, hLh_pow, add_assoc]
          have hWit_d₀ : RelWitnessed ρ (relKappa ρ (ρ * (q₀ + 1))) := by
            have h1 := ih_q₀1.2.2.1
            have hLhd₀ : relLh ρ (relKappa ρ (ρ * (q₀ + 1))) = relKappa ρ (ρ * (q₀ + 1)) := by
              rw [hend.2.1]; exact relLh_eq_of_isLh hend.2.2.2.1
            rwa [hLhd₀] at h1
          have hsmaller : ∀ ξ' < ρ * (ω : O) ^ β, ρ ∣ ξ' →
              relLh ρ (relKappa ρ ξ') - relKappa ρ ξ' < relLh ρ (relKappa ρ β) :=
            hsmaller_of_ih β hρpow_lt.le hβ0
              (fun η hη => by
                have h := ih η (hη.trans hρpow_lt) (belowRelEps_of_le hEps (hη.trans hρpow_lt).le)
                exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩)
              ih_β.1 ih_β.2.1
          have hWit : RelWitnessed ρ (relLh ρ (relKappa ρ ξ)) := by
            rw [hξ_add]
            exact relWitnessed_shifted_opow_top hρ hβ0 ih_q₀.1 ih_q₀.2.1 hWit_d₀
              ih_pow.1 ih_pow.2.1 ih_β.1 ih_β.2.1 hLh_pow ih_β.2.2.1 hsmaller
          refine ⟨hξ_has, hbξ, hWit, ?_, ?_⟩
          · intro q₁ β₁ hβ₁0 heq
            have hq_eq1 : q₀ + (ω : O) ^ β = q₁ + (ω : O) ^ β₁ :=
              (mul_right_inj' hρ.ne_zero).1 (hξ_add.symm.trans heq)
            -- Both `q₀ + ω^β` and `q₁ + ω^{β₁}` have the same trailing additive-principal exponent:
            -- use `relLh_mul_add_opow_shift` if needed, or observe `β₁ = β`!
            have hβ₁_eq : β₁ = β := by
              rcases lt_trichotomy β₁ β with h1 | rfl | h2
              · -- `β₁ < β`: then `q₁ + ω^{β₁} = q₀ + ω^β`, contradicting `q₀ + ω^β` divisible by `ω^β`...
                -- Actually simpler: `ω^β ∣ (q₀ + ω^β)` is FALSE if `q₀` isn't a multiple of `ω^β`,
                -- wait: `q₀` IS a multiple of `ω^β`? Not necessarily! E.g. `q₀ = ω^2`, `β = 1`: `ω^2 + ω`!
                -- Wait: `(ω^2 + 1) + ω = ω^2 + ω`, so `β₁` IS uniquely determined by the trailing CNF term!
                have hpow1 : (ω : O) ^ β₁ < (ω : O) ^ β :=
                  (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 h1
                have hq₁_lt : q₁ < q₀ + (ω : O) ^ β := by
                  rw [hq_eq1]; exact lt_add_of_pos_right q₁ (Ordinal.opow_pos β₁ Ordinal.omega0_pos)
                rcases lt_or_ge q₁ q₀ with hq1 | hq1
                · have hbad' : q₁ + (ω : O) ^ β₁ < q₀ + (ω : O) ^ β :=
                    (add_le_add_left hq1.le _).trans_lt ((add_lt_add_iff_left q₀).2 hpow1)
                  exact hbad'.ne hq_eq1.symm |>.elim
                · have hsub : q₀ + (q₁ - q₀) = q₁ := Ordinal.add_sub_cancel_of_le hq1
                  have hlt_pow : q₁ - q₀ < (ω : O) ^ β := by
                    rw [← add_lt_add_iff_left q₀, hsub]; exact hq₁_lt
                  have hsum_lt : (q₁ - q₀) + (ω : O) ^ β₁ < (ω : O) ^ β :=
                    Ordinal.isPrincipal_add_omega0_opow β hlt_pow hpow1
                  have hbad : q₁ + (ω : O) ^ β₁ < q₀ + (ω : O) ^ β := by
                    rw [← hsub, add_assoc]; exact (add_lt_add_iff_left q₀).2 hsum_lt
                  exact hbad.ne hq_eq1.symm |>.elim
              · rfl
              · have hpow2 : (ω : O) ^ β < (ω : O) ^ β₁ :=
                  (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 h2
                have hq₀_lt' : q₀ < q₁ + (ω : O) ^ β₁ := by
                  rw [← hq_eq1]; exact lt_add_of_pos_right q₀ (Ordinal.opow_pos β Ordinal.omega0_pos)
                rcases lt_or_ge q₀ q₁ with hq0 | hq0
                · have hbad' : q₀ + (ω : O) ^ β < q₁ + (ω : O) ^ β₁ :=
                    (add_le_add_left hq0.le _).trans_lt ((add_lt_add_iff_left q₁).2 hpow2)
                  exact hbad'.ne hq_eq1 |>.elim
                · have hsub : q₁ + (q₀ - q₁) = q₀ := Ordinal.add_sub_cancel_of_le hq0
                  have hlt_pow : q₀ - q₁ < (ω : O) ^ β₁ := by
                    rw [← add_lt_add_iff_left q₁, hsub]; exact hq₀_lt'
                  have hsum_lt : (q₀ - q₁) + (ω : O) ^ β < (ω : O) ^ β₁ :=
                    Ordinal.isPrincipal_add_omega0_opow β₁ hlt_pow hpow2
                  have hbad : q₀ + (ω : O) ^ β < q₁ + (ω : O) ^ β₁ := by
                    rw [← hsub, add_assoc]; exact (add_lt_add_iff_left q₁).2 hsum_lt
                  exact hbad.ne hq_eq1 |>.elim
            subst hβ₁_eq; exact hLh_eq
          · intro β₁ heq
            have hq_eq1 : q = (ω : O) ^ β₁ := (mul_right_inj' hρ.ne_zero).1 (hξ_eq.symm.trans heq)
            rw [hq_eq1] at hq₀_lt hpow_lt hq_eq
            exact (Ordinal.isPrincipal_add_omega0_opow β₁ hq₀_lt hpow_lt).ne hq_eq.symm |>.elim
    · -- `0 < rem ρ ξ < ρ`: cell interior
      have hlt : ρ * (ξ / ρ) < ξ :=
        (lt_add_of_pos_right (ρ * (ξ / ρ)) hr_pos).trans_eq hdiv
      have ih_q := ih (ρ * (ξ / ρ)) hlt (belowRelEps_of_le hEps hlt.le)
      have hint := relKappa_cell_interior hρ ih_q.1 ih_q.2.1 (rem ρ ξ) hr_pos (rem_lt hρ.pos ξ)
      rw [hdiv] at hint
      have hLheq : relLh ρ (relKappa ρ ξ) = relKappa ρ ξ := by
        rw [hint.2.1]; exact relLh_eq_of_isLh hint.2.2.2.1
      have hnd : ¬ ρ ∣ ξ := fun hd => hr_pos.ne' ((rem_eq_zero_iff_dvd hρ.pos).2 hd)
      refine ⟨hint.1, ?_, ?_, ?_, ?_⟩
      · rw [hint.2.1]; exact hint.2.2.2.1.boundedReach (rel1_laws hρ.pos)
      · rw [hLheq, hint.2.1]
        exact relWitnessed_add_rem hρ ih_q.2.2.1 hr_pos (rem_lt hρ.pos ξ)
      · intro q₀ β _ heq; exact (hnd ⟨_, heq⟩).elim
      · intro β heq; exact (hnd ⟨_, heq⟩).elim

/-- **Relative Second Recurrence Theorem (Carlson Theorem 7.2 for general `AddIndec ρ`)**:
For every additively indecomposable `ρ` and every `β` with `BelowRelEps ρ (ρ * ω^β)`:
`relLh ρ (relKappa ρ (ρ * ω^β)) = relKappa ρ (ρ * ω^β) + relLh ρ (relKappa ρ β)`. -/
theorem rel_second_recurrence {ρ β : O} (hρ : AddIndec ρ)
    (hEps : BelowRelEps ρ (ρ * (ω : O) ^ β)) :
    relLh ρ (relKappa ρ (ρ * (ω : O) ^ β)) =
      relKappa ρ (ρ * (ω : O) ^ β) + relLh ρ (relKappa ρ β) :=
  (master_below_relEps hρ _ hEps).2.2.2.2 β rfl

/-- **Relative Second Recurrence, Shifted Form (Carlson Corollary 7.3 for general `AddIndec ρ`)**:
For every `AddIndec ρ`, `q₀`, and `0 < β` with `BelowRelEps ρ (ρ * (q₀ + ω^β))`:
`relLh ρ (relKappa ρ (ρ * (q₀ + ω^β))) = relKappa ρ (ρ * (q₀ + ω^β)) + relLh ρ (relKappa ρ β)`. -/
theorem rel_second_recurrence_add {ρ q₀ β : O} (hρ : AddIndec ρ) (hβ0 : 0 < β)
    (hEps : BelowRelEps ρ (ρ * (q₀ + (ω : O) ^ β))) :
    relLh ρ (relKappa ρ (ρ * (q₀ + (ω : O) ^ β))) =
      relKappa ρ (ρ * (q₀ + (ω : O) ^ β)) + relLh ρ (relKappa ρ β) :=
  (master_below_relEps hρ _ hEps).2.2.2.1 q₀ β hβ0 rfl

/-- **Fixed-Point Calibration (`relKappa ρ (ρ * ω^β) = ρ * ω^β`)**:
For every `AddIndec ρ` and every `β` with `BelowRelEps ρ (ρ * ω^β)`:
`relKappa ρ (ρ * ω^β) = ρ * ω^β`. -/
theorem relKappa_mul_opow_eq {ρ : O} (hρ : AddIndec ρ) :
    ∀ β : O, BelowRelEps ρ (ρ * (ω : O) ^ β) →
      relKappa ρ (ρ * (ω : O) ^ β) = ρ * (ω : O) ^ β := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hEps
    have hα := (master_below_relEps hρ _ hEps).1
    refine le_antisymm ?_ (le_relKappa hα)
    rcases eq_zero_or_pos β with rfl | hβ0
    · rw [Ordinal.opow_zero, mul_one]; exact (relKappa_rho hρ).2.1.le
    · -- `ρ * ω^β` is additively indecomposable (since `ρ` and `ω^β` are, with `β > 0`)
      have hAddInd : AddIndec (ρ * (ω : O) ^ β) := by
        refine ⟨mul_pos hρ.pos (Ordinal.opow_pos β Ordinal.omega0_pos), fun a b ha hb => ?_⟩
        have ha' : a / ρ < (ω : O) ^ β := (Ordinal.lt_mul_iff_div_lt hρ.ne_zero).1 ha
        have hb' : b / ρ < (ω : O) ^ β := (Ordinal.lt_mul_iff_div_lt hρ.ne_zero).1 hb
        have h1_lt : (1 : O) < (ω : O) ^ β := by
          rw [← Ordinal.opow_zero (ω : O)]
          exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hβ0
        have ha1 : a / ρ + 1 < (ω : O) ^ β :=
          Ordinal.isPrincipal_add_omega0_opow β ha' h1_lt
        have hb1 : b / ρ + 1 < (ω : O) ^ β :=
          Ordinal.isPrincipal_add_omega0_opow β hb' h1_lt
        have hsum : (a / ρ + 1) + (b / ρ + 1) < (ω : O) ^ β :=
          Ordinal.isPrincipal_add_omega0_opow β ha1 hb1
        have ha_lt : a < ρ * (a / ρ + 1) := by
          calc a = ρ * (a / ρ) + rem ρ a := (div_add_rem ρ a).symm
            _ < ρ * (a / ρ) + ρ := (add_lt_add_iff_left _).2 (rem_lt hρ.pos a)
            _ = ρ * (a / ρ + 1) := by rw [mul_add, mul_one]
        have hb_lt : b < ρ * (b / ρ + 1) := by
          calc b = ρ * (b / ρ) + rem ρ b := (div_add_rem ρ b).symm
            _ < ρ * (b / ρ) + ρ := (add_lt_add_iff_left _).2 (rem_lt hρ.pos b)
            _ = ρ * (b / ρ + 1) := by rw [mul_add, mul_one]
        calc a + b ≤ ρ * (a / ρ + 1) + b := add_le_add_left ha_lt.le b
          _ < ρ * (a / ρ + 1) + ρ * (b / ρ + 1) := (add_lt_add_iff_left _).2 hb_lt
          _ = ρ * ((a / ρ + 1) + (b / ρ + 1)) := (mul_add _ _ _).symm
          _ < ρ * (ω : O) ^ β := (mul_lt_mul_iff_right₀ hρ.pos).2 hsum
      have hlim_pow : Order.IsSuccLimit ((ω : O) ^ β) :=
        Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hβ0.ne'
      have hlim_α : Order.IsSuccLimit (ρ * (ω : O) ^ β) :=
        isSuccLimit_mul_right hρ.pos hlim_pow
      rw [relKappa_limit hlim_α (fun η hη => hasRelKappa_of_lt hα hη)]
      refine Ordinal.iSup_le fun η => ?_
      -- Prove by inner induction on `η < ρ * ω^β` that `relLh ρ (relKappa ρ η) < ρ * ω^β`!
      have hlt_all : ∀ ζ < ρ * (ω : O) ^ β, relLh ρ (relKappa ρ ζ) < ρ * (ω : O) ^ β := by
        intro ζ
        induction ζ using WellFoundedLT.induction with
        | ind ζ ihζ =>
          intro hζ
          have hEpsζ := belowRelEps_of_le hEps hζ.le
          have hdiv := div_add_rem ρ ζ
          rcases eq_zero_or_pos (rem ρ ζ) with hr0 | hr_pos
          · set q := ζ / ρ
            have hζ_eq : ζ = ρ * q := by rw [← hdiv, hr0, add_zero]
            rcases Ordinal.zero_or_succ_or_isSuccLimit q with hq0 | ⟨q₀, hq⟩ | hqlim
            · rw [hζ_eq, hq0, mul_zero, relKappa_zero, relLh_zero hρ.pos]
              exact hAddInd.pos
            · have hζ_eq' : ζ = ρ * q₀ + ρ := by
                rw [hζ_eq, ← hq, Order.succ_eq_add_one, mul_add, mul_one]
              have hlt0 : ρ * q₀ < ζ := by rw [hζ_eq']; exact lt_add_of_pos_right _ hρ.pos
              have ih0 := master_below_relEps hρ _ (belowRelEps_of_le hEpsζ hlt0.le)
              have hend := relKappa_cell_endpoint hρ ih0.1 ih0.2.1
              rw [← hζ_eq'] at hend
              have hLheq : relLh ρ (relKappa ρ ζ) = relLh ρ (relKappa ρ (ρ * q₀)) + ρ := by
                rw [hend.2.1, relLh_eq_of_isLh hend.2.2.2.1]
              rw [hLheq]
              have hρ_lt : ρ < ρ * (ω : O) ^ β := by
                calc ρ = ρ * 1 := (mul_one ρ).symm
                  _ < ρ * (ω : O) ^ β := (mul_lt_mul_iff_right₀ hρ.pos).2
                      (by calc (1 : O) = (ω : O) ^ (0 : O) := (Ordinal.opow_zero _).symm
                            _ < (ω : O) ^ β := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hβ0)
              exact hAddInd.2 _ _ (ihζ _ hlt0 (hlt0.trans hζ)) hρ_lt
            · have hq_lt : q < (ω : O) ^ β := (mul_lt_mul_iff_right₀ hρ.pos).1 (hζ_eq ▸ hζ)
              rcases limit_cnf_last_term q hqlim with ⟨β', hβ'0, hq_eq⟩ | ⟨q₀, β', hβ'0, hq₀_lt, hpow'_lt, hq_eq⟩
              · have hβ'_lt : β' < β :=
                  (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 (hq_eq ▸ hq_lt)
                have hζ_pow : ζ = ρ * (ω : O) ^ β' := hζ_eq.trans (congrArg (ρ * ·) hq_eq)
                have hLh' := rel_second_recurrence hρ (hζ_pow ▸ hEpsζ)
                have hκ' := ih β' hβ'_lt (hζ_pow ▸ hEpsζ)
                have hβ'_lt_α : β' < ρ * (ω : O) ^ β :=
                  ((Ordinal.right_le_opow β' Ordinal.one_lt_omega0).trans
                    (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.2 hρ.pos))).trans_lt
                    (hζ_pow ▸ hζ)
                have hβ'_lt_ζ : β' < ζ := by rw [hζ_pow]; exact hEpsζ β' (by
                  rw [hζ_pow]
                  exact (Ordinal.right_le_opow β' Ordinal.one_lt_omega0).trans
                    (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.2 hρ.pos)))
                rw [hζ_pow, hLh', hκ']
                exact hAddInd.2 _ _ (hζ_pow ▸ hζ) (ihζ β' hβ'_lt_ζ hβ'_lt_α)
              · have hζ_add : ζ = ρ * (q₀ + (ω : O) ^ β') := hζ_eq.trans (congrArg (ρ * ·) hq_eq)
                have h1_lt : (1 : O) < (ω : O) ^ β' := by
                  calc (1 : O) = (ω : O) ^ (0 : O) := (Ordinal.opow_zero _).symm
                    _ < (ω : O) ^ β' := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hβ'0
                have hρq₀_lt : ρ * q₀ < ζ :=
                  ((mul_lt_mul_iff_right₀ hρ.pos).2 hq₀_lt).trans_eq hζ_eq.symm
                have hρq₀1_lt : ρ * (q₀ + 1) < ζ := by
                  rw [hζ_add]; exact (mul_lt_mul_iff_right₀ hρ.pos).2 ((add_lt_add_iff_left q₀).2 h1_lt)
                have hρpow'_lt : ρ * (ω : O) ^ β' < ζ :=
                  ((mul_lt_mul_iff_right₀ hρ.pos).2 hpow'_lt).trans_eq hζ_eq.symm
                have ih_q₀ := master_below_relEps hρ _ (belowRelEps_of_le hEpsζ hρq₀_lt.le)
                have ih_pow := master_below_relEps hρ _ (belowRelEps_of_le hEpsζ hρpow'_lt.le)
                have hsh_lh := relLh_mul_add_opow_shift hρ hβ'0 ih_q₀.1 ih_q₀.2.1 ih_pow.1 ih_pow.2.1
                rw [hζ_add, hsh_lh.1]
                have h1 : relKappa ρ (ρ * (q₀ + 1)) < ρ * (ω : O) ^ β :=
                  (relKappa_le_relLh hρ.pos (master_below_relEps hρ _
                    (belowRelEps_of_le hEpsζ hρq₀1_lt.le)).2.1).trans_lt
                    (ihζ _ hρq₀1_lt (hρq₀1_lt.trans hζ))
                exact hAddInd.2 _ _ h1 (ihζ _ hρpow'_lt (hρpow'_lt.trans hζ))
          · have hlt0 : ρ * (ζ / ρ) < ζ :=
              (lt_add_of_pos_right (ρ * (ζ / ρ)) hr_pos).trans_eq hdiv
            have ih0 := master_below_relEps hρ _ (belowRelEps_of_le hEpsζ hlt0.le)
            have hint := relKappa_cell_interior hρ ih0.1 ih0.2.1 (rem ρ ζ) hr_pos (rem_lt hρ.pos ζ)
            rw [hdiv] at hint
            have hLheq : relLh ρ (relKappa ρ ζ) = relLh ρ (relKappa ρ (ρ * (ζ / ρ))) + rem ρ ζ := by
              rw [hint.2.1, relLh_eq_of_isLh hint.2.2.2.1]
            rw [hLheq]
            have hrem_lt : rem ρ ζ < ρ * (ω : O) ^ β :=
              (rem_lt hρ.pos ζ).trans_le (le_mul_of_one_le_right zero_le
                (Order.one_le_iff_pos.2 (Ordinal.opow_pos β Ordinal.omega0_pos)))
            exact hAddInd.2 _ _ (ihζ _ hlt0 (hlt0.trans hζ)) hrem_lt
      have hbη := (master_below_relEps hρ η.1 (belowRelEps_of_le hEps η.2.le)).2.1
      exact ((relKappa_le_relLh hρ.pos hbη).trans_lt (hlt_all η.1 η.2)).le

/-- **Concrete Corollary (`β < ρ`)**: For any `AddIndec ρ` and `β < ρ` with
`BelowRelEps ρ (ρ * ω^β)`, `relLh ρ (ρ * ω^β) = ρ * ω^β + β`. -/
theorem relLh_mul_opow_of_lt_rho {ρ β : O} (hρ : AddIndec ρ) (hβ : β < ρ)
    (hEps : BelowRelEps ρ (ρ * (ω : O) ^ β)) :
    relLh ρ (ρ * (ω : O) ^ β) = ρ * (ω : O) ^ β + β := by
  have hsr := rel_second_recurrence hρ hEps
  have hκ := relKappa_mul_opow_eq hρ β hEps
  have hlt := relKappa_of_lt_rho hρ hβ
  rw [hκ, hlt.2.1, relLh_eq_of_isLh hlt.2.2.1] at hsr
  exact hsr

/-- **Concrete Corollary (`β = ρ`)**: For any `AddIndec ρ` with `BelowRelEps ρ (ρ * ω^ρ)`,
`relLh ρ (ρ * ω^ρ) = ρ * ω^ρ + ρ`. -/
theorem relLh_mul_opow_rho {ρ : O} (hρ : AddIndec ρ)
    (hEps : BelowRelEps ρ (ρ * (ω : O) ^ ρ)) :
    relLh ρ (ρ * (ω : O) ^ ρ) = ρ * (ω : O) ^ ρ + ρ := by
  have hsr := rel_second_recurrence hρ hEps
  have hκ := relKappa_mul_opow_eq hρ ρ hEps
  have hρ_eq := relKappa_rho hρ
  rw [hκ, hρ_eq.2.1, relLh_eq_of_isLh hρ_eq.2.2.1] at hsr
  exact hsr

end RelativeSecondRecurrence

/-! ### 7. `R1Calculator` `< ε₀` Numerical Corroborations (`ρ = 1`, `by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def n0 : NONote := ⟨ONote.zero, by decide⟩
private def n1 : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def n2 : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def n3 : NONote := ⟨ONote.oadd ONote.zero 3 ONote.zero, by decide⟩
private def nω : NONote := ⟨ONote.oadd n1.val 1 ONote.zero, by decide⟩
private def nω1 : NONote := ⟨ONote.oadd n1.val 1 n1.val, by decide⟩
private def nω2 : NONote := ⟨ONote.oadd n1.val 1 n2.val, by decide⟩
private def nωSq : NONote := ⟨ONote.oadd n2.val 1 ONote.zero, by decide⟩
private def nωSq2 : NONote := ⟨ONote.oadd n2.val 1 n2.val, by decide⟩
private def nωCub : NONote := ⟨ONote.oadd n3.val 1 ONote.zero, by decide⟩
private def nωCub3 : NONote := ⟨ONote.oadd n3.val 1 n3.val, by decide⟩
private def nωPowω : NONote := ⟨ONote.oadd nω.val 1 ONote.zero, by decide⟩
private def nωPowωEnd : NONote := ⟨ONote.oadd nω.val 1 nω1.val, by decide⟩
private def nωPowω1 : NONote := ⟨ONote.oadd nω1.val 1 ONote.zero, by decide⟩
private def nωPowω1End : NONote := ⟨ONote.oadd nω1.val 1 nω2.val, by decide⟩
private def nShift : NONote := ⟨ONote.oadd n2.val 1 nω.val, by decide⟩
private def nShiftEnd : NONote := ⟨ONote.oadd n2.val 1 nω1.val, by decide⟩

theorem r1_check_omega : endpoint nω.val = nω1.val := by decide
theorem r1_check_omega_sq : endpoint nωSq.val = nωSq2.val := by decide
theorem r1_check_omega_cub : endpoint nωCub.val = nωCub3.val := by decide
theorem r1_check_omega_pow_omega : endpoint nωPowω.val = nωPowωEnd.val := by decide
theorem r1_check_omega_pow_omega1 : endpoint nωPowω1.val = nωPowω1End.val := by decide
theorem r1_check_shifted_omegaSq_plus_omega : endpoint nShift.val = nShiftEnd.val := by decide
theorem r1_check_interval_omegaPowω : intervalCheck nωPowω nωPowωEnd = true := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.RelativeKappaWallRecurrence

#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.relKappa_zero
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.relKappa_succ
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.relKappa_limit
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.relKappa_cell_interior
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.relKappa_cell_endpoint
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.relKappa_dvd_iff
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.relKappa_add_of_dvd_wall
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.relLh_mul_add_opow_shift
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.exists_smaller_component_ge_of_relWitnessed
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.rel1_opow_reach_succ_of_lt
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.relLh_sub_relKappa_strictMono
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.relLh_le_relLh_sub_relKappa
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.master_below_relEps
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.rel_second_recurrence
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.rel_second_recurrence_add
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.relKappa_mul_opow_eq
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.relLh_mul_opow_of_lt_rho
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.relLh_mul_opow_rho
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.r1_check_omega_pow_omega
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.r1_check_omega_pow_omega1
#print axioms LogicUnity.CrossRepo.RelativeKappaWallRecurrence.r1_check_shifted_omegaSq_plus_omega
