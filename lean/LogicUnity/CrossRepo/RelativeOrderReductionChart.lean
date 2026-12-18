import LogicUnity.CrossRepo.RelativeRowTwoFirstEpsilon
import LogicUnity.CrossRepo.DotWilkenHeightRelativeComponents

/-! # The relative chart: arithmetic

Relative analogue of `DotWilkenHeightChart`.  Fix a base `ρ`, a relative index `α` with
`HasRelKappa ρ α` (link 2), `κ := κ^ρ_α = relKappa ρ α`, and a start point `ν`.  The chart

  `rchart ρ α ν x = ν + κ · (x / α) + κ^ρ_{x % α}`

sends the source point `α·q + r` (`r < α`) to the point at offset `κ^ρ_r` of the `q`-th `κ`-cell
above `ν`.  Its lower adjoint `rlow ρ α ν z = α·q + ridx(t)` for `z = ν + κ·q + t`, `t < κ`,
where `ridx ρ t` is the relative index of the `≤₁`-root of `t`.

Results: `ridx` laws (`relKappa_ridx`, `ridx_relKappa`, `ridx_mono`, `lt_relKappa_of_ridx_lt`),
`lex_lt` (lexicographic order of cells), `rchart_mul_add`, `rlow_rchart`, `rchart_rlow_le`,
`rlow_mono`, `rchart_strictMono`, `rchart_le_iff` (the adjunction). -/

namespace LogicUnity.CrossRepo.RelativeOrderReductionChart

open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel1_refl rel2_le_rel1)
open RnKappaIndex (Min1 IsLh IsKappaIndex)
open LogicUnity.CrossRepo.RelativeKappaWallRecurrence (HasRelKappa relKappa relLh relKappa_spec
  relKappa_min1 hasRelKappa_of_lt relKappa_strictMono relKappa_mono relKappa_le_relLh
  relLh_lt_relKappa_of_lt relKappa_eq_of_isKappaIndex exists_isKappaIndex_of_min1
  boundedReach_of_lt_hasRelKappa relLh_spec relKappa_zero isKappaIndex_iff_relativeIndex)
open LogicUnity.CrossRepo.DotWilkenHeight (relRoot relRoot_reaches relRoot_le relRoot_minimal
  relative_first_between)

/-! ### The index of the component of a point -/

/-- The relative index of the `≤₁`-root of `t`. -/
noncomputable def ridx (ρ t : O) : O :=
  if h : ∃ ξ, ξ ≤ relRoot ρ t ∧ IsKappaIndex (rel1 ρ) (relRoot ρ t) ξ then Classical.choose h
  else 0

variable {ρ : O}

theorem ridx_spec (p : 0 < ρ) (t : O) : IsKappaIndex (rel1 ρ) (relRoot ρ t) (ridx ρ t) := by
  have h := exists_isKappaIndex_of_min1 (relRoot_minimal p (b := t))
  simp only [ridx, dif_pos h]
  exact (Classical.choose_spec h).2

theorem ridx_has (p : 0 < ρ) (t : O) : HasRelKappa ρ (ridx ρ t) := ⟨_, ridx_spec p t⟩

theorem relKappa_ridx (p : 0 < ρ) (t : O) : relKappa ρ (ridx ρ t) = relRoot ρ t :=
  relKappa_eq_of_isKappaIndex (ridx_spec p t)

theorem relKappa_ridx_le (p : 0 < ρ) (t : O) : relKappa ρ (ridx ρ t) ≤ t := by
  rw [relKappa_ridx p]; exact rel1_le (relRoot_reaches ρ t)

theorem rel1_relKappa_ridx (p : 0 < ρ) (t : O) : rel1 ρ (relKappa ρ (ridx ρ t)) t := by
  rw [relKappa_ridx p]; exact relRoot_reaches ρ t

theorem relRoot_of_min1 {k : O} (m : Min1 (rel1 ρ) k) : relRoot ρ k = k := by
  apply le_antisymm (relRoot_le (rel1_refl _ _))
  by_contra h
  exact m _ (lt_of_not_ge h) (relRoot_reaches ρ k)

theorem isKappaIndex_index_unique {k ξ₁ ξ₂ : O} (h₁ : IsKappaIndex (rel1 ρ) k ξ₁)
    (h₂ : IsKappaIndex (rel1 ρ) k ξ₂) : ξ₁ = ξ₂ := by
  have e₁ := (isKappaIndex_iff_relativeIndex.1 h₁).2
  have e₂ := (isKappaIndex_iff_relativeIndex.1 h₂).2
  exact Ordinal.lift_inj.1 (e₁.symm.trans e₂)

theorem ridx_relKappa (p : 0 < ρ) {r : O} (hr : HasRelKappa ρ r) : ridx ρ (relKappa ρ r) = r := by
  have s := ridx_spec p (relKappa ρ r)
  rw [relRoot_of_min1 (relKappa_min1 hr)] at s
  exact isKappaIndex_index_unique s (relKappa_spec hr)

theorem relRoot_mono {t₁ t₂ : O} (h : t₁ ≤ t₂) : relRoot ρ t₁ ≤ relRoot ρ t₂ := by
  by_contra hc
  have lt := lt_of_not_ge hc
  have r : rel1 ρ (relRoot ρ t₂) t₁ :=
    relative_first_between (lt.le.trans (rel1_le (relRoot_reaches ρ t₁))) h (relRoot_reaches ρ t₂)
  exact lt.not_ge (relRoot_le r)

theorem ridx_mono (p : 0 < ρ) {t₁ t₂ : O} (h : t₁ ≤ t₂) : ridx ρ t₁ ≤ ridx ρ t₂ := by
  by_contra hc
  have lt := relKappa_strictMono (ridx_has p t₁) (lt_of_not_ge hc)
  rw [relKappa_ridx p, relKappa_ridx p] at lt
  exact lt.not_ge (relRoot_mono h)

theorem lt_relKappa_of_ridx_lt (p : 0 < ρ) {t r : O} (hr : HasRelKappa ρ r)
    (h : ridx ρ t < r) : t < relKappa ρ r := by
  have hb := boundedReach_of_lt_hasRelKappa hr h
  have L := relLh_spec p hb
  have tle : t ≤ relLh ρ (relKappa ρ (ridx ρ t)) := L.2 (rel1_relKappa_ridx p t)
  exact tle.trans_lt (relLh_lt_relKappa_of_lt p hr h)

theorem ridx_lt_of_lt_relKappa (p : 0 < ρ) {t r : O} (hr : HasRelKappa ρ r)
    (h : t < relKappa ρ r) : ridx ρ t < r := by
  by_contra hc
  have := relKappa_mono (ridx_has p t) (not_lt.1 hc)
  exact (h.trans_le this).not_ge (relKappa_ridx_le p t)

theorem ridx_zero (p : 0 < ρ) : ridx ρ 0 = 0 := by
  have := ridx_relKappa p (RelativeKappaWallRecurrence.hasRelKappa_zero ρ)
  rwa [relKappa_zero] at this

/-! ### Cells -/

theorem lex_lt {v k q q' t t' : O} (kp : 0 < k) (tk : t < k) (tk' : t' < k) :
    v + k * q + t < v + k * q' + t' ↔ q < q' ∨ (q = q' ∧ t < t') := by
  constructor
  · intro h
    rcases lt_trichotomy q q' with lt | rfl | gt
    · exact Or.inl lt
    · exact Or.inr ⟨rfl, (add_lt_add_iff_left _).1 h⟩
    · exact ((DotWilkenHeight.cell_order (v := v) (s := t) kp tk' gt).not_gt h).elim
  · rintro (lt | ⟨rfl, lt⟩)
    · exact DotWilkenHeight.cell_order kp tk lt
    · exact (add_lt_add_iff_left _).2 lt

theorem lex_eq {v k q q' t t' : O} (tk : t < k) (tk' : t' < k)
    (h : v + k * q + t = v + k * q' + t') : q = q' ∧ t = t' := by
  have c := DotWilkenHeight.chart_coords (v := v) (q := q) tk
  have c' := DotWilkenHeight.chart_coords (v := v) (q := q') tk'
  rw [h] at c
  exact ⟨c.1.symm.trans c'.1, c.2.symm.trans c'.2⟩

theorem cell_split {v k z : O} (vz : v ≤ z) :
    v + k * ((z - v) / k) + (z - v) % k = z := by
  rw [add_assoc, Ordinal.div_add_mod, Ordinal.add_sub_cancel_of_le vz]

theorem cell_coords {v k q t : O} (tk : t < k) :
    (v + k * q + t - v) / k = q ∧ (v + k * q + t - v) % k = t :=
  DotWilkenHeight.chart_coords (v := v) tk

/-! ### The chart and its lower adjoint -/

/-- The relative chart `x = α q + r ↦ ν + κ q + κ_r`. -/
noncomputable def rchart (ρ α ν x : O) : O :=
  ν + relKappa ρ α * (x / α) + relKappa ρ (x % α)

/-- Its lower adjoint `ν + κ q + t ↦ α q + ridx t`. -/
noncomputable def rlow (ρ α ν z : O) : O :=
  α * ((z - ν) / relKappa ρ α) + ridx ρ ((z - ν) % relKappa ρ α)

variable {α ν : O}

theorem kappa_pos (hk : HasRelKappa ρ α) (ap : 0 < α) : 0 < relKappa ρ α := by
  have := relKappa_strictMono hk ap
  rwa [relKappa_zero] at this

theorem small_kappa (hk : HasRelKappa ρ α) {r : O} (hr : r < α) : relKappa ρ r < relKappa ρ α :=
  relKappa_strictMono hk hr

theorem mul_add_coords (q : O) {r : O} (hr : r < α) :
    (α * q + r) / α = q ∧ (α * q + r) % α = r := by
  have e := RnCarlson2016Part1Sec2.div_rem_unique hr (rfl : α * q + r = α * q + r)
  exact ⟨e.1.symm, e.2.symm⟩

theorem rchart_mul_add (q : O) {r : O} (hr : r < α) :
    rchart ρ α ν (α * q + r) = ν + relKappa ρ α * q + relKappa ρ r := by
  rw [rchart, (mul_add_coords q hr).1, (mul_add_coords q hr).2]

theorem rchart_base_le (x : O) : ν ≤ rchart ρ α ν x :=
  le_self_add.trans (le_self_add : ν + relKappa ρ α * (x / α) ≤ _)

theorem rchart_eq (ap : 0 < α) (x : O) :
    rchart ρ α ν x = ν + relKappa ρ α * (x / α) + relKappa ρ (x % α) := rfl

theorem mod_lt' (ap : 0 < α) (x : O) : x % α < α := Ordinal.mod_lt x ap.ne'

theorem rlow_cell (p : 0 < ρ) (hk : HasRelKappa ρ α) {q t : O} (tk : t < relKappa ρ α) :
    rlow ρ α ν (ν + relKappa ρ α * q + t) = α * q + ridx ρ t := by
  have c := cell_coords (v := ν) (q := q) tk
  simp only [rlow, c.1, c.2]

theorem rlow_rchart (p : 0 < ρ) (hk : HasRelKappa ρ α) (ap : 0 < α) (x : O) :
    rlow ρ α ν (rchart ρ α ν x) = x := by
  have r := mod_lt' ap x
  rw [rchart, rlow_cell p hk (small_kappa hk r),
    ridx_relKappa p (hasRelKappa_of_lt hk r), Ordinal.div_add_mod]

theorem ridx_lt (p : 0 < ρ) (hk : HasRelKappa ρ α) {t : O} (tk : t < relKappa ρ α) :
    ridx ρ t < α :=
  ridx_lt_of_lt_relKappa p hk tk

theorem rlow_split (p : 0 < ρ) (hk : HasRelKappa ρ α) (ap : 0 < α) (z : O) :
    rlow ρ α ν z / α = (z - ν) / relKappa ρ α ∧
    rlow ρ α ν z % α = ridx ρ ((z - ν) % relKappa ρ α) :=
  mul_add_coords _ (ridx_lt p hk (Ordinal.mod_lt (z - ν) (kappa_pos hk ap).ne'))

theorem rchart_rlow (p : 0 < ρ) (hk : HasRelKappa ρ α) (ap : 0 < α) {z : O} (νz : ν ≤ z) :
    rchart ρ α ν (rlow ρ α ν z) =
      ν + relKappa ρ α * ((z - ν) / relKappa ρ α) +
        relKappa ρ (ridx ρ ((z - ν) % relKappa ρ α)) := by
  have t := ridx_lt p hk (Ordinal.mod_lt (z - ν) (kappa_pos hk ap).ne')
  rw [rlow, rchart_mul_add _ t]

theorem rchart_rlow_le (p : 0 < ρ) (hk : HasRelKappa ρ α) (ap : 0 < α) {z : O} (νz : ν ≤ z) :
    rchart ρ α ν (rlow ρ α ν z) ≤ z := by
  rw [rchart_rlow p hk ap νz]
  conv_rhs => rw [← cell_split (v := ν) (k := relKappa ρ α) νz]
  exact (add_le_add_iff_left _).2 (relKappa_ridx_le p _)

theorem rchart_strictMono (hk : HasRelKappa ρ α) (ap : 0 < α) : StrictMono (rchart ρ α ν) := by
  intro x y xy
  have kp := kappa_pos hk ap
  rw [rchart, rchart]
  have xs := small_kappa hk (mod_lt' ap x)
  have ys := small_kappa hk (mod_lt' ap y)
  apply (lex_lt kp xs ys).2
  have := (lex_lt (v := 0) (q := x / α) (q' := y / α) ap (mod_lt' ap x) (mod_lt' ap y)).1
    (by simpa only [zero_add, Ordinal.div_add_mod] using xy)
  rcases this with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, relKappa_strictMono (hasRelKappa_of_lt hk (mod_lt' ap y)) h'⟩

theorem rlow_mono (p : 0 < ρ) (hk : HasRelKappa ρ α) (ap : 0 < α) {z₁ z₂ : O}
    (νz : ν ≤ z₁) (h : z₁ ≤ z₂) : rlow ρ α ν z₁ ≤ rlow ρ α ν z₂ := by
  have kp := kappa_pos hk ap
  have νz₂ := νz.trans h
  set k := relKappa ρ α
  have s₁ := cell_split (v := ν) (k := k) νz
  have s₂ := cell_split (v := ν) (k := k) νz₂
  have t₁ := Ordinal.mod_lt (z₁ - ν) kp.ne'
  have t₂ := Ordinal.mod_lt (z₂ - ν) kp.ne'
  rcases h.lt_or_eq with lt | rfl
  · rw [← s₁, ← s₂] at lt
    rcases (lex_lt kp t₁ t₂).1 lt with q | ⟨q, tt⟩
    · apply le_of_lt
      rw [rlow, rlow]
      have := (lex_lt (v := 0) ap (ridx_lt p hk t₁) (ridx_lt p hk t₂)).2 (Or.inl q)
      simpa only [zero_add] using this
    · rw [rlow, rlow, q]
      exact (add_le_add_iff_left _).2 (ridx_mono p tt.le)
  · exact le_rfl

/-- **Adjunction.** For `ν ≤ z`: `rchart x ≤ z ↔ x ≤ rlow z`. -/
theorem rchart_le_iff (p : 0 < ρ) (hk : HasRelKappa ρ α) (ap : 0 < α) {x z : O} (νz : ν ≤ z) :
    rchart ρ α ν x ≤ z ↔ x ≤ rlow ρ α ν z := by
  constructor
  · intro h
    have := rlow_mono p hk ap (ν := ν) (rchart_base_le x) h
    rwa [rlow_rchart p hk ap] at this
  · intro h
    exact ((rchart_strictMono hk ap).monotone h).trans (rchart_rlow_le p hk ap νz)

end LogicUnity.CrossRepo.RelativeOrderReductionChart

#print axioms LogicUnity.CrossRepo.RelativeOrderReductionChart.ridx_relKappa
#print axioms LogicUnity.CrossRepo.RelativeOrderReductionChart.lt_relKappa_of_ridx_lt
#print axioms LogicUnity.CrossRepo.RelativeOrderReductionChart.rlow_rchart
#print axioms LogicUnity.CrossRepo.RelativeOrderReductionChart.rchart_strictMono
#print axioms LogicUnity.CrossRepo.RelativeOrderReductionChart.rchart_le_iff
