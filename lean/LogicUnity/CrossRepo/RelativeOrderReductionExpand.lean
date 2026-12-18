import LogicUnity.CrossRepo.RelativeOrderReductionChart
import LogicUnity.CrossRepo.DotWilkenHeightUpPrep

/-! # Relative order reduction, first row, expand direction

Setting: base `ρ`, source base `α` with `κ := κ^ρ_α`, Carlson's Theorem 8.1 at `κ`
(`RelSmallIntervals ρ κ`), the divisibility law `dvd1` of the component, and a block start `ν`
(a `≤₂`-minimal multiple of `κ` reaching `L`, with `ν ≤₂ δ` for the multiples `δ` of `κ` in its
block `[ν, M]`).  `l := rchart ρ α ν`.

`chart_first_expand`: if `rel1 α a b` (`0 < a < b`, `l b ≤ M`) and the two structures agree
under `l` on all pairs below `b` (`RelBelowAgreement`), then `rel1 ρ (l a) (l b)`.

Proof: a target configuration is lowered to a source configuration (`rlow` and the `α`-floors),
the source pull `h` is lifted cellwise (`ν + κ q + t ↦ ν + κ q' + t` where `h (α q) = α q'`),
and the lift is checked to be a `ρ`-covering: inside a cell by Theorem 8.1(2); across cells only
cell bases are sources (`dvd1` and Theorem 8.1(1)), and a base reaches `ν + κ q + t` iff it reaches
the chart point `ν + κ q + κ_{ridx t}`, where the agreement below `b` and the source cover apply;
points below `ν` by the interval law and `≤₂`-minimality of `ν`. -/

namespace LogicUnity.CrossRepo.RelativeOrderReductionExpand

open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O Cover Pull rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le rel1_refl
  rel2_le_rel1)
open RnKappaIndex (Min1 IsLh)
open RnCarlson2016Part1Sec2
open LogicUnity.CrossRepo.RelativeKappaWallRecurrence (HasRelKappa relKappa hasRelKappa_of_lt
  relKappa_zero)
open LogicUnity.CrossRepo.DotWilkenHeight (rel2_refl relative_first_between relative_first_trans
  relative_fOp_shift_grid relative_fOp_below_grid no_dvd_in_cell cover_pin_rem rhoPin splitFin)
open LogicUnity.CrossRepo.RelativeMinShift (rel1_zero_eq)
open LogicUnity.CrossRepo.RelativeRowTwoLaws (Min2 no_rel2_into_reach_of_min2)
open LogicUnity.CrossRepo.RelativeRowTwoSkeleton (RelSmallIntervals)
open LogicUnity.CrossRepo.RelativeOrderReductionChart

/-- Agreement of the source rows `rel_k α` with the target rows `rel_k ρ` under the chart, on
pairs below `b` with positive first entry. -/
def RelBelowAgreement (ρ α ν b : O) : Prop :=
  ∀ x y, 0 < x → x < b → y < b →
    (rel1 α x y ↔ rel1 ρ (rchart ρ α ν x) (rchart ρ α ν y)) ∧
    (rel2 α x y ↔ rel2 ρ (rchart ρ α ν x) (rchart ρ α ν y))

/-- The data of a block start `ν` with block top `M`, inside a component with reach `L`. -/
structure BlockStart (ρ κ L ν M : O) : Prop where
  dvd : κ ∣ ν
  le : ν ≤ M
  top : M ≤ L
  reach : ∀ y, ν ≤ y → y ≤ L → rel1 ρ ν y
  min2 : Min2 ρ ν
  second : ∀ δ, ν ≤ δ → δ ≤ M → κ ∣ δ → rel2 ρ ν δ

/-- The hypotheses on the base side. -/
structure ChartHyp (ρ α : O) : Prop where
  p : 0 < ρ
  hk : HasRelKappa ρ α
  ap : 0 < α
  rk : ρ ∣ relKappa ρ α
  T : RelSmallIntervals ρ (relKappa ρ α)
  dvd1 : ∀ {δ δ' : O}, relKappa ρ α ∣ δ → rel1 ρ δ' δ → relKappa ρ α ∣ δ'

variable {ρ α : O}

theorem lex_chart_lt (C : ChartHyp ρ α) {ν c₁ t₁ c₂ t₂ : O} (t₁k : t₁ < relKappa ρ α)
    (t₂k : t₂ < relKappa ρ α) (h : α * c₁ + ridx ρ t₁ < α * c₂ + ridx ρ t₂) :
    ν + relKappa ρ α * c₁ + t₁ < ν + relKappa ρ α * c₂ + t₂ := by
  have kp := kappa_pos C.hk C.ap
  have L := (lex_lt (v := 0) (q := c₁) (q' := c₂) C.ap (ridx_lt C.p C.hk t₁k)
    (ridx_lt C.p C.hk t₂k)).1 (by simpa only [zero_add] using h)
  apply (lex_lt kp t₁k t₂k).2
  rcases L with c | ⟨e, r⟩
  · exact Or.inl c
  · exact Or.inr ⟨e, (lt_relKappa_of_ridx_lt C.p (ridx_has C.p t₂) r).trans_le
      (relKappa_ridx_le C.p t₂)⟩

theorem lt_rchart (C : ChartHyp ρ α) {ν c t x : O} (tk : t < relKappa ρ α)
    (h : α * c + ridx ρ t < x) : ν + relKappa ρ α * c + t < rchart ρ α ν x := by
  have xr := mod_lt' C.ap x
  rw [rchart]
  apply lex_chart_lt C tk (small_kappa C.hk xr)
  rwa [ridx_relKappa C.p (hasRelKappa_of_lt C.hk xr), Ordinal.div_add_mod]

theorem cell_root (C : ChartHyp ρ α) {δ t : O} (κδ : relKappa ρ α ∣ δ) (tk : t < relKappa ρ α) :
    rel1 ρ (δ + relKappa ρ (ridx ρ t)) (δ + t) := by
  rcases eq_zero_or_pos (relKappa ρ (ridx ρ t)) with k0 | kp
  · have r := rel1_relKappa_ridx C.p t
    rw [k0] at r ⊢
    rw [rel1_zero_eq C.p r]
    exact rel1_refl _ _
  · exact (C.T.shift δ κδ _ t kp (relKappa_ridx_le C.p t) tk.le).1.2 (rel1_relKappa_ridx C.p t)

theorem mul_dvd_of {κ ν q : O} (d : κ ∣ ν) : κ ∣ ν + κ * q := by
  obtain ⟨c, rfl⟩ := d
  exact ⟨c + q, by rw [mul_add]⟩

/-- **First row, expand direction.** -/
theorem chart_first_expand (C : ChartHyp ρ α) {L ν M : O}
    (S : BlockStart ρ (relKappa ρ α) L ν M) {a b : O} (a0 : 0 < a) (ab : a < b)
    (bM : rchart ρ α ν b ≤ M) (H : RelBelowAgreement ρ α ν b) (r : rel1 α a b) :
    rel1 ρ (rchart ρ α ν a) (rchart ρ α ν b) := by
  classical
  have p := C.p
  have hk := C.hk
  have ap := C.ap
  set κ := relKappa ρ α with hκ
  have kp : 0 < κ := kappa_pos hk ap
  set l := rchart ρ α ν with hl
  have lm : StrictMono l := rchart_strictMono hk ap
  have ρν : ρ ∣ ν := dvd_trans C.rk S.dvd
  refine rel1_spec.2 ⟨lm.monotone ab.le, ?_⟩
  intro XT YT xa yb cl
  -- target configuration
  let F := XT ∪ YT
  have Flb : ∀ z ∈ F, z < l b := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact (xa z h).trans (lm ab)
    · exact (yb z h).2
  let q (z : O) : O := (z - ν) / κ
  let t (z : O) : O := (z - ν) % κ
  have tk (z : O) : t z < κ := Ordinal.mod_lt _ kp.ne'
  have split (z : O) (νz : ν ≤ z) : ν + κ * q z + t z = z := cell_split νz
  let low (z : O) : O := rlow ρ α ν z
  let fl (z : O) : O := α * q z
  have lowe (z : O) : low z = α * q z + ridx ρ (t z) := rfl
  have lowlt (z : O) (νz : ν ≤ z) (zb : z < l b) : low z < b := by
    by_contra hc
    exact zb.not_ge ((rchart_le_iff p hk ap νz).2 (not_lt.1 hc))
  have lowa (z : O) (νz : ν ≤ z) (zb : z < l a) : low z < a := by
    by_contra hc
    exact zb.not_ge ((rchart_le_iff p hk ap νz).2 (not_lt.1 hc))
  have alow (z : O) (νz : ν ≤ z) (az : l a ≤ z) : a ≤ low z := (rchart_le_iff p hk ap νz).1 az
  have fl_le (z : O) : fl z ≤ low z := le_self_add
  -- source configuration
  let Fb := F.filter (ν ≤ ·)
  let Sset := Fb.image low ∪ Fb.image fl
  have Smem (s : O) (hs : s ∈ Sset) : ∃ z ∈ Fb, s = low z ∨ s = fl z := by
    rcases Finset.mem_union.mp hs with h | h
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h; exact ⟨z, hz, Or.inl rfl⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h; exact ⟨z, hz, Or.inr rfl⟩
  have lowS (z : O) (hz : z ∈ Fb) : low z ∈ Sset :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
  have flS (z : O) (hz : z ∈ Fb) : fl z ∈ Sset :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
  have Fbm (z : O) (hz : z ∈ F) (νz : ν ≤ z) : z ∈ Fb := Finset.mem_filter.mpr ⟨hz, νz⟩
  have Fbν (z : O) (hz : z ∈ Fb) : ν ≤ z := (Finset.mem_filter.mp hz).2
  have FbF (z : O) (hz : z ∈ Fb) : z ∈ F := (Finset.mem_filter.mp hz).1
  have Sb (s : O) (hs : s ∈ Sset) : s < b := by
    obtain ⟨z, hz, e | e⟩ := Smem s hs <;> rw [e]
    · exact lowlt z (Fbν z hz) (Flb z (FbF z hz))
    · exact (fl_le z).trans_lt (lowlt z (Fbν z hz) (Flb z (FbF z hz)))
  have flcoords (z : O) : (fl z) / α = q z ∧ fl z % α = 0 := by
    have := mul_add_coords (α := α) (q z) ap
    simpa only [add_zero] using this
  have lowcoords (z : O) : low z / α = q z ∧ low z % α = ridx ρ (t z) :=
    mul_add_coords (q z) (ridx_lt p hk (tk z))
  have Scl : IsRhoClosed α (↑Sset : Set O) := by
    apply (lemma_2_2_3_f0 ap).2
    intro s hs
    obtain ⟨z, hz, e | e⟩ := Smem s hs <;> rw [e, fOp_zero]
    · rw [(lowcoords z).1]; exact flS z hz
    · rw [(flcoords z).1]; exact flS z hz
  let X := Sset.filter (· < a)
  let Y := Sset.filter (a ≤ ·)
  have XY : X ∪ Y = Sset := splitFin Sset a
  obtain ⟨h, hC, hxy, hya, -⟩ := (rel1_spec.1 r).2 X Y
    (fun s hs => (Finset.mem_filter.mp hs).2)
    (fun s hs => ⟨(Finset.mem_filter.mp hs).2, Sb s (Finset.mem_filter.mp hs).1⟩)
    (by rw [XY]; exact Scl)
  have inXY (s : O) (hs : s ∈ Sset) : s ∈ X ∪ Y := XY ▸ hs
  have hfix (s : O) (hs : s ∈ Sset) (sa : s < a) : h s = s :=
    hC.2 s (Finset.mem_filter.mpr ⟨hs, sa⟩)
  have hY (s : O) (hs : s ∈ Sset) (as : a ≤ s) : h s < a :=
    hya s (Finset.mem_filter.mpr ⟨hs, as⟩)
  have hle (s : O) (hs : s ∈ Sset) : h s ≤ s := by
    rcases lt_or_ge s a with sa | as
    · rw [hfix s hs sa]
    · exact (hY s hs as).le.trans as
  have hb (s : O) (hs : s ∈ Sset) : h s < b := (hle s hs).trans_lt (Sb s hs)
  have hmono : StrictMonoOn h (↑Sset : Set O) := by
    have := hC.1.2.1.1; rwa [XY] at this
  have hrel (s : O) (hs : s ∈ Sset) (s' : O) (hs' : s' ∈ Sset) :
      (rel1 α s s' → rel1 α (h s) (h s')) ∧ (rel2 α s s' → rel2 α (h s) (h s')) :=
    hC.1.2.2 s (inXY s hs) s' (inXY s' hs')
  -- the cell image
  let c (z : O) : O := h (fl z) / α
  have hfl (z : O) (hz : z ∈ Fb) : h (fl z) = α * c z := by
    have P := (cover_pin_rem ap hC (inXY _ (flS z hz))).1
    have e : rhoPin α (fl z) = fl z := by
      change α * (fl z / α) = fl z
      rw [(flcoords z).1]
    rw [e] at P
    exact P.symm
  have hlow (z : O) (hz : z ∈ Fb) : h (low z) = α * c z + ridx ρ (t z) := by
    have P := cover_pin_rem ap hC (inXY _ (lowS z hz))
    have e : rhoPin α (low z) = fl z := by
      change α * (low z / α) = fl z
      rw [(lowcoords z).1]
    rw [e, hfl z hz] at P
    rw [← (lowcoords z).2, ← P.2]
    exact (Ordinal.div_add_mod (h (low z)) α).symm.trans (by rw [← P.1]; rfl)
  -- the lift
  let Hm (z : O) : O := if z < ν then z else ν + κ * c z + t z
  have Hlow (z : O) (zν : z < ν) : Hm z = z := if_pos zν
  have Hhigh (z : O) (νz : ν ≤ z) : Hm z = ν + κ * c z + t z := if_neg (not_lt.2 νz)
  have HνS (z : O) (νz : ν ≤ z) : ν ≤ Hm z := by
    rw [Hhigh z νz]; exact le_self_add.trans le_self_add
  have c_le (z : O) (hz : z ∈ Fb) : c z ≤ q z := by
    have := hle _ (flS z hz)
    rw [hfl z hz] at this
    exact (mul_le_mul_iff_right₀ ap).1 this
  have Hle (z : O) (hz : z ∈ F) : Hm z ≤ z := by
    rcases lt_or_ge z ν with zν | νz
    · rw [Hlow z zν]
    · rw [Hhigh z νz]
      conv_rhs => rw [← split z νz]
      exact add_le_add ((add_le_add_iff_left _).2
        (mul_le_mul_right (c_le z (Fbm z hz νz)) κ)) le_rfl
  have c_mono (z w : O) (hz : z ∈ Fb) (hw : w ∈ Fb) (qq : q z < q w) : c z < c w := by
    have fl_lt : fl z < fl w := (mul_lt_mul_iff_right₀ ap).2 qq
    have := hmono (flS z hz) (flS w hw) fl_lt
    rw [hfl z hz, hfl w hw] at this
    exact (mul_lt_mul_iff_right₀ ap).1 this
  have c_eq_iff (z w : O) (hz : z ∈ Fb) (hw : w ∈ Fb) : c z = c w ↔ q z = q w := by
    constructor
    · intro e
      rcases lt_trichotomy (q z) (q w) with lt | e' | gt
      · exact ((c_mono z w hz hw lt).ne e).elim
      · exact e'
      · exact ((c_mono w z hw hz gt).ne e.symm).elim
    · intro e
      have e' : fl z = fl w := by change α * q z = α * q w; rw [e]
      change h (fl z) / α = h (fl w) / α
      rw [e']
  -- chart values
  have lflow (z : O) (hz : z ∈ Fb) :
      rchart ρ α ν (h (low z)) = ν + κ * c z + relKappa ρ (ridx ρ (t z)) := by
    rw [hlow z hz]; exact rchart_mul_add _ (ridx_lt p hk (tk z))
  have lfl (z : O) (hz : z ∈ Fb) : rchart ρ α ν (h (fl z)) = ν + κ * c z := by
    rw [hfl z hz, ← add_zero (α * c z), rchart_mul_add _ ap, relKappa_zero, add_zero]
  have lowl (z : O) (νz : ν ≤ z) :
      rchart ρ α ν (low z) = ν + κ * q z + relKappa ρ (ridx ρ (t z)) :=
    rchart_mul_add _ (ridx_lt p hk (tk z))
  have fll (z : O) : rchart ρ α ν (fl z) = ν + κ * q z := by
    show rchart ρ α ν (α * q z) = _
    rw [← add_zero (α * q z), rchart_mul_add _ ap, relKappa_zero, add_zero]
  -- the zero cell is fixed
  have czero (z : O) (hz : z ∈ Fb) (q0 : q z = 0) : c z = 0 := by
    have e : fl z = 0 := by change α * q z = 0; rw [q0, mul_zero]
    have := hfix _ (flS z hz) (e ▸ a0)
    rw [e] at this
    change h (fl z) / α = 0
    rw [e, this, Ordinal.zero_div]
  -- block membership facts
  have blkL (z : O) (hz : z ∈ F) : z ≤ L := ((Flb z hz).le.trans bM).trans S.top
  have blkM (z : O) (hz : z ∈ F) : z ≤ M := (Flb z hz).le.trans bM
  have HM (w : O) (hw : w ∈ Fb) : ν + κ * c w + t w ≤ M := by
    rw [← Hhigh w (Fbν w hw)]; exact (Hle w (FbF w hw)).trans (blkM w (FbF w hw))
  have HL (w : O) (hw : w ∈ Fb) : ν + κ * c w + t w ≤ L := (HM w hw).trans S.top
  have cpos_q (z : O) (hz : z ∈ Fb) (cp : c z ≠ 0) : 0 < q z := by
    by_contra hq
    exact cp (czero z hz (le_antisymm (not_lt.1 hq) bot_le))
  have flpos (z : O) (qp : 0 < q z) : 0 < fl z := by
    simpa using (mul_lt_mul_iff_right₀ ap).2 qp
  have hflpos (z : O) (hz : z ∈ Fb) (cp : c z ≠ 0) : 0 < h (fl z) := by
    rw [hfl z hz]; simpa using (mul_lt_mul_iff_right₀ ap).2 (pos_iff_ne_zero.2 cp)
  have κdvd (x : O) : κ ∣ ν + κ * x := mul_dvd_of S.dvd
  -- a cell base and a point of the same or a later cell
  have baseRel : ∀ z ∈ Fb, ∀ w ∈ Fb, t z = 0 → (q z < q w ∨ (q z = q w ∧ 0 < t w)) →
      (rel1 ρ z w → rel1 ρ (ν + κ * c z + t z) (ν + κ * c w + t w)) ∧
      (rel2 ρ z w → rel2 ρ (ν + κ * c z + t z) (ν + κ * c w + t w)) := by
    intro z hz w hw t0 order
    have νz := Fbν z hz
    have νw := Fbν w hw
    have ez' : z = ν + κ * q z := (split z νz).symm.trans (by rw [t0, add_zero])
    have qle : q z ≤ q w := order.elim le_of_lt (fun h => h.1.le)
    rw [t0, add_zero]
    constructor
    · intro R
      by_cases c0 : c z = 0
      · rw [c0, mul_zero, add_zero]
        exact S.reach _ (le_self_add.trans le_self_add) (HL w hw)
      · have qp := cpos_q z hz c0
        have zl : z ≤ rchart ρ α ν (low w) := by
          rw [ez', lowl w νw]
          exact ((add_le_add_iff_left ν).2 (mul_le_mul_right qle κ)).trans le_self_add
        have Rw' : rel1 ρ z (rchart ρ α ν (low w)) :=
          relative_first_between zl (rchart_rlow_le p hk ap νw) R
        have IH1 := (H (fl z) (low w) (flpos z qp) (Sb _ (flS z hz)) (Sb _ (lowS w hw))).1.2
          (by rw [fll z, ← ez']; exact Rw')
        have hR := (hrel _ (flS z hz) _ (lowS w hw)).1 IH1
        have IH2 := (H (h (fl z)) (h (low w)) (hflpos z hz c0) (hb _ (flS z hz))
          (hb _ (lowS w hw))).1.1 hR
        rw [lfl z hz, lflow w hw] at IH2
        exact relative_first_trans p IH2 (cell_root C (κdvd (c w)) (tk w))
    · intro R
      have tw0 : t w = 0 := by
        by_contra tw
        have twp := pos_iff_ne_zero.2 tw
        apply C.T.noAcross (ν + κ * q w) (κdvd _) z
          (by rw [ez']; exact (add_le_add_iff_left ν).2 (mul_le_mul_right qle κ)) w
          (by conv_rhs => rw [← split w νw]
              exact lt_add_of_pos_right _ twp)
          (by conv_lhs => rw [← split w νw]
              exact (add_lt_add_iff_left _).2 (tk w)) R
      rw [tw0, add_zero]
      have ew' : w = ν + κ * q w := (split w νw).symm.trans (by rw [tw0, add_zero])
      by_cases c0 : c z = 0
      · rw [c0, mul_zero, add_zero]
        have hm := HM w hw
        rw [tw0, add_zero] at hm
        exact S.second _ le_self_add hm (κdvd _)
      · have qp := cpos_q z hz c0
        have IH1 := (H (fl z) (fl w) (flpos z qp) (Sb _ (flS z hz)) (Sb _ (flS w hw))).2.2
          (by rw [fll z, fll w, ← ez', ← ew']; exact R)
        have hR := (hrel _ (flS z hz) _ (flS w hw)).2 IH1
        have IH2 := (H _ _ (hflpos z hz c0) (hb _ (flS z hz)) (hb _ (flS w hw))).2.1 hR
        rw [lfl z hz, lfl w hw] at IH2
        exact IH2
  have blockrel : ∀ z ∈ Fb, ∀ w ∈ Fb,
      (rel1 ρ z w → rel1 ρ (ν + κ * c z + t z) (ν + κ * c w + t w)) ∧
      (rel2 ρ z w → rel2 ρ (ν + κ * c z + t z) (ν + κ * c w + t w)) := by
    intro z hz w hw
    have νz := Fbν z hz
    have νw := Fbν w hw
    have ez := split z νz
    have ew := split w νw
    suffices key : z ≤ w →
        (rel1 ρ z w → rel1 ρ (ν + κ * c z + t z) (ν + κ * c w + t w)) ∧
        (rel2 ρ z w → rel2 ρ (ν + κ * c z + t z) (ν + κ * c w + t w)) from
      ⟨fun R => (key (rel1_le R)).1 R, fun R => (key (rel2_le R)).2 R⟩
    intro zw
    have qle : q z ≤ q w := by
      by_contra hc
      have := (lex_lt (v := ν) kp (tk w) (tk z)).2 (Or.inl (lt_of_not_ge hc))
      rw [ez, ew] at this
      exact this.not_ge zw
    rcases qle.lt_or_eq with qlt | qeq
    · rcases eq_zero_or_pos (t z) with t0 | tp
      · exact baseRel z hz w hw t0 (Or.inl qlt)
      · have nd : ¬ κ ∣ z := by
          rw [← ez]
          exact no_dvd_in_cell kp (κdvd _) (lt_add_of_pos_right _ tp)
            ((add_lt_add_iff_left _).2 (tk z))
        have up1 : z ≤ ν + κ * (q z + 1) :=
          calc z = ν + κ * q z + t z := ez.symm
            _ ≤ ν + κ * q z + κ := (add_le_add_iff_left _).2 (tk z).le
            _ = ν + κ * (q z + 1) := by rw [mul_add_one, add_assoc]
        have up2 : ν + κ * (q z + 1) ≤ w := by
          rw [← ew]
          exact ((add_le_add_iff_left ν).2
            (mul_le_mul_right (Order.add_one_le_of_lt qlt) κ)).trans le_self_add
        exact ⟨fun R => (nd (C.dvd1 (κdvd _) (relative_first_between up1 up2 R))).elim,
          fun R => (nd (C.dvd1 (κdvd _) (relative_first_between up1 up2 (rel2_le_rel1 R)))).elim⟩
    · have cc : c z = c w := (c_eq_iff z w hz hw).2 qeq
      have tle : t z ≤ t w := by
        have zw' := zw
        rw [← ez, ← ew, qeq] at zw'
        exact (add_le_add_iff_left _).1 zw'
      rcases tle.lt_or_eq with tlt | teq
      · rcases eq_zero_or_pos (t z) with t0 | tp
        · exact baseRel z hz w hw t0 (Or.inr ⟨qeq, t0 ▸ tlt⟩)
        · have sh := C.T.shift (ν + κ * q z) (κdvd _) (t z) (t w) tp tlt.le (tk w).le
          have sh' := C.T.shift (ν + κ * c z) (κdvd _) (t z) (t w) tp tlt.le (tk w).le
          have hw' : ν + κ * q z + t w = w := by rw [qeq]; exact ew
          rw [← cc]
          refine ⟨fun R => ?_, fun R => ?_⟩
          · rw [← ez, ← hw'] at R
            exact sh'.1.2 (sh.1.1 R)
          · rw [← ez, ← hw'] at R
            exact sh'.2.2 (sh.2.1 R)
      · rw [cc, teq]
        exact ⟨fun _ => rel1_refl _ _, fun _ => rel2_refl _ _⟩
  -- the covering
  have mono : StrictMonoOn Hm (↑(XT ∪ YT) : Set O) := by
    intro z hz w hw zw
    have hz' : z ∈ F := hz
    have hw' : w ∈ F := hw
    rcases lt_or_ge w ν with wν | νw
    · have zν := zw.trans wν
      rw [Hlow z zν, Hlow w wν]; exact zw
    rcases lt_or_ge z ν with zν | νz
    · rw [Hlow z zν]; exact zν.trans_le (HνS w νw)
    have hzb := Fbm z hz' νz
    have hwb := Fbm w hw' νw
    rw [Hhigh z νz, Hhigh w νw]
    rcases (rlow_mono p hk ap νz zw.le).lt_or_eq with llt | leq
    · have := hmono (lowS z hzb) (lowS w hwb) llt
      rw [hlow z hzb, hlow w hwb] at this
      exact lex_chart_lt C (tk z) (tk w) this
    · have qq : q z = q w := (lowcoords z).1.symm.trans (by
        rw [show low z = low w from leq]; exact (lowcoords w).1)
      have cc : c z = c w := (c_eq_iff z w hzb hwb).2 qq
      have tt : t z < t w := by
        have zw' := zw
        rw [← split z νz, ← split w νw, qq] at zw'
        exact (add_lt_add_iff_left _).1 zw'
      rw [cc]; exact (add_lt_add_iff_left _).2 tt
  have fop : ∀ z ∈ (↑(XT ∪ YT) : Set O), ∀ w ∈ (↑(XT ∪ YT) : Set O), ∀ i < ρ,
      fOp ρ i z = w ↔ fOp ρ i (Hm z) = Hm w := by
    intro z hz w hw i ip
    have hz' : z ∈ F := hz
    have hw' : w ∈ F := hw
    have above (x : O) (νx : ν ≤ x) : ν ≤ fOp ρ i x := by
      rw [← Ordinal.add_sub_cancel_of_le νx, relative_fOp_shift_grid p ρν]
      exact le_self_add
    rcases lt_or_ge z ν with zν | νz <;> rcases lt_or_ge w ν with wν | νw
    · rw [Hlow z zν, Hlow w wν]
    · rw [Hlow z zν]
      have Lz := relative_fOp_below_grid p ρν ip zν
      exact iff_of_false (Lz.trans_le νw).ne (Lz.trans_le (HνS w νw)).ne
    · rw [Hlow w wν]
      exact iff_of_false (wν.trans_le (above z νz)).ne' (wν.trans_le (above _ (HνS z νz))).ne'
    · have hzb := Fbm z hz' νz
      have hwb := Fbm w hw' νw
      rw [Hhigh z νz, Hhigh w νw]
      have ρκq (x : O) : ρ ∣ ν + κ * x := dvd_trans C.rk (κdvd x)
      have fz : fOp ρ i z = ν + κ * q z + fOp ρ i (t z) := by
        conv_lhs => rw [← split z νz]
        exact relative_fOp_shift_grid p (ρκq _) i _
      have fH : fOp ρ i (ν + κ * c z + t z) = ν + κ * c z + fOp ρ i (t z) :=
        relative_fOp_shift_grid p (ρκq _) i _
      have ftk : fOp ρ i (t z) < κ := relative_fOp_below_grid p C.rk ip (tk z)
      rw [fz, fH]
      constructor
      · intro e
        obtain ⟨qq, tt⟩ := lex_eq ftk (tk w) (e.trans (split w νw).symm)
        rw [(c_eq_iff z w hzb hwb).2 qq, tt]
      · intro e
        obtain ⟨cc, tt⟩ := lex_eq ftk (tk w) e
        rw [(c_eq_iff z w hzb hwb).1 cc, tt]
        exact split w νw
  have rels : ∀ z ∈ (↑(XT ∪ YT) : Set O), ∀ w ∈ (↑(XT ∪ YT) : Set O),
      (rel1 ρ z w → rel1 ρ (Hm z) (Hm w)) ∧ (rel2 ρ z w → rel2 ρ (Hm z) (Hm w)) := by
    intro z hz w hw
    have hz' : z ∈ F := hz
    have hw' : w ∈ F := hw
    rcases lt_or_ge z ν with zν | νz
    · rw [Hlow z zν]
      rcases lt_or_ge w ν with wν | νw
      · rw [Hlow w wν]; exact ⟨id, id⟩
      · refine ⟨fun R => relative_first_between (zν.le.trans (HνS w νw)) (Hle w hw') R,
          fun R => ?_⟩
        exact (no_rel2_into_reach_of_min2 p S.min2 zν (S.reach w νw (blkL w hw')) R).elim
    · rcases lt_or_ge w ν with wν | νw
      · exact ⟨fun R => absurd ((rel1_le R).trans_lt wν) (not_lt.2 νz),
          fun R => absurd ((rel2_le R).trans_lt wν) (not_lt.2 νz)⟩
      · rw [Hhigh z νz, Hhigh w νw]
        exact blockrel z (Fbm z hz' νz) w (Fbm w hw' νw)
  have fixX : ∀ x ∈ XT, Hm x = x := by
    intro x hx
    rcases lt_or_ge x ν with xν | νx
    · exact Hlow x xν
    have hz : x ∈ Fb := Fbm x (Finset.mem_union_left _ hx) νx
    have la : low x < a := lowa x νx (xa x hx)
    have flx : h (fl x) = fl x := hfix _ (flS x hz) ((fl_le x).trans_lt la)
    have cq : c x = q x := by
      change h (fl x) / α = q x
      rw [flx]; exact (flcoords x).1
    rw [Hhigh x νx, cq, split x νx]
  refine ⟨Hm, ⟨⟨cl, ⟨mono, fop⟩, rels⟩, fixX⟩, ?_, ?_, fun _ _ => trivial⟩
  · intro x hx y hy
    have νy : ν ≤ y := (rchart_base_le a).trans (yb y hy).1
    have hzy := Fbm y (Finset.mem_union_right _ hy) νy
    rcases lt_or_ge x ν with xν | νx
    · exact xν.trans_le (HνS y νy)
    · have hzx := Fbm x (Finset.mem_union_left _ hx) νx
      have lx : low x < a := lowa x νx (xa x hx)
      have s1 : low x < h (low y) :=
        hxy (low x) (Finset.mem_filter.mpr ⟨lowS x hzx, lx⟩) (low y)
          (Finset.mem_filter.mpr ⟨lowS y hzy, alow y νy (yb y hy).1⟩)
      rw [hlow y hzy] at s1
      rw [Hhigh y νy]
      conv_lhs => rw [← split x νx]
      exact lex_chart_lt C (tk x) (tk y) s1
  · intro y hy
    have νy : ν ≤ y := (rchart_base_le a).trans (yb y hy).1
    have hz := Fbm y (Finset.mem_union_right _ hy) νy
    rw [Hhigh y νy]
    apply lt_rchart C (tk y)
    rw [← hlow y hz]
    exact hY _ (lowS y hz) (alow y νy (yb y hy).1)

end LogicUnity.CrossRepo.RelativeOrderReductionExpand

#print axioms LogicUnity.CrossRepo.RelativeOrderReductionExpand.chart_first_expand
