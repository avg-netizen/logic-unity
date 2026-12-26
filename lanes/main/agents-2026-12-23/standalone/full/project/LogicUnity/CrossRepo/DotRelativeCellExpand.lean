-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeCellExpand; 296 of 327 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.RelativeOrderReductionExpand

/-! # DotRelativeCellExpand

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeCellExpand:
`cellExpand`, `lower_pin_code`, `grid_lower_exact`, `cell_expand_cover`.
-/

namespace LogicUnity.CrossRepo.DotRelativeCellExpand

open Classical Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O Cover Pull rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le rel1_refl rel2_le_rel1 on_grid grid_mono proper_rel1_dvd)

open RnKappaIndex (Min1 IsLh)

open RnCarlson2016Part1Sec2

open LogicUnity.CrossRepo.RelativeKappaWallRecurrence (HasRelKappa relKappa hasRelKappa_of_lt relKappa_zero)

open LogicUnity.CrossRepo.DotWilkenHeight (rel2_refl relative_first_between relative_first_trans relative_fOp_shift_grid relative_fOp_below_grid no_dvd_in_cell cover_pin_rem rhoPin splitFin)

open LogicUnity.CrossRepo.RelativeMinShift (rel1_zero_eq)

open LogicUnity.CrossRepo.RelativeRowTwoLaws (Min2 no_rel2_into_reach_of_min2)

open LogicUnity.CrossRepo.RelativeRowTwoSkeleton (RelSmallIntervals)

open LogicUnity.CrossRepo.RelativeOrderReductionChart

open RelativeOrderReductionExpand

open DotWilkenHeight (pin slot slot_split)

noncomputable def cellExpand (ρ α ν : O) (h : O→O) (z : O) : O :=
  ν+relKappa ρ α*(h (α*((z-ν)/relKappa ρ α))/α)+(z-ν)%relKappa ρ α

theorem lower_pin_code {ρ α ν : O} (C : ChartHyp ρ α) (z : O) :
    rlow ρ α ν (pin ν (relKappa ρ α) z)=α*((z-ν)/relKappa ρ α) := by
  change rlow ρ α ν (ν+relKappa ρ α*((z-ν)/relKappa ρ α))=_
  rw [←add_zero (ν+relKappa ρ α*((z-ν)/relKappa ρ α)),rlow_cell C.p C.hk (kappa_pos C.hk C.ap),
    ridx_zero C.p,add_zero]

theorem grid_lower_exact {ρ α ν z : O} (C : ChartHyp ρ α) (νD : relKappa ρ α∣ν)
    (vz : ν≤z) (d : relKappa ρ α∣z) :
    rlow ρ α ν z=α*((z-ν)/relKappa ρ α) ∧ rchart ρ α ν (rlow ρ α ν z)=z := by
  have kp := kappa_pos C.hk C.ap
  have eq : (z-ν)%relKappa ρ α=0 := (DotWilkenHeight.rem_eq_zero_iff kp νD vz).2 d
  have P := slot_split (k:=relKappa ρ α) vz
  rw [show DotWilkenHeight.rem ν (relKappa ρ α) z=0 from eq,add_zero] at P
  refine ⟨?_,?_⟩
  · rw [rlow,eq,ridx_zero C.p,add_zero]
  · rw [←P,lower_pin_code C]
    simpa only [pin,slot,add_zero,relKappa_zero] using
      (rchart_mul_add (ρ:=ρ) (ν:=ν) ((z-ν)/relKappa ρ α) C.ap)

theorem cell_expand_cover {ρ α ν b L M : O} (C : ChartHyp ρ α)
    (S : BlockStart ρ (relKappa ρ α) L ν M) {Z : Finset O}
    (Zc : IsRhoClosed ρ (↑Z:Set O)) (Zb : ∀ z∈Z,ν≤z ∧ z<rchart ρ α ν b)
    (Zp : ∀ z∈Z,pin ν (relKappa ρ α) z∈Z)
    (H : RelBelowAgreement ρ α ν b)
    {h : O→O} (h0 : h 0=0)
    (hh : IsRhoCovering α (rel1 α) (rel2 α) (↑(Z.image (rlow ρ α ν)):Set O) h)
    (hb0 : ∀ z∈Z,h (rlow ρ α ν z)<b) (bM : rchart ρ α ν b≤M) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Z:Set O) (cellExpand ρ α ν h) ∧
    (∀ z∈Z,cellExpand ρ α ν h z<rchart ρ α ν b) ∧
    (∀ z∈Z, h (rlow ρ α ν (pin ν (relKappa ρ α) z))=rlow ρ α ν (pin ν (relKappa ρ α) z) →
      cellExpand ρ α ν h z=z) ∧
    (∀ z∈Z,relKappa ρ α∣z → cellExpand ρ α ν h z=rchart ρ α ν (h (rlow ρ α ν z)) ∧
      relKappa ρ α∣cellExpand ρ α ν h z) ∧
    (∀ z∈Z,rlow ρ α ν (cellExpand ρ α ν h z)=h (rlow ρ α ν z)) := by
  classical
  have p := C.p
  have hk := C.hk
  have ap := C.ap
  let κ := relKappa ρ α
  have kp := kappa_pos hk ap
  have ρν := C.rk.trans S.dvd
  let q (z : O) := (z-ν)/κ
  let t (z : O) := (z-ν)%κ
  let low (z : O) := rlow ρ α ν z
  let fl (z : O) := α*q z
  have split (z : O) (vz : ν≤z) : ν+κ*q z+t z=z := cell_split vz
  have tk (z : O) : t z<κ := Ordinal.mod_lt _ kp.ne'
  let Fb := Z
  let Sset := Z.image low
  have Fbν (z : O) (zm : z∈Fb) : ν≤z := (Zb z zm).1
  have hmono : StrictMonoOn h (↑Sset:Set O) := hh.2.1.1
  have lowS (z : O) (zm : z∈Fb) : low z∈Sset := Finset.mem_image_of_mem _ zm
  have flS (z : O) (zm : z∈Fb) : fl z∈Sset := by
    change α*((z-ν)/κ)∈Sset
    rw [←lower_pin_code C z]
    exact Finset.mem_image_of_mem _ (Zp z zm)
  have Sb (s : O) (sm : s∈Sset) : s<b := by
    obtain ⟨z,zm,rfl⟩ := Finset.mem_image.1 sm
    exact (rchart_strictMono hk ap (ν:=ν)).lt_iff_lt.1
      ((rchart_rlow_le p hk ap (Fbν z zm)).trans_lt (Zb z zm).2)
  have hb (s : O) (sm : s∈Sset) : h s<b := by
    obtain ⟨z,zm,rfl⟩ := Finset.mem_image.1 sm
    exact hb0 z zm
  have hrel (s : O) (sm : s∈Sset) (u : O) (um : u∈Sset) := hh.2.2 s sm u um
  have flcoords (z : O) : (fl z)/α=q z ∧ fl z%α=0 := by
    simpa only [add_zero] using (mul_add_coords (α:=α) (q z) ap)
  have lowcoords (z : O) : (low z)/α=q z ∧ (low z)%α=ridx ρ (t z) :=
    mul_add_coords (q z) (ridx_lt p hk (tk z))
  have cover : Cover α (rel1 α) (rel2 α) ∅ Sset h := by
    exact ⟨by simpa using (show IsRhoCovering α (rel1 α) (rel2 α) (↑Sset:Set O) h from hh),by simp⟩
  let c (z : O) : O := h (fl z) / α
  have hfl (z : O) (hz : z ∈ Fb) : h (fl z) = α * c z := by
    have P := (cover_pin_rem ap cover (by simpa using flS z hz)).1
    have e : rhoPin α (fl z) = fl z := by
      change α * (fl z / α) = fl z
      rw [(flcoords z).1]
    rw [e] at P
    exact P.symm
  have hlow (z : O) (hz : z ∈ Fb) : h (low z) = α * c z + ridx ρ (t z) := by
    have P := cover_pin_rem ap cover (by simpa using lowS z hz)
    have e : rhoPin α (low z) = fl z := by
      change α * (low z / α) = fl z
      rw [(lowcoords z).1]
    rw [e, hfl z hz] at P
    rw [← (lowcoords z).2, ← P.2]
    exact (Ordinal.div_add_mod (h (low z)) α).symm.trans (by rw [← P.1]; rfl)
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
    change h (fl z) / α = 0
    rw [e, h0, Ordinal.zero_div]
  have bound (w : O) (hw : w ∈ Fb) : ν+κ*c w+t w<rchart ρ α ν b := by
    apply lt_rchart C (tk w)
    rw [←hlow w hw]
    exact hb _ (lowS w hw)
  have HM (w : O) (hw : w ∈ Fb) : ν+κ*c w+t w≤M := (bound w hw).le.trans bM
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

  have mono : StrictMonoOn (cellExpand ρ α ν h) (↑Z:Set O) := by
    intro z zm w wm zw
    change ν+κ*c z+t z<ν+κ*c w+t w
    rcases (rlow_mono p hk ap (Fbν z zm) zw.le).lt_or_eq with llt|leq
    · have e := hmono (lowS z zm) (lowS w wm) llt
      rw [hlow z zm,hlow w wm] at e
      exact lex_chart_lt C (tk z) (tk w) e
    · have qq : q z=q w := (lowcoords z).1.symm.trans (by
        rw [show low z=low w from leq]; exact (lowcoords w).1)
      have cc := (c_eq_iff z w zm wm).2 qq
      have tt := zw
      rw [←split z (Fbν z zm),←split w (Fbν w wm),qq] at tt
      rw [cc]
      exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).1 tt)
  have fop : ∀ z∈(↑Z:Set O),∀ w∈(↑Z:Set O),∀ i<ρ,
      fOp ρ i z=w ↔ fOp ρ i (cellExpand ρ α ν h z)=cellExpand ρ α ν h w := by
    intro z hz w hw i ip
    have νz := Fbν z hz
    have νw := Fbν w hw
    change fOp ρ i z=w ↔ fOp ρ i (ν+κ*c z+t z)=ν+κ*c w+t w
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
      rw [(c_eq_iff z w hz hw).2 qq, tt]
    · intro e
      obtain ⟨cc, tt⟩ := lex_eq ftk (tk w) e
      rw [(c_eq_iff z w hz hw).1 cc, tt]
      exact split w νw
  refine ⟨⟨Zc,⟨mono,fop⟩,blockrel⟩,bound,?_,?_,?_⟩
  · intro z zm fix
    have ce : c z=q z := by
      change h (fl z) / α=q z
      rw [lower_pin_code C] at fix
      rw [fix]
      exact (flcoords z).1
    change ν+κ*c z+t z=z
    rw [ce,split _ (Fbν z zm)]
  · intro z zm d
    have tz : t z=0 := (DotWilkenHeight.rem_eq_zero_iff kp S.dvd (Fbν z zm)).2 d
    have loEq : low z=fl z := by
      change α*q z+ridx ρ (t z)=_
      rw [tz,ridx_zero p,add_zero]
    change (ν+κ*c z+t z)=rchart ρ α ν (h (low z)) ∧ κ∣ν+κ*c z+t z
    rw [tz,add_zero,loEq,lfl z zm]
    exact ⟨rfl,κdvd _⟩
  · intro z zm
    change rlow ρ α ν (ν+κ*c z+t z)=h (low z)
    rw [rlow_cell p hk (tk z),←hlow z zm]

end LogicUnity.CrossRepo.DotRelativeCellExpand
