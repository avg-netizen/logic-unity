import LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowGamma0Walls
import LogicUnity.CrossRepo.WilkenBridgeFirstBandExactWalls
import LogicUnity.CrossRepo.DotWilkenBridgePowerCopy
import LogicUnity.CrossRepo.DotWilkenBridgeFirstBandTails
import R1Calculator

/-!
# WilkenBridgeTransfiniteLastExpNativeWalls

Universal native `lastExp γ` terminal-wall lower bounds, exact terminal `lh2`,
unconditional repaired-Wilken ≤ native wall transfer at transfinite Veblen zero
anchors `φ(γ, 0)` for all `0 < γ < φ(2, 0)`, and band-`μ` residual climb
(`lastExp γ + logend t`) across transfinite binary Veblen ordinals `< Γ₀`.

## Main Results

1. **`power_slot_tail_succ_of_cofinal_copy`** & **`power_slot_tail_of_opow_dvd`**:
   For any `α < A` with `IsEps α`, `0 < γ`, `muVal R α = ω^γ < α`, `0 < δ ≤ γ`,
   and `j < α` with `ω^j ∣ δ`, setting `k := kappaVal R α` and `v := nuVal R α (ω^γ)`:
   `v + k * δ + lhVal j ≤ lhVal α` and (`0 < j → R 1 (v + k * δ) (v + k * δ + lhVal j)`).
2. **`terminal_wall_lastExp_lower_of_mu`** & **`terminal_lh2_exact_of_mu`**:
   Under `muVal R α = ω^γ < α`, `powerTail R α γ (lhVal (lastExp γ)) ≤ lhVal α`,
   `lh2 R (nuVal R α (muVal R α)) = kappaVal R α * ω^γ + kappaVal R α * γ`, and
   for every limit `γ`, `lh2 R (nuVal R α (muVal R α)) < lhVal α` strictly.
3. **`shifted_veblen_native_wall_lastExp_lower`** (UNCONDITIONAL):
   For EVERY shifted binary Veblen ordinal `a = veblen γ (veblenShift γ t) < Γ₀`
   (`0 < γ < Γ₀`), `a * ω^γ + a * γ + lhVal (lastExp γ) ≤ lhVal a`.
4. **`veblen_zero_repaired_le_native_below_phi_two`** (UNCONDITIONAL):
   For EVERY `0 < γ < φ(2, 0)` (including `ω^n`, `ω^ω`, `ε₀`, `ε_ω`, ...),
   `(trackingPair [] (veblen γ 0)).total ≤ lhVal (veblen γ 0)`.
5. **Band `μ`-constancy residual climb** (`BandSameMu R γ t`):
   - `transfinite_band_native_wall_add_nat_of_sameMu`: for any `0 < γ < Γ₀`, `t < veblen γ 0`,
     and `n : ℕ` with `ω^n ∣ t`, `a * ω^γ + a * γ + lhVal (lastExp γ) + n ≤ lhVal a`.
   - `phi_omega_omega_repaired_le_native_of_sameMu`: under `BandSameMu R ω ω`,
     `(trackingPair [] (φ(ω, ω))).total = a * ω^ω + a * ω + 2 ≤ lhVal a`.
   - `transfinite_band_native_wall_full_logend_of_finite_lastExp`: whenever `lastExp γ < ω`
     and `t < veblen γ 0`, under `BandSameMu R γ t`,
     `a * ω^γ + a * γ + lhVal (lastExp γ) + lhVal (logend t) ≤ lhVal a`.
-/

namespace LogicUnity.CrossRepo.WilkenBridgeTransfiniteLastExpNativeWalls

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal

open Alexander313.Carlson (coreBound)
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaIndex (laws rows1_closed)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnCanonicalValueLimit
open RnSerialCalibration (rows2_rows1 rows_le rows_refl)
open R3FirstLaws (row_succ_respects)
open DotWilkenHeight
open DotWilkenBridgeBlockFold DotWilkenBridgeNativeCellFold DotWilkenBridgeNativePairFold
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open DotWilkenBridgePowerTerminal (powerTail terminal_wall_power_bounds)
open DotWilkenBridgePowerCopy (power_tail_succ_of_cofinal_copy)
open DotWilkenBridgeFirstBandTails (cofinal_opow_dvd opow_dvd_opow_of_le)
open RnQ2DirectUpper (unit unit_epsilon_fixed)
open HeightThetaGammaZero (veblenShift veblenShift_zero veblen_lt_gamma0_of_lt
  omega0_lt_gamma0_local lt_veblen_zero_of_lt_gamma0 isSuccLimit_gamma0_local)
open Wilken2021W98RecursiveEmptyScopeKappa (trackingPair)
open WilkenLocation (ExactWall)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_opow lastExp_le_self
  lastExp_of_isEps veblen_zero_repaired_global_wall_exact)
open WilkenBridgeAllEpsBelowGamma0Walls (shifted_veblen_all_gamma_bridge
  shifted_veblen_wall_dichotomy shifted_veblen_repaired_wall_omega
  phi_omega_omega_repaired_wall_exact)
open WilkenBridgeFirstBandExactWalls (exactWall_and_kappa_below_phi_two)
open WilkenBridgeFiniteVeblenBands (veblenShift_eq_self_of_lt_veblen_zero)

noncomputable section
set_option maxHeartbeats 1600000

/-! ### Section 1: Basic Row-2 Transitivity & Slot-Tail Successor Copy -/

private theorem lhVal_succ_eq {R : Rows} (hR : presents (· ≤ 2) false R) {j : O} (hj : j + 1 < A) :
    lhVal (j + 1) = lhVal j + 1 := by
  have hk := kappaVal_succ hR hj
  have hle := kappaVal_le_lhVal hR hj
  apply le_antisymm
  · have hsucc := lhVal_add_opow hR (γ := j) (β := 0) (by simpa only [opow_zero] using hj)
    simpa only [opow_zero, lhVal_zero, add_zero, hk] using hsucc.le
  · exact hk.symm.trans_le hle

private theorem lhVal_nat_eq {R : Rows} (hR : presents (· ≤ 2) false R) (m : ℕ) :
    lhVal (m : O) = (m : O) := by
  induction m with
  | zero => exact lhVal_zero
  | succ k ih =>
    rw [Nat.cast_succ, lhVal_succ_eq hR
      (by rw [← Nat.cast_succ]; exact RnCarlsonRecurrence.nat_lt_canonicalAnswer_two (k + 1)), ih]

private theorem rowTwo_trans {R : Rows} (hR : presents (· ≤ 2) false R)
    {a b c : O} (hab : R 2 a b) (hbc : R 2 b c) : R 2 a c := by
  have Hab := (hR.2 2 (by decide) (by decide) a b).1 hab
  have Hbc := (hR.2 2 (by decide) (by decide) b c).1 hbc
  refine (hR.2 2 (by decide) (by decide) a c).2 ⟨Hab.1.trans Hbc.1, fun blocks hlen n p hs v hv => ?_⟩
  exact (Hab.2 blocks hlen n p hs v hv).trans
    (Hbc.2 blocks hlen n p hs v (fun j hj => (hv j hj).trans_le Hab.1))

private theorem dvd_of_add_lt_cancel {k b r : O} (hr0 : 0 < r) (hrk : r < k)
    (hkb : k ∣ b) : ¬ k ∣ b + r := by
  intro hkbr
  obtain ⟨q1, hq1⟩ := hkb
  obtain ⟨q2, hq2⟩ := hkbr
  have hlt : q1 < q2 := by
    by_contra! hle
    have : b + r ≤ b := hq2 ▸ hq1 ▸ mul_le_mul_right hle k
    exact (lt_add_of_pos_right b hr0).not_ge this
  have h1 : k * (q1 + 1) ≤ k * q2 := mul_le_mul_right (Order.add_one_le_of_lt hlt) k
  rw [mul_add_one, ← hq1, ← hq2] at h1
  exact hrk.not_ge ((add_le_add_iff_left b).1 h1)

/-- Native pull for a successor step at the slot `b = nuVal R α (ω^γ) + kappaVal R α * δ`
inside the terminal block `blockJBar R α (ω^γ)`. -/
theorem power_slot_tail_pull {R : Rows} (hR : presents (· ≤ 2) false R)
    {α γ δ j : O} (aA : α < A) (ae : (ω : O) ^ α = α)
    (gp : 0 < γ) (μ : muVal R α = (ω : O) ^ γ) (small : (ω : O) ^ γ < α)
    (δp : 0 < δ) (δγ : δ ≤ γ) (jk : j < kappaVal R α)
    (reach_le : nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ + j ≤ lhVal α)
    (reach_r1 : j = 0 ∨ R 1 (nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ)
      (nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ + j))
    (cof : ∀ q < δ, ∃ δ', q < δ' ∧ δ' < δ ∧
      (j = 0 ∨ R 1 (nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ')
        (nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ' + j))) :
    nativePull R (nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ)
      (nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ + j + 1) (fun _ _ => True) := by
  intro X Y Xlt Yband
  obtain ⟨a1, ai⟩ := admissible_epsilon ae
  let m : O := (ω : O) ^ γ
  let k := kappaVal R α
  let v := nuVal R α m
  let b := v + k * δ
  have kp : 0 < k := zero_lt_one.trans (native_kappa_gt_one hR aA ae)
  have hnv : v = k * m := nuVal_power_exact_of_small hR aA ae (μ ▸ small) gp μ.ge
  have hb_mul : b = k * (m + δ) := by simp only [b, hnv, mul_add]
  have hN := nuVal_mem_nuSet hR a1 aA ai (μ.ge : m ≤ muVal R α)
  have hb_le_lh : b ≤ lhVal α := le_self_add.trans reach_le
  have hb_bar : b ∈ blockJBar R α m := by
    rw [blockJBar, μ, if_neg (lt_irrefl _)]
    exact ⟨le_self_add, hb_le_lh⟩
  have hvb : R 2 v b := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai μ.ge).2
    ⟨hb_bar, dvd_add hN.2.1 (dvd_mul_right k δ)⟩
  have hδ_lim : ∀ q < δ, q + 1 < δ := by
    intro q hq
    obtain ⟨δ', hqδ', hδ'δ, _⟩ := cof q hq
    exact (Order.add_one_le_of_lt hqδ').trans_lt hδ'δ
  let qBound (x : O) : O := if v < x then slot v k x + 1 else 0
  have hqBound_lt : ∀ x ∈ X, qBound x < δ := by
    intro x hx
    unfold qBound
    split_ifs with hvx
    · have hslot_lt : slot v k x < δ := by
        have hsp : v + k * slot v k x + rem v k x = x := slot_split (v := v) (k := k) hvx.le
        have hle : v + k * slot v k x ≤ x := le_self_add.trans_eq hsp
        exact (mul_lt_mul_iff_right₀ kp).1 ((add_lt_add_iff_left v).1 (hle.trans_lt (Xlt x hx)))
      exact hδ_lim _ hslot_lt
    · exact δp
  let qmax := X.sup qBound
  have hqmax_lt : qmax < δ := (Finset.sup_lt_iff δp).2 hqBound_lt
  obtain ⟨δ', hqδ', hδ'δ, hδ'r1⟩ := cof qmax hqmax_lt
  let b' := v + k * δ'
  have hb'_mul : b' = k * (m + δ') := by simp only [b', hnv, mul_add]
  have hb'_lt_b : b' < b := (add_lt_add_iff_left v).2 (mul_lt_mul_of_pos_left hδ'δ kp)
  have hb'_bar : b' ∈ blockJBar R α m := bar_bounds hb_bar le_self_add hb'_lt_b.le
  have hvb' : R 2 v b' := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai μ.ge).2
    ⟨hb'_bar, dvd_add hN.2.1 (dvd_mul_right k δ')⟩
  have hX_lt_b' : ∀ x ∈ X, x < b' := by
    intro x hx
    by_cases hvx : v < x
    · have hq1 : slot v k x + 1 ≤ qmax := by
        have hle := Finset.le_sup (f := qBound) hx
        simpa only [qBound, if_pos hvx] using hle
      have hsp : v + k * slot v k x + rem v k x = x := slot_split (v := v) (k := k) hvx.le
      have hx_lt : x < v + k * (slot v k x + 1) := by
        calc x = v + k * slot v k x + rem v k x := hsp.symm
          _ < v + k * slot v k x + k := (add_lt_add_iff_left _).2 (rem_lt kp)
          _ = v + k * (slot v k x + 1) := by rw [mul_add_one, add_assoc]
      exact hx_lt.trans ((add_lt_add_iff_left v).2 (mul_lt_mul_of_pos_left (hq1.trans_lt hqδ') kp))
    · have hxv : x ≤ v := not_lt.1 hvx
      exact hxv.trans_lt (lt_add_of_pos_right v (mul_pos kp (zero_le.trans_lt hqδ')))
  have Yspan (y : O) (hy : y ∈ Y) : y ≤ b + j := Order.lt_add_one_iff.1 (Yband y hy).2
  have Yrem_le (y : O) (hy : y ∈ Y) : y - b ≤ j := by
    have h := Ordinal.add_sub_cancel_of_le (Yband y hy).1
    exact (add_le_add_iff_left b).1 (h.trans_le (Yspan y hy))
  have Yrem_lt (y : O) (hy : y ∈ Y) : y - b < k := (Yrem_le y hy).trans_lt jk
  have Ybar (y : O) (hy : y ∈ Y) : y ∈ blockJBar R α m := by
    rw [blockJBar, μ, if_neg (lt_irrefl _)]
    exact ⟨le_self_add.trans (Yband y hy).1, (Yspan y hy).trans reach_le⟩
  have hR1_b_y (y : O) (hy : y ∈ Y) : R 1 b y := by
    rcases (Yband y hy).1.eq_or_lt with heq | hlt
    · exact heq ▸ (laws hR).refl b
    · rcases reach_r1 with rfl | hr1
      · have hle : y ≤ b := by simpa only [add_zero] using Yspan y hy
        exact (not_lt_of_ge hle hlt).elim
      · exact (laws hR).between hr1 (Yband y hy).1 (Yspan y hy)
  have hR1_b'_y (y : O) (hy : y ∈ Y) : R 1 b' (b' + (y - b)) := by
    rcases eq_zero_or_pos (y - b) with heq | hpos
    · rw [heq, add_zero]; exact (laws hR).refl b'
    · rcases hδ'r1 with rfl | hr1
      · exact ((nonpos_iff_eq_zero.1 (Yrem_le y hy)).symm ▸ hpos).false.elim
      · exact (laws hR).between hr1 le_self_add (add_le_add_right (Yrem_le y hy) b')
  have hR1_v_y (y : O) (hy : y ∈ Y) : R 1 v y :=
    (laws hR).trans (rows2_rows1 hR hvb) (hR1_b_y y hy)
  have hR1_v_Gy (y : O) (hy : y ∈ Y) : R 1 v (b' + (y - b)) :=
    (laws hR).trans (rows2_rows1 hR hvb') (hR1_b'_y y hy)
  have hGy_lt_b (y : O) (hy : y ∈ Y) : b' + (y - b) < b := by
    have h1 : b' + (y - b) < v + k * (δ' + 1) := by
      change v + k * δ' + (y - b) < v + k * (δ' + 1)
      rw [mul_add_one, ← add_assoc]
      exact (add_lt_add_iff_left _).2 (Yrem_lt y hy)
    exact h1.trans_le ((add_le_add_iff_left v).2 (mul_le_mul_right (Order.add_one_le_of_lt hδ'δ) k))
  let G (x : O) : O := if x ∈ Y then b' + (x - b) else x
  have Glo (x : O) (hx : x ∈ X) : G x = x :=
    if_neg fun hy => (Xlt x hx).not_ge (Yband x hy).1
  have Ghi (y : O) (hy : y ∈ Y) : G y = b' + (y - b) := if_pos hy
  have hno_inner (x : O) (hx : x ∈ X) (hvx : v < x) (y : O) (hy : y ∈ Y) : ¬ R 1 x y := by
    intro hrow
    let qx := slot v k x
    let sx := rem v k x
    have hsp : v + k * qx + sx = x := slot_split (v := v) (k := k) hvx.le
    have hqx_lt : qx < δ := by
      have hle : v + k * qx ≤ x := le_self_add.trans_eq hsp
      exact (mul_lt_mul_iff_right₀ kp).1 ((add_lt_add_iff_left v).1 (hle.trans_lt (Xlt x hx)))
    have hqx_α : qx < α :=
      (hqx_lt.trans_le δγ).trans ((right_le_opow γ one_lt_omega0).trans_lt small)
    have hinner : 0 < qx ∨ 0 < sx := by
      by_contra! h0
      have : x = v := by
        rw [← hsp, nonpos_iff_eq_zero.1 h0.1, nonpos_iff_eq_zero.1 h0.2,
          mul_zero, add_zero, add_zero]
      exact hvx.ne' this
    have hx_addr : address R α m qx sx = x := hsp
    have hy_addr : address R α m δ (y - b) = y := Ordinal.add_sub_cancel_of_le (Yband y hy).1
    have hx_bar : address R α m qx sx ∈ blockJBar R α m :=
      hx_addr.symm ▸ bar_bounds hb_bar hvx.le (Xlt x hx).le
    have hy_bar : address R α m δ (y - b) ∈ blockJBar R α m := hy_addr.symm ▸ Ybar y hy
    have hsame := non_initial_row1_same_address_cell hR aA ae μ.ge μ.ge hqx_α (rem_lt kp)
      (Yrem_lt y hy) hinner hx_bar hy_bar (by rwa [hx_addr, hy_addr])
    exact hqx_lt.ne hsame.2
  have hgc : IsCovering R (X ∪ Y) G := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy xy
      rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
      · simpa only [Glo x hx, Glo y hy] using xy
      · rw [Glo x hx, Ghi y hy]
        exact (hX_lt_b' x hx).trans_le le_self_add
      · exact ((Xlt y hy).not_ge ((Yband x hx).1.trans xy.le)).elim
      · rw [Ghi x hx, Ghi y hy]
        have hlt : x - b < y - b :=
          (add_lt_add_iff_left b).1 (by
            rwa [Ordinal.add_sub_cancel_of_le (Yband x hx).1,
              Ordinal.add_sub_cancel_of_le (Yband y hy).1])
        exact (add_lt_add_iff_left b').2 hlt
    · intro x hx y hy row
      rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
      · simpa only [Glo x hx, Glo y hy] using row
      · rw [Glo x hx, Ghi y hy]
        rcases lt_trichotomy x v with hxv | rfl | hvx
        · have h1 : R 1 x v := (laws hR).between row hxv.le (le_self_add.trans (Yband y hy).1)
          exact (laws hR).trans h1 (hR1_v_Gy y hy)
        · exact hR1_v_Gy y hy
        · exact (hno_inner x hx hvx y hy row).elim
      · exact ((Xlt y hy).not_ge ((Yband x hx).1.trans ((laws hR).le row))).elim
      · rw [Ghi x hx, Ghi y hy]
        rcases eq_zero_or_pos (x - b) with hxb0 | hxbp
        · rw [hxb0, add_zero]
          exact hR1_b'_y y hy
        · have hxy : x ≤ y := (laws hR).le row
          have hrx_le_ry : x - b ≤ y - b :=
            (add_le_add_iff_left b).1 (by
              rwa [Ordinal.add_sub_cancel_of_le (Yband x hx).1,
                Ordinal.add_sub_cancel_of_le (Yband y hy).1])
          have h1 : R 1 (k * (m + δ) + (x - b)) (k * (m + δ) + (y - b)) := by
            rwa [← hb_mul, Ordinal.add_sub_cancel_of_le (Yband x hx).1,
              Ordinal.add_sub_cancel_of_le (Yband y hy).1]
          have hmid : R 1 (x - b) (y - b) :=
            (smallInterval_recurrence hR a1 aA ai (m + δ) (x - b) (y - b)
              hxbp hrx_le_ry (Yrem_lt y hy).le).1.1 h1
          have h2 := (smallInterval_recurrence hR a1 aA ai (m + δ') (x - b) (y - b)
            hxbp hrx_le_ry (Yrem_lt y hy).le).1.2 hmid
          rwa [← hb'_mul] at h2
    · intro x hx y hy row
      rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
      · simpa only [Glo x hx, Glo y hy] using row
      · rw [Glo x hx, Ghi y hy]
        rcases lt_trichotomy x v with hxv | rfl | hvx
        · have h2xv : R 2 x v :=
            row_succ_respects (i := 1) hR one_pos (by decide) (by decide) hxv.le row (hR1_v_y y hy)
          exact (hN.2.2 x hxv h2xv).elim
        · rcases eq_zero_or_pos (y - b) with hyb0 | hybp
          · rw [hyb0, add_zero]; exact hvb'
          · have hdvd : k ∣ y := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai μ.ge).1 row).2
            rw [← Ordinal.add_sub_cancel_of_le (Yband y hy).1] at hdvd
            have hkb : k ∣ b := by rw [hb_mul]; exact dvd_mul_right k _
            exact (dvd_of_add_lt_cancel hybp (Yrem_lt y hy) hkb hdvd).elim
        · exact (hno_inner x hx hvx y hy (rows2_rows1 hR row)).elim
      · exact ((Xlt y hy).not_ge ((Yband x hx).1.trans (rows_le hR (by decide) row))).elim
      · rw [Ghi x hx, Ghi y hy]
        rcases eq_zero_or_pos (x - b) with hxb0 | hxbp
        · have hxb : x = b := by
            rw [← Ordinal.add_sub_cancel_of_le (Yband x hx).1, hxb0, add_zero]
          rcases eq_zero_or_pos (y - b) with hyb0 | hybp
          · rw [hxb0, hyb0, add_zero]; exact rows_refl hR (by decide) (by decide) b'
          · have h2vy : R 2 v y := rowTwo_trans hR hvb (hxb ▸ row)
            have hdvd : k ∣ y := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai μ.ge).1 h2vy).2
            rw [← Ordinal.add_sub_cancel_of_le (Yband y hy).1] at hdvd
            have hkb : k ∣ b := by rw [hb_mul]; exact dvd_mul_right k _
            exact (dvd_of_add_lt_cancel hybp (Yrem_lt y hy) hkb hdvd).elim
        · have hxy : x ≤ y := rows_le hR (by decide) row
          have hrx_le_ry : x - b ≤ y - b :=
            (add_le_add_iff_left b).1 (by
              rwa [Ordinal.add_sub_cancel_of_le (Yband x hx).1,
                Ordinal.add_sub_cancel_of_le (Yband y hy).1])
          have h2 : R 2 (k * (m + δ) + (x - b)) (k * (m + δ) + (y - b)) := by
            rwa [← hb_mul, Ordinal.add_sub_cancel_of_le (Yband x hx).1,
              Ordinal.add_sub_cancel_of_le (Yband y hy).1]
          have hmid : R 2 (x - b) (y - b) :=
            (smallInterval_recurrence hR a1 aA ai (m + δ) (x - b) (y - b)
              hxbp hrx_le_ry (Yrem_lt y hy).le).2.1 h2
          have h2' := (smallInterval_recurrence hR a1 aA ai (m + δ') (x - b) (y - b)
            hxbp hrx_le_ry (Yrem_lt y hy).le).2.2 hmid
          rwa [← hb'_mul] at h2'
  refine ⟨G, ⟨hgc, fun x hx => Glo x hx⟩, ?_, ?_, fun _ _ => trivial⟩
  · intro x hx y hy
    rw [Ghi y hy]
    exact (hX_lt_b' x hx).trans_le le_self_add
  · intro y hy
    rw [Ghi y hy]
    exact hGy_lt_b y hy

/-- Successor step at `b = nuVal R α (ω^γ) + kappaVal R α * δ`:
under cofinal slot donors below `δ`, `R 1 b (b + j + 1)` holds. -/
theorem power_slot_tail_succ_of_cofinal_copy {R : Rows} (hR : presents (· ≤ 2) false R)
    {α γ δ j : O} (aA : α < A) (ae : (ω : O) ^ α = α)
    (gp : 0 < γ) (μ : muVal R α = (ω : O) ^ γ) (small : (ω : O) ^ γ < α)
    (δp : 0 < δ) (δγ : δ ≤ γ) (jk : j < kappaVal R α)
    (reach_le : nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ + j ≤ lhVal α)
    (reach_r1 : j = 0 ∨ R 1 (nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ)
      (nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ + j))
    (cof : ∀ q < δ, ∃ δ', q < δ' ∧ δ' < δ ∧
      (j = 0 ∨ R 1 (nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ')
        (nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ' + j)))
    (bc : nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ + j + 1 < coreBound) :
    R 1 (nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ)
      (nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ + j + 1) := by
  have hle : nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ ≤
      nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ + j + 1 :=
    le_self_add.trans le_self_add
  refine ((RnCoreConverse313.clauses hR bc _).1).2 ⟨hle, ?_⟩
  exact (DotWilkenHeightPure.pull_one_first hle).1
    (nativePull_iff.1
      (power_slot_tail_pull hR aA ae gp μ small δp δγ jk reach_le reach_r1 cof))

/-! ### Section 2: Divisibility Climb, `lastExp` Native Wall Lower Bound, and Exact Terminal `lh2` -/

/-- For every `0 < δ ≤ γ` and every `j < α` with `ω^j ∣ δ`, the terminal-block slot
`b = nuVal R α (ω^γ) + kappaVal R α * δ` satisfies `b + lhVal j ≤ lhVal α` and
`0 < j → R 1 b (b + lhVal j)`. -/
theorem power_slot_tail_of_opow_dvd {R : Rows} (hR : presents (· ≤ 2) false R)
    {α γ : O} (aA : α < A) (ae : (ω : O) ^ α = α)
    (gp : 0 < γ) (μ : muVal R α = (ω : O) ^ γ) (small : (ω : O) ^ γ < α) :
    ∀ j : O, j < α → ∀ δ : O, 0 < δ → δ ≤ γ → (ω : O) ^ j ∣ δ →
      let b := nuVal R α ((ω : O) ^ γ) + kappaVal R α * δ
      b + lhVal j ≤ lhVal α ∧ (0 < j → R 1 b (b + lhVal j)) := by
  obtain ⟨a1, ai⟩ := admissible_epsilon ae
  let m : O := (ω : O) ^ γ
  let k := kappaVal R α
  let v := nuVal R α m
  have hnv : v = k * m := nuVal_power_exact_of_small hR aA ae (μ ▸ small) gp μ.ge
  have htop_le : k * (m + γ) ≤ lhVal α := by
    simpa only [powerTail, add_zero] using
      (terminal_wall_power_bounds hR aA ae gp μ.symm (μ ▸ small)).1
  have hb_base (δ : O) (δγ : δ ≤ γ) : v + k * δ ≤ lhVal α := by
    calc v + k * δ = k * (m + δ) := by rw [hnv, mul_add]
      _ ≤ k * (m + γ) := mul_le_mul_right (add_le_add_right δγ m) k
      _ ≤ lhVal α := htop_le
  have hR1_k_b (δ : O) (δγ : δ ≤ γ) : R 1 k (v + k * δ) := by
    have hk_le : k ≤ v + k * δ :=
      (Ordinal.le_mul_left k (opow_pos γ omega0_pos)).trans (hnv ▸ le_self_add)
    exact (laws hR).between (kappaVal_spec hR aA).2.1.1 hk_le (hb_base δ δγ)
  intro j
  induction j using Ordinal.limitRecOn with
  | zero =>
    intro _ δ _ δγ _
    simp only [lhVal_zero, add_zero]
    exact ⟨hb_base δ δγ, fun h => (lt_irrefl _ h).elim⟩
  | add_one j ih =>
    intro hj1 δ δp δγ hdvd
    have hj : j < α := (lt_add_one j).trans hj1
    have hdvd_j : (ω : O) ^ j ∣ δ :=
      dvd_trans (opow_dvd_opow_of_le (lt_add_one j).le) hdvd
    have hIH := ih hj δ δp δγ hdvd_j
    have hreach_r1 : lhVal j = 0 ∨ R 1 (v + k * δ) (v + k * δ + lhVal j) := by
      rcases eq_zero_or_pos j with rfl | hjp
      · exact Or.inl lhVal_zero
      · exact Or.inr (hIH.2 hjp)
    have hlhj_lt_k : lhVal j < k := lhVal_lt_kappaVal_of_lt hR hj aA
    have hcof : ∀ q < δ, ∃ δ', q < δ' ∧ δ' < δ ∧
        (lhVal j = 0 ∨ R 1 (v + k * δ') (v + k * δ' + lhVal j)) := by
      intro q hq
      obtain ⟨δ', hqδ', hδ'δ, hδ'dvd⟩ := cofinal_opow_dvd δp hdvd q hq
      refine ⟨δ', hqδ', hδ'δ, ?_⟩
      rcases eq_zero_or_pos j with rfl | hjp
      · exact Or.inl lhVal_zero
      · exact Or.inr (ih hj δ' (zero_le.trans_lt hqδ') (hδ'δ.le.trans δγ) hδ'dvd |>.2 hjp)
    have hbc : v + k * δ + lhVal j + 1 < coreBound :=
      HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt
        (hIH.1.trans_lt (lhVal_lt_coreBound aA))
    have hR1 : R 1 (v + k * δ) (v + k * δ + lhVal j + 1) :=
      power_slot_tail_succ_of_cofinal_copy hR aA ae gp μ small δp δγ hlhj_lt_k
        hIH.1 hreach_r1 hcof hbc
    have hR1_succ : R 1 (v + k * δ) (v + k * δ + lhVal (j + 1)) := by
      rw [lhVal_succ_eq hR (hj1.trans aA), ← add_assoc]
      exact hR1
    have hle_succ : v + k * δ + lhVal (j + 1) ≤ lhVal α :=
      (kappaVal_spec hR aA).2.1.2 ((laws hR).trans (hR1_k_b δ δγ) hR1_succ)
    exact ⟨hle_succ, fun _ => hR1_succ⟩
  | limit j hjlim ih =>
    intro hjα δ δp δγ hdvd
    have jA : j < A := hjα.trans aA
    let b := v + k * δ
    have hb_mul : b = k * (m + δ) := by simp only [b, hnv, mul_add]
    have hkj_pos : 0 < kappaVal R j := hjlim.pos.trans_le (le_kappaVal hR jA)
    have hkj_lim : Order.IsSuccLimit (kappaVal R j) := by
      refine Ordinal.isSuccLimit_iff.2 ⟨hkj_pos.ne', ?_⟩
      intro z hz
      have ht' : kIndex z < j := (lt_kappaVal_iff_kIndex_lt hR jA).1 hz.lt
      have ht1 : kIndex z + 1 < j := hjlim.add_one_lt ht'
      have hmem := (kIndex_eq_iff_mem_compI hR (ht'.trans jA)).1 rfl
      have hlt1 : z < lhVal (kIndex z + 1) := by
        rw [lhVal_succ_eq hR (ht1.trans jA)]
        exact Order.lt_add_one_iff.2 hmem.2
      exact hz.2 hlt1 (lhVal_lt_kappaVal_of_lt hR ht1 jA)
    have hR1_b_kj : R 1 b (b + kappaVal R j) := by
      refine rows1_closed hR le_self_add ?_
      intro z hzlt
      by_cases hzb : b ≤ z
      · have hsub_lt : z - b < kappaVal R j :=
          (add_lt_add_iff_left b).1 (by rwa [Ordinal.add_sub_cancel_of_le hzb])
        have ht' : kIndex (z - b) < j := (lt_kappaVal_iff_kIndex_lt hR jA).1 hsub_lt
        have ht1 : kIndex (z - b) + 1 < j := hjlim.add_one_lt ht'
        have hmem := (kIndex_eq_iff_mem_compI hR (ht'.trans jA)).1 rfl
        have hlt1 : z - b < lhVal (kIndex (z - b) + 1) := by
          rw [lhVal_succ_eq hR (ht1.trans jA)]
          exact Order.lt_add_one_iff.2 hmem.2
        have htdvd : (ω : O) ^ (kIndex (z - b) + 1) ∣ δ :=
          dvd_trans (opow_dvd_opow_of_le ht1.le) hdvd
        have hstep := ih (kIndex (z - b) + 1) ht1 (ht1.trans hjα) δ δp δγ htdvd
        have hR1_step : R 1 b (b + lhVal (kIndex (z - b) + 1)) :=
          hstep.2 (zero_le.trans_lt (lt_add_one _))
        have hz_lt : z < b + lhVal (kIndex (z - b) + 1) := by
          calc z = b + (z - b) := (Ordinal.add_sub_cancel_of_le hzb).symm
            _ < b + lhVal (kIndex (z - b) + 1) := (add_lt_add_iff_left b).2 hlt1
        have hlt_kj : b + lhVal (kIndex (z - b) + 1) < b + kappaVal R j :=
          (add_lt_add_iff_left b).2 (lhVal_lt_kappaVal_of_lt hR ht1 jA)
        exact ⟨b + lhVal (kIndex (z - b) + 1), hz_lt, hlt_kj, hR1_step⟩
      · have hzb' : z < b := not_le.1 hzb
        exact ⟨b, hzb', lt_add_of_pos_right b hkj_pos, (laws hR).refl b⟩
    have hkj_le_lhj : kappaVal R j ≤ lhVal j := kappaVal_le_lhVal hR jA
    have hlhj_le_k : lhVal j ≤ k := (lhVal_lt_kappaVal_of_lt hR hjα aA).le
    have hRj : R 1 (kappaVal R j) (lhVal j) := (kappaVal_spec hR jA).2.1.1
    have hRlift : R 1 (b + kappaVal R j) (b + lhVal j) := by
      have h := (smallInterval_recurrence hR a1 aA ai (m + δ) (kappaVal R j) (lhVal j)
        hkj_pos hkj_le_lhj hlhj_le_k).1.2 hRj
      rwa [← hb_mul] at h
    have hR1_final : R 1 b (b + lhVal j) := (laws hR).trans hR1_b_kj hRlift
    have hle_final : b + lhVal j ≤ lhVal α :=
      (kappaVal_spec hR aA).2.1.2 ((laws hR).trans (hR1_k_b δ δγ) hR1_final)
    exact ⟨hle_final, fun _ => hR1_final⟩

/-- For every `0 < γ`, `ω ^ (lastExp γ) ∣ γ`. -/
theorem opow_lastExp_dvd {γ : O} (gp : 0 < γ) : (ω : O) ^ (lastExp γ) ∣ γ := by
  have hsp := lastSplit_spec gp.ne'
  obtain ⟨β, hβ⟩ := Wilken2021.principal_eq_opow hsp.2.1 hsp.2.2.1
  have hlast : lastExp γ = β := by
    unfold lastExp
    rw [← hβ, log_opow one_lt_omega0]
  have hd := hsp.2.2.2
  rw [hlast, hβ]
  nth_rw 2 [hsp.1]
  exact dvd_add hd (dvd_refl _)

/-- **General `lastExp γ` native terminal-wall lower bound**:
whenever `α < A`, `IsEps α`, `0 < γ`, and `muVal R α = ω^γ < α`,
`powerTail R α γ (lhVal (lastExp γ)) ≤ lhVal α`
(i.e. `kappaVal R α * ω^γ + kappaVal R α * γ + lhVal (lastExp γ) ≤ lhVal α`). -/
theorem terminal_wall_lastExp_lower_of_mu {R : Rows} (hR : presents (· ≤ 2) false R)
    {α γ : O} (aA : α < A) (ae : (ω : O) ^ α = α)
    (gp : 0 < γ) (μ : muVal R α = (ω : O) ^ γ) (small : (ω : O) ^ γ < α) :
    powerTail R α γ (lhVal (lastExp γ)) ≤ lhVal α := by
  have hlast_lt : lastExp γ < α :=
    (lastExp_le_self γ).trans_lt ((right_le_opow γ one_lt_omega0).trans_lt small)
  have hstep := (power_slot_tail_of_opow_dvd hR aA ae gp μ small
    (lastExp γ) hlast_lt γ gp le_rfl (opow_lastExp_dvd gp)).1
  have hnv : nuVal R α ((ω : O) ^ γ) = kappaVal R α * (ω : O) ^ γ :=
    nuVal_power_exact_of_small hR aA ae (μ ▸ small) gp μ.ge
  simpa only [powerTail, mul_add, hnv] using hstep

/-- **General exact terminal `lh2`** whenever `α < A`, `IsEps α`, `0 < γ`, and `muVal R α = ω^γ < α`:
`lh2 R (nuVal R α (muVal R α)) = kappaVal R α * ω^γ + kappaVal R α * γ`. -/
theorem terminal_lh2_exact_of_mu {R : Rows} (hR : presents (· ≤ 2) false R)
    {α γ : O} (aA : α < A) (ae : (ω : O) ^ α = α)
    (gp : 0 < γ) (μ : muVal R α = (ω : O) ^ γ) (small : (ω : O) ^ γ < α) :
    lh2 R (nuVal R α (muVal R α)) = kappaVal R α * (ω : O) ^ γ + kappaVal R α * γ := by
  obtain ⟨a1, ai⟩ := admissible_epsilon ae
  let k := kappaVal R α
  let m : O := (ω : O) ^ γ
  have kp : 0 < k := zero_lt_one.trans (native_kappa_gt_one hR aA ae)
  have hnv : nuVal R α m = k * m := nuVal_power_exact_of_small hR aA ae (μ ▸ small) gp μ.ge
  have hbounds := terminal_wall_power_bounds hR aA ae gp μ.symm (μ ▸ small)
  have hN := nuVal_mem_nuSet hR a1 aA ai (le_refl (muVal R α))
  have hlh2_spec := isLhK_two_lh2_of_mem_compI hR aA hN.1
  let top := k * m + k * γ
  have htop_le_lh : top ≤ lhVal α := by
    simpa only [powerTail, mul_add, add_zero] using hbounds.1
  have htop_bar : top ∈ blockJBar R α (muVal R α) := by
    rw [blockJBar, if_neg (lt_irrefl _), μ, hnv]
    exact ⟨le_self_add, htop_le_lh⟩
  have htop_dvd : k ∣ top := dvd_add (dvd_mul_right k m) (dvd_mul_right k γ)
  have hR2_top : R 2 (nuVal R α (muVal R α)) top :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai le_rfl).2 ⟨htop_bar, htop_dvd⟩
  apply le_antisymm
  · have hmem : lh2 R (nuVal R α (muVal R α)) ∈ blockJBar R α (muVal R α) ∧
        k ∣ lh2 R (nuVal R α (muVal R α)) :=
      (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai le_rfl).1 hlh2_spec.1
    obtain ⟨q, hq⟩ := hmem.2
    have hlt_top_add : lh2 R (nuVal R α (muVal R α)) < k * (m + γ + 1) := by
      have h2 := (nuVal_le_lh2_le_lhVal hR a1 aA ai (ξ := muVal R α) le_rfl).2.1.trans_lt hbounds.2
      simpa only [powerTail, mul_add_one] using h2
    rw [hq] at hlt_top_add
    have hq_lt : q < m + γ + 1 :=
      (Ordinal.isNormal_mul_right kp).strictMono.lt_iff_lt.1 hlt_top_add
    have hq_le : q ≤ m + γ := Order.lt_add_one_iff.1 hq_lt
    calc lh2 R (nuVal R α (muVal R α)) = k * q := hq
      _ ≤ k * (m + γ) := mul_le_mul_right hq_le k
      _ = top := mul_add k m γ
  · exact hlh2_spec.2 top hR2_top

/-- **Strict `lh2 < lhVal` separation at EVERY limit-degree `γ`** with `muVal R α = ω^γ < α`. -/
theorem terminal_lh2_lt_lhVal_of_limit_mu {R : Rows} (hR : presents (· ≤ 2) false R)
    {α γ : O} (aA : α < A) (ae : (ω : O) ^ α = α)
    (hlim : Order.IsSuccLimit γ) (μ : muVal R α = (ω : O) ^ γ) (small : (ω : O) ^ γ < α) :
    lh2 R (nuVal R α (muVal R α)) < lhVal α := by
  rw [terminal_lh2_exact_of_mu hR aA ae hlim.pos μ small]
  have hlast_pos : 0 < lastExp γ := by
    have hsp := lastSplit_spec hlim.ne_bot
    obtain ⟨β, hβ⟩ := Wilken2021.principal_eq_opow hsp.2.1 hsp.2.2.1
    have hlast : lastExp γ = β := by unfold lastExp; rw [← hβ, log_opow one_lt_omega0]
    rw [hlast]
    refine pos_iff_ne_zero.2 fun hβ0 => ?_
    have h1 : (lastSplit γ).2 = 1 := by rw [← hβ, hβ0, opow_zero]
    rw [hsp.1, h1] at hlim
    exact Order.not_isSuccLimit_succ (lastSplit γ).1
      (by simpa only [Order.succ_eq_add_one] using hlim)
  have hlast_lt_A : lastExp γ < A :=
    ((lastExp_le_self γ).trans_lt ((right_le_opow γ one_lt_omega0).trans_lt small)).trans aA
  have hlh_pos : 0 < lhVal (lastExp γ) :=
    hlast_pos.trans_le ((le_kappaVal hR hlast_lt_A).trans (kappaVal_le_lhVal hR hlast_lt_A))
  have hlow := terminal_wall_lastExp_lower_of_mu hR aA ae hlim.pos μ small
  rw [powerTail, mul_add] at hlow
  exact (lt_add_of_pos_right _ hlh_pos).trans_le hlow

/-! ### Section 3: Unconditional `lastExp γ` Native Wall Lower Bounds Across ALL `a < Γ₀` -/

/-- **UNCONDITIONAL universal `lastExp γ` native terminal-wall lower bound** across EVERY
shifted binary Veblen ordinal `a = veblen γ (veblenShift γ t) < Γ₀` (`0 < γ < Γ₀`):
`a * ω^γ + a * γ + lhVal (lastExp γ) ≤ lhVal a`. -/
theorem shifted_veblen_native_wall_lastExp_lower {R : Rows} (hR : presents (· ≤ 2) false R)
    {γ t : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (eg : veblen γ (veblenShift γ t) < Γ₀) :
    let a := veblen γ (veblenShift γ t)
    a * (ω : O) ^ γ + a * γ + lhVal (lastExp γ) ≤ lhVal a := by
  dsimp only
  let a := veblen γ (veblenShift γ t)
  have E : IsEps a := (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp _)
  have aA : a < A := eg.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have H := shifted_veblen_all_gamma_bridge hR gp gΓ eg
  have nkap : kappaVal R a = a := H.1.trans H.2.1
  have hμ_ge : (ω : O) ^ γ ≤ muVal R a := H.2.2.1 ▸ H.2.2.2.1
  have hμ_small : muVal R a < a := H.2.2.2.2.1
  rcases hμ_ge.eq_or_lt with hμ_eq | hμ_gt
  · have hlow := terminal_wall_lastExp_lower_of_mu hR aA E gp hμ_eq.symm (hμ_eq ▸ hμ_small)
    simpa only [powerTail, nkap, mul_add] using hlow
  · have γa : γ < a :=
      (lt_veblen_zero_of_lt_gamma0 gΓ).trans_le (veblen_le_veblen_iff_right.2 zero_le)
    have hlh_lt_a : lhVal (lastExp γ) < a := by
      have h := lhVal_lt_kappaVal_of_lt hR ((lastExp_le_self γ).trans_lt γa) aA
      rwa [nkap] at h
    have hlt_ceil : a * (ω : O) ^ γ + a * γ + lhVal (lastExp γ) < a * (ω : O) ^ γ + a * (γ + 1) := by
      rw [mul_add_one, ← add_assoc (a * (ω : O) ^ γ) (a * γ) a]
      exact (add_lt_add_iff_left _).2 hlh_lt_a
    obtain ⟨η, ηp, hη⟩ := muVal_exists_opow hR aA E
    have hγη : γ < η := (opow_lt_opow_iff_right one_lt_omega0).1 (hη ▸ hμ_gt)
    have hγ1_le : γ + 1 ≤ η := Order.add_one_le_of_lt hγη
    have hnu_η : nuVal R a ((ω : O) ^ η) = a * (ω : O) ^ η := by
      have N := nuVal_power_exact_of_small hR aA E hμ_small ηp hη.ge
      rwa [nkap] at N
    have hnu_le_lh : a * (ω : O) ^ η ≤ lhVal a := by
      obtain ⟨a1, ai⟩ := admissible_epsilon E
      rw [← hnu_η, ← hη]
      exact (nuVal_le_lh2_le_lhVal hR a1 aA ai le_rfl).1.trans
        (nuVal_le_lh2_le_lhVal hR a1 aA ai le_rfl).2.1
    have hγ1_lt : a * (γ + 1) < a * (ω : O) ^ (γ + 1) := by
      have h1 : γ + 1 < (ω : O) ^ (γ + 1) := by
        rw [opow_add_one]
        have hle : γ ≤ (ω : O) ^ γ := right_le_opow γ one_lt_omega0
        have hlt1 : γ + 1 ≤ (ω : O) ^ γ + 1 := add_le_add_left hle 1
        have hlt2 : (ω : O) ^ γ + 1 < (ω : O) ^ γ * ω := by
          calc (ω : O) ^ γ + 1 < (ω : O) ^ γ + (ω : O) ^ γ :=
                (add_lt_add_iff_left _).2 ((opow_zero (ω : O)).symm.trans_lt
                  ((opow_lt_opow_iff_right one_lt_omega0).2 gp))
            _ = (ω : O) ^ γ * 2 := by rw [← one_add_one_eq_two, mul_add_one, mul_one]
            _ < (ω : O) ^ γ * ω :=
                mul_lt_mul_of_pos_left (by exact_mod_cast natCast_lt_omega0 2) (opow_pos γ omega0_pos)
        exact hlt1.trans_lt hlt2
      exact mul_lt_mul_of_pos_left h1 (one_lt_of_eps E).pos
    have hP : IsPrincipal (· + ·) (a * (ω : O) ^ (γ + 1)) := by
      have P0 : (ω : O) ^ (a + (γ + 1)) = a * (ω : O) ^ (γ + 1) := by rw [opow_add, E]
      exact P0 ▸ isPrincipal_add_omega0_opow _
    have h1 : a * (ω : O) ^ γ < a * (ω : O) ^ (γ + 1) :=
      mul_lt_mul_of_pos_left ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one γ))
        (one_lt_of_eps E).pos
    have hceil_lt : a * (ω : O) ^ γ + a * (γ + 1) < a * (ω : O) ^ (γ + 1) := hP h1 hγ1_lt
    exact ((hlt_ceil.trans hceil_lt).le.trans
      (mul_le_mul_right (opow_le_opow_right omega0_pos hγ1_le) a)).trans hnu_le_lh

/-- **UNCONDITIONAL reduction at every transfinite Veblen zero anchor `φ(γ, 0)` (`0 < γ < Γ₀`)**:
whenever `(trackingPair [] (lastExp γ)).total ≤ lhVal (lastExp γ)`, we have
`(trackingPair [] (veblen γ 0)).total ≤ lhVal (veblen γ 0)`. -/
theorem veblen_zero_repaired_le_native_of_lastExp {R : Rows} (hR : presents (· ≤ 2) false R)
    {γ : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (hlast : (trackingPair [] (lastExp γ)).total ≤ lhVal (lastExp γ)) :
    (trackingPair [] (veblen γ 0)).total ≤ lhVal (veblen γ 0) := by
  have eg : veblen γ (veblenShift γ 0) < Γ₀ := by
    rw [veblenShift_zero]
    exact veblen_lt_gamma0_of_lt gΓ isSuccLimit_gamma0_local.bot_lt
  have hlow := shifted_veblen_native_wall_lastExp_lower hR gp gΓ eg
  dsimp only at hlow
  rw [veblenShift_zero] at hlow
  rw [veblen_zero_repaired_global_wall_exact gp gΓ]
  exact (add_le_add_right hlast _).trans hlow

/-- **100% UNCONDITIONAL full repaired-Wilken ≤ native wall at EVERY Veblen zero anchor
`φ(γ, 0)` with `0 < γ < φ(2, 0)`** (including `φ(ω^n, 0)`, `φ(ω^ω, 0)`, `φ(ε₀, 0)`, `φ(ε_ω, 0)`, ...). -/
theorem veblen_zero_repaired_le_native_below_phi_two {R : Rows} (hR : presents (· ≤ 2) false R)
    {γ : O} (gp : 0 < γ) (hγU : γ < unit) :
    (trackingPair [] (veblen γ 0)).total ≤ lhVal (veblen γ 0) := by
  have hunit_lt_gamma0 : unit < Γ₀ := by
    change veblen 2 0 < Γ₀
    exact veblen_lt_gamma0_of_lt
      ((by exact_mod_cast natCast_lt_omega0 2 : (2 : O) < ω).trans omega0_lt_gamma0_local)
      isSuccLimit_gamma0_local.bot_lt
  have hlast_lt : lastExp γ < unit := (lastExp_le_self γ).trans_lt hγU
  have hEW : ExactWall (lastExp γ) := (exactWall_and_kappa_below_phi_two hR _ hlast_lt).1
  exact veblen_zero_repaired_le_native_of_lastExp hR gp (hγU.trans hunit_lt_gamma0) hEW.ge

/-- **Concrete unconditional landmark**: at `a = φ(ω^(n+1), 0)` (`n : ℕ`),
`(trackingPair [] a).total = a * ω^(ω^(n+1)) + a * ω^(n+1) + (n + 1) ≤ lhVal a`. -/
theorem phi_omega_pow_nat_zero_repaired_le_native {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) :
    let γ : O := (ω : O) ^ ((n + 1 : ℕ) : O)
    let a := veblen γ 0
    (trackingPair [] a).total = a * (ω : O) ^ γ + a * γ + ((n + 1 : ℕ) : O) ∧
    (trackingPair [] a).total ≤ lhVal a := by
  dsimp only
  let γ : O := (ω : O) ^ ((n + 1 : ℕ) : O)
  have gp : 0 < γ := opow_pos _ omega0_pos
  have hU_eps : IsEps unit := (veblen_zero_apply _).symm.trans
    (veblen_veblen_of_lt (by exact_mod_cast Nat.succ_pos 1 : (0 : O) < (2 : O)) 0)
  have hγU : γ < unit := by
    rw [← hU_eps]
    exact (opow_lt_opow_iff_right one_lt_omega0).2
      ((natCast_lt_omega0 (n + 1)).trans_le (omega0_le_of_opow_self hU_eps))
  have hunit_lt_gamma0 : unit < Γ₀ := by
    change veblen 2 0 < Γ₀
    exact veblen_lt_gamma0_of_lt
      ((by exact_mod_cast natCast_lt_omega0 2 : (2 : O) < ω).trans omega0_lt_gamma0_local)
      isSuccLimit_gamma0_local.bot_lt
  have hW := veblen_zero_repaired_global_wall_exact gp (hγU.trans hunit_lt_gamma0)
  dsimp only at hW
  rw [lastExp_opow] at hW
  have hnat : (trackingPair [] ((n + 1 : ℕ) : O)).total = ((n + 1 : ℕ) : O) := by
    have hEW := (exactWall_and_kappa_below_phi_two hR ((n + 1 : ℕ) : O)
      ((natCast_lt_omega0 _).trans_le (omega0_le_of_opow_self hU_eps))).1
    exact hEW.symm.trans (lhVal_nat_eq hR (n + 1))
  rw [hnat] at hW
  exact ⟨hW, veblen_zero_repaired_le_native_below_phi_two hR gp hγU⟩

/-- **Concrete unconditional landmark**: at `a = φ(ω^ω, 0)`,
`(trackingPair [] a).total = a * ω^(ω^ω) + a * ω^ω + (ω + 1) ≤ lhVal a`. -/
theorem phi_omega_pow_omega_zero_repaired_le_native {R : Rows} (hR : presents (· ≤ 2) false R) :
    let γ : O := (ω : O) ^ (ω : O)
    let a := veblen γ 0
    (trackingPair [] a).total = a * (ω : O) ^ γ + a * γ + (ω + 1) ∧
    (trackingPair [] a).total ≤ lhVal a := by
  dsimp only
  let γ : O := (ω : O) ^ (ω : O)
  have gp : 0 < γ := opow_pos _ omega0_pos
  have hU_eps : IsEps unit := (veblen_zero_apply _).symm.trans
    (veblen_veblen_of_lt (by exact_mod_cast Nat.succ_pos 1 : (0 : O) < (2 : O)) 0)
  have hωU : (ω : O) < unit := by
    exact (omega0_le_of_opow_self hU_eps).lt_of_ne fun heq => by
      have h1 : (ω : O) ^ (ω : O) = ω :=
        calc (ω : O) ^ (ω : O) = (ω : O) ^ unit := by rw [heq]
          _ = unit := hU_eps
          _ = ω := heq.symm
      exact ((isNormal_opow one_lt_omega0).strictMono one_lt_omega0).ne
        (by simpa only [opow_one] using h1.symm)
  have hγU : γ < unit := by
    rw [← hU_eps]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 hωU
  have hunit_lt_gamma0 : unit < Γ₀ := by
    change veblen 2 0 < Γ₀
    exact veblen_lt_gamma0_of_lt
      ((by exact_mod_cast natCast_lt_omega0 2 : (2 : O) < ω).trans omega0_lt_gamma0_local)
      isSuccLimit_gamma0_local.bot_lt
  have hW := veblen_zero_repaired_global_wall_exact gp (hγU.trans hunit_lt_gamma0)
  dsimp only at hW
  rw [lastExp_opow] at hW
  have hEWω : ExactWall (ω : O) := (exactWall_and_kappa_below_phi_two hR ω hωU).1
  have hlhω : lhVal (ω : O) = ω + 1 := RnKappaRecursion.lhVal_omega
  rw [← hEWω, hlhω] at hW
  exact ⟨hW, veblen_zero_repaired_le_native_below_phi_two hR gp hγU⟩

/-- **Concrete unconditional landmark**: at `a = φ(ε₀, 0)`,
`(trackingPair [] a).total = a * ω^(ε₀) + a * ε₀ + (ε₀ * ω + ε₀) ≤ lhVal a`. -/
theorem phi_eps0_zero_repaired_le_native {R : Rows} (hR : presents (· ≤ 2) false R) :
    let γ : O := veblen 1 0
    let a := veblen γ 0
    (trackingPair [] a).total = a * (ω : O) ^ γ + a * γ + (γ * ω + γ) ∧
    (trackingPair [] a).total ≤ lhVal a := by
  dsimp only
  let γ : O := veblen 1 0
  have hEγ : IsEps γ := (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt zero_lt_one 0)
  have gp : 0 < γ := (one_lt_of_eps hEγ).pos
  have hγU : γ < unit := by
    change veblen 1 0 < veblen 2 0
    have h12 : (1 : O) < 2 := by exact_mod_cast Nat.one_lt_two
    have hfix : veblen 1 (veblen 2 0) = veblen 2 0 := veblen_veblen_of_lt h12 0
    have h0lt : (0 : O) < veblen 2 0 :=
      (one_lt_of_eps ((veblen_zero_apply _).symm.trans
        (veblen_veblen_of_lt (zero_lt_one.trans h12) 0))).pos
    exact hfix ▸ (veblen_right_strictMono 1) h0lt
  have hunit_lt_gamma0 : unit < Γ₀ := by
    change veblen 2 0 < Γ₀
    exact veblen_lt_gamma0_of_lt
      ((by exact_mod_cast natCast_lt_omega0 2 : (2 : O) < ω).trans omega0_lt_gamma0_local)
      isSuccLimit_gamma0_local.bot_lt
  have hW := veblen_zero_repaired_global_wall_exact gp (hγU.trans hunit_lt_gamma0)
  dsimp only at hW
  rw [lastExp_of_isEps hEγ] at hW
  have hEWγ : ExactWall γ := (exactWall_and_kappa_below_phi_two hR γ hγU).1
  have hlhγ : lhVal γ = γ * ω + γ := by
    have h1 := WilkenBridgeVeblenZeroWalls.finite_veblen_zero_native_wall_exact hR 0
    simpa only [DotWilkenBridgeFiniteVeblenUpper.forkBase, Nat.cast_zero, zero_add,
      Nat.cast_one, opow_one, mul_one] using h1.1
  rw [← hEWγ, hlhγ] at hW
  exact ⟨hW, veblen_zero_repaired_le_native_below_phi_two hR gp hγU⟩

/-! ### Section 4: Band `μ`-Constancy Residual Climb (`lastExp γ + logend t`) & `φ(ω, ω)` Closure -/

/-- Band-level `μ`-constancy hypothesis on `[0, t]` along the `γ`-th binary Veblen band:
every `s ≤ t` has `muVal R (veblen γ s) = ω^γ`. -/
def BandSameMu (R : Rows) (γ t : O) : Prop :=
  ∀ s ≤ t, muVal R (veblen γ s) = (ω : O) ^ γ

private theorem finite_add_absorb_of_omega_le {r x : O} (hr : r < ω) (hx : (ω : O) ≤ x) :
    r + x = x := by
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hr
  have h : ((n : ℕ) : O) + ω = ω := Ordinal.natCast_add_omega0 n
  rw [← Ordinal.add_sub_cancel_of_le hx, ← add_assoc, h]

/-- Under `BandSameMu R γ t` (`0 < γ < Γ₀`, `t < veblen γ 0`), for every `n : ℕ` with
`ω^n ∣ t`, `powerTail R (veblen γ t) γ (lhVal (lastExp γ) + n) ≤ lhVal (veblen γ t)`. -/
theorem transfinite_band_native_wall_add_nat_of_sameMu {R : Rows} (hR : presents (· ≤ 2) false R)
    {γ : O} (gp : 0 < γ) (gΓ : γ < Γ₀) :
    ∀ n : ℕ, ∀ t < veblen γ 0, (0 < t ∨ n = 0) → (ω : O) ^ (n : O) ∣ t →
      BandSameMu R γ t →
      powerTail R (veblen γ t) γ (lhVal (lastExp γ) + (n : O)) ≤ lhVal (veblen γ t) := by
  intro n
  induction n with
  | zero =>
    intro t ht _ _ hμ
    simp only [Nat.cast_zero, add_zero]
    let a := veblen γ t
    have hsh : veblenShift γ t = t := veblenShift_eq_self_of_lt_veblen_zero ht
    have aΓ : a < Γ₀ := veblen_lt_gamma0_of_lt gΓ
      (ht.trans (veblen_lt_gamma0_of_lt gΓ isSuccLimit_gamma0_local.bot_lt))
    have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
    have E : IsEps a := (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp t)
    have hH := shifted_veblen_all_gamma_bridge hR gp gΓ (show veblen γ (veblenShift γ _) < Γ₀ by rwa [hsh])
    have hsmall : (ω : O) ^ γ < a := by
      have h := hH.2.2.2.2.1
      rw [hsh, hμ t le_rfl] at h
      exact h
    exact terminal_wall_lastExp_lower_of_mu hR aA E gp (hμ t le_rfl) hsmall
  | succ n ih =>
    intro t ht htp hdvd hμ
    have ht_pos : 0 < t := htp.resolve_right (Nat.succ_ne_zero n)
    let a := veblen γ t
    have hsh : veblenShift γ t = t := veblenShift_eq_self_of_lt_veblen_zero ht
    have aΓ : a < Γ₀ := veblen_lt_gamma0_of_lt gΓ
      (ht.trans (veblen_lt_gamma0_of_lt gΓ isSuccLimit_gamma0_local.bot_lt))
    have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
    have E : IsEps a := (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp t)
    have hH := shifted_veblen_all_gamma_bridge hR gp gΓ (show veblen γ (veblenShift γ _) < Γ₀ by rwa [hsh])
    have nkap : kappaVal R a = a := by
      have h := hH.1.trans hH.2.1
      rwa [hsh] at h
    have hμa : muVal R a = (ω : O) ^ γ := hμ t le_rfl
    have hsmall : (ω : O) ^ γ < a := by
      have h := hH.2.2.2.2.1
      rw [hsh, hμa] at h
      exact h
    have hdvd_n : (ω : O) ^ (n : O) ∣ t :=
      dvd_trans (opow_dvd_opow_of_le (by exact_mod_cast Nat.le_succ n)) hdvd
    have hreach := ih t ht (Or.inl ht_pos) hdvd_n hμ
    have γa : γ < a :=
      (lt_veblen_zero_of_lt_gamma0 gΓ).trans_le (veblen_le_veblen_iff_right.2 zero_le)
    have hlh_lt_a : lhVal (lastExp γ) < a := by
      have h := lhVal_lt_kappaVal_of_lt hR ((lastExp_le_self γ).trans_lt γa) aA
      rwa [nkap] at h
    have hn_lt_a : (n : O) < a :=
      (natCast_lt_omega0 n).trans_le (omega0_le_of_opow_self E)
    have hjk : lhVal (lastExp γ) + (n : O) < kappaVal R a :=
      nkap.symm ▸ (Wilken2021.epsP₁₉ E).1 hlh_lt_a hn_lt_a
    have ht_lim : Order.IsSuccLimit t := by
      have hω_dvd : (ω : O) ∣ t := by
        simpa only [opow_one] using dvd_trans
          (opow_dvd_opow_of_le (by exact_mod_cast Nat.succ_pos n : (1 : O) ≤ ((n + 1 : ℕ) : O)))
          hdvd
      obtain ⟨q, hq⟩ := hω_dvd
      have hqp : 0 < q := by
        by_contra! hq0
        rw [nonpos_iff_eq_zero.1 hq0, mul_zero] at hq
        exact ht_pos.ne' hq
      rw [hq]
      exact Ordinal.isSuccLimit_mul_left isSuccLimit_omega0 hqp
    have hcof : ∀ z < a, ∃ β, z < β ∧ β < a ∧ (ω : O) ^ β = β ∧ muVal R β = (ω : O) ^ γ ∧
        powerTail R β γ (lhVal (lastExp γ) + (n : O)) ≤ lhVal β := by
      intro z hz
      have hsup : a = ⨆ δ : Set.Iio t, veblen γ δ.1 :=
        (isNormal_veblen γ).apply_of_isSuccLimit ht_lim
      rw [hsup] at hz
      obtain ⟨⟨δ, hδt⟩, hzδ⟩ := (Ordinal.lt_iSup_iff).1 hz
      obtain ⟨s, hδs, hst, hsdvd⟩ := cofinal_opow_dvd ht_pos
        (by simpa only [Nat.cast_succ] using hdvd) δ hδt
      have hsp : 0 < s := zero_le.trans_lt hδs
      refine ⟨veblen γ s, hzδ.trans ((veblen_right_strictMono γ) hδs),
        (veblen_right_strictMono γ) hst,
        (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp s),
        hμ s hst.le,
        ih s (hst.trans ht) (Or.inl hsp) hsdvd (fun u hus => hμ u (hus.trans hst.le))⟩
    have hbc : powerTail R a γ (lhVal (lastExp γ) + (n : O)) + 1 < coreBound :=
      HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt
        (hreach.trans_lt (lhVal_lt_coreBound aA))
    have hR1 : R 1 (kappaVal R a) (powerTail R a γ (lhVal (lastExp γ) + (n : O)) + 1) :=
      power_tail_succ_of_cofinal_copy hR aA E gp hμa hsmall hjk hreach hcof hbc
    have hle := (kappaVal_spec hR aA).2.1.2 hR1
    simpa only [powerTail, Nat.cast_succ, add_assoc] using hle

/-- **Closure at `a = φ(γ, ω)` (`0 < γ < Γ₀`) under `BandSameMu R γ ω`**:
whenever `(trackingPair [] (lastExp γ)).total ≤ lhVal (lastExp γ)`,
`(trackingPair [] (veblen γ ω)).total ≤ lhVal (veblen γ ω)`. -/
theorem phi_gamma_omega_repaired_le_native_of_sameMu {R : Rows} (hR : presents (· ≤ 2) false R)
    {γ : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (hμ : BandSameMu R γ ω)
    (hlast : (trackingPair [] (lastExp γ)).total ≤ lhVal (lastExp γ)) :
    (trackingPair [] (veblen γ ω)).total ≤ lhVal (veblen γ ω) := by
  have hE0 : IsEps (veblen γ 0) := (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp 0)
  have hω_lt : (ω : O) < veblen γ 0 := by
    calc (ω : O) = (ω : O) ^ (1 : O) := (opow_one ω).symm
      _ < (ω : O) ^ veblen γ 0 := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps hE0)
      _ = veblen γ 0 := hE0
  have hdvd : (ω : O) ^ ((1 : ℕ) : O) ∣ (ω : O) := by
    simp only [Nat.cast_one, opow_one, dvd_refl]
  have hlow := transfinite_band_native_wall_add_nat_of_sameMu hR gp gΓ 1 ω hω_lt
    (Or.inl omega0_pos) hdvd hμ
  have hsh : veblenShift γ ω = ω := veblenShift_eq_self_of_lt_veblen_zero hω_lt
  have aΓ : veblen γ ω < Γ₀ := veblen_lt_gamma0_of_lt gΓ omega0_lt_gamma0_local
  have hH := shifted_veblen_all_gamma_bridge hR gp gΓ (show veblen γ (veblenShift γ _) < Γ₀ by rwa [hsh])
  have nkap : kappaVal R (veblen γ ω) = veblen γ ω := by
    have h := hH.1.trans hH.2.1
    rwa [hsh] at h
  rw [powerTail, nkap, mul_add, Nat.cast_one, ← add_assoc] at hlow
  rw [shifted_veblen_repaired_wall_omega gp gΓ]
  exact (add_le_add_left (add_le_add_right hlast _) 1).trans hlow

/-- **Closure at the first non-absorptive interaction point `a = φ(ω, ω)`** under `BandSameMu R ω ω`:
`(trackingPair [] a).total = a * ω^ω + a * ω + 2 ≤ lhVal a`. -/
theorem phi_omega_omega_repaired_le_native_of_sameMu {R : Rows} (hR : presents (· ≤ 2) false R)
    (hμ : BandSameMu R ω ω) :
    let a := veblen (ω : O) ω
    (trackingPair [] a).total = a * (ω : O) ^ (ω : O) + a * ω + 2 ∧
    (trackingPair [] a).total ≤ lhVal a := by
  dsimp only
  have hlastω : lastExp (ω : O) = 1 := by simpa only [opow_one] using lastExp_opow (1 : O)
  have h1 : (trackingPair [] (lastExp (ω : O))).total ≤ lhVal (lastExp (ω : O)) := by
    rw [hlastω]
    have hU_eps : IsEps unit := (veblen_zero_apply _).symm.trans
      (veblen_veblen_of_lt (by exact_mod_cast Nat.succ_pos 1 : (0 : O) < (2 : O)) 0)
    exact (exactWall_and_kappa_below_phi_two hR 1 (one_lt_of_eps hU_eps)).1.ge
  exact ⟨(phi_omega_omega_repaired_wall_exact).2.2,
    phi_gamma_omega_repaired_le_native_of_sameMu hR omega0_pos omega0_lt_gamma0_local hμ h1⟩

/-- **Full transfinite `logend t` residual climb whenever `lastExp γ < ω`**:
for EVERY `0 < γ < Γ₀` with `lastExp γ < ω` (including `γ = ω`, `γ = ω^n`, `γ = η + ω^n`),
EVERY `t < veblen γ 0`, and EVERY `j < veblen γ 0` with `ω^j ∣ t`, under `BandSameMu R γ t`:
`powerTail R (veblen γ t) γ (lhVal (lastExp γ) + lhVal j) ≤ lhVal (veblen γ t)`. -/
theorem transfinite_band_native_wall_of_dvd_finite_lastExp {R : Rows}
    (hR : presents (· ≤ 2) false R) {γ : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (hfin : lastExp γ < ω) :
    ∀ j < veblen γ 0, ∀ t < veblen γ 0, 0 < t → (ω : O) ^ j ∣ t → BandSameMu R γ t →
      powerTail R (veblen γ t) γ (lhVal (lastExp γ) + lhVal j) ≤ lhVal (veblen γ t) := by
  have hlh_fin : lhVal (lastExp γ) < ω := by
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 hfin
    rw [hm, lhVal_nat_eq hR m]
    exact natCast_lt_omega0 m
  intro j
  induction j using Ordinal.limitRecOn with
  | zero =>
    intro _ t ht _ _ hμ
    simpa only [lhVal_zero, Nat.cast_zero, add_zero] using
      transfinite_band_native_wall_add_nat_of_sameMu hR gp gΓ 0 t ht (Or.inr rfl) (by simp) hμ
  | add_one j ih =>
    intro hj1 t ht htp hdvd hμ
    let a := veblen γ t
    have hj : j < veblen γ 0 := (lt_add_one j).trans hj1
    have hsh : veblenShift γ t = t := veblenShift_eq_self_of_lt_veblen_zero ht
    have aΓ : a < Γ₀ := veblen_lt_gamma0_of_lt gΓ
      (ht.trans (veblen_lt_gamma0_of_lt gΓ isSuccLimit_gamma0_local.bot_lt))
    have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
    have E : IsEps a := (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp t)
    have hH := shifted_veblen_all_gamma_bridge hR gp gΓ (show veblen γ (veblenShift γ _) < Γ₀ by rwa [hsh])
    have nkap : kappaVal R a = a := by
      have h := hH.1.trans hH.2.1; rwa [hsh] at h
    have hμa : muVal R a = (ω : O) ^ γ := hμ t le_rfl
    have hsmall : (ω : O) ^ γ < a := by
      have h := hH.2.2.2.2.1; rw [hsh, hμa] at h; exact h
    have hdvd_j : (ω : O) ^ j ∣ t := dvd_trans (opow_dvd_opow_of_le (lt_add_one j).le) hdvd
    have hreach := ih hj t ht htp hdvd_j hμ
    have hj_lt_a : j < a := hj.trans_le (veblen_le_veblen_iff_right.2 zero_le)
    have hlhj_lt_a : lhVal j < a := by
      have h := lhVal_lt_kappaVal_of_lt hR hj_lt_a aA; rwa [nkap] at h
    have hjk : lhVal (lastExp γ) + lhVal j < kappaVal R a :=
      nkap.symm ▸ (Wilken2021.epsP₁₉ E).1
        (hlh_fin.trans_le (omega0_le_of_opow_self E)) hlhj_lt_a
    have ht_lim : Order.IsSuccLimit t := by
      have hω_dvd : (ω : O) ∣ t := by
        simpa only [opow_one] using dvd_trans
          (opow_dvd_opow_of_le (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one j)))) hdvd
      obtain ⟨q, hq⟩ := hω_dvd
      have hqp : 0 < q := by
        by_contra! hq0
        rw [nonpos_iff_eq_zero.1 hq0, mul_zero] at hq
        exact htp.ne' hq
      rw [hq]
      exact Ordinal.isSuccLimit_mul_left isSuccLimit_omega0 hqp
    have hcof : ∀ z < a, ∃ β, z < β ∧ β < a ∧ (ω : O) ^ β = β ∧ muVal R β = (ω : O) ^ γ ∧
        powerTail R β γ (lhVal (lastExp γ) + lhVal j) ≤ lhVal β := by
      intro z hz
      have hsup : a = ⨆ δ : Set.Iio t, veblen γ δ.1 :=
        (isNormal_veblen γ).apply_of_isSuccLimit ht_lim
      rw [hsup] at hz
      obtain ⟨⟨δ, hδt⟩, hzδ⟩ := (Ordinal.lt_iSup_iff).1 hz
      obtain ⟨s, hδs, hst, hsdvd⟩ := cofinal_opow_dvd htp hdvd δ hδt
      have hsp : 0 < s := zero_le.trans_lt hδs
      refine ⟨veblen γ s, hzδ.trans ((veblen_right_strictMono γ) hδs),
        (veblen_right_strictMono γ) hst,
        (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp s),
        hμ s hst.le,
        ih hj s (hst.trans ht) hsp hsdvd (fun u hus => hμ u (hus.trans hst.le))⟩
    have hbc : powerTail R a γ (lhVal (lastExp γ) + lhVal j) + 1 < coreBound :=
      HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt
        (hreach.trans_lt (lhVal_lt_coreBound aA))
    have hR1 : R 1 (kappaVal R a) (powerTail R a γ (lhVal (lastExp γ) + lhVal j) + 1) :=
      power_tail_succ_of_cofinal_copy hR aA E gp hμa hsmall hjk hreach hcof hbc
    have hle := (kappaVal_spec hR aA).2.1.2 hR1
    have hj1A : j + 1 < A :=
      (hj1.trans (veblen_lt_gamma0_of_lt gΓ isSuccLimit_gamma0_local.bot_lt)).trans
        RnGammaZero.gamma0_lt_canonicalAnswer
    rw [lhVal_succ_eq hR hj1A]
    simpa only [powerTail, add_assoc] using hle
  | limit j hjlim ih =>
    intro hjv t ht htp hdvd hμ
    let a := veblen γ t
    have hsh : veblenShift γ t = t := veblenShift_eq_self_of_lt_veblen_zero ht
    have aΓ : a < Γ₀ := veblen_lt_gamma0_of_lt gΓ
      (ht.trans (veblen_lt_gamma0_of_lt gΓ isSuccLimit_gamma0_local.bot_lt))
    have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
    have jA : j < A :=
      (hjv.trans (veblen_lt_gamma0_of_lt gΓ isSuccLimit_gamma0_local.bot_lt)).trans
        RnGammaZero.gamma0_lt_canonicalAnswer
    have E : IsEps a := (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp t)
    obtain ⟨a1, ai⟩ := admissible_epsilon E
    have hH := shifted_veblen_all_gamma_bridge hR gp gΓ (show veblen γ (veblenShift γ _) < Γ₀ by rwa [hsh])
    have hμa : muVal R a = (ω : O) ^ γ := hμ t le_rfl
    have hsmall : muVal R a < a := by
      have h := hH.2.2.2.2.1; rwa [hsh] at h
    have hj_lt_a : j < a := hjv.trans_le (veblen_le_veblen_iff_right.2 zero_le)
    have hω_le_j : (ω : O) ≤ j := Ordinal.omega0_le_of_isSuccLimit hjlim
    have hω_le_kj : (ω : O) ≤ kappaVal R j := hω_le_j.trans (le_kappaVal hR jA)
    have hω_le_lhj : (ω : O) ≤ lhVal j := hω_le_kj.trans (kappaVal_le_lhVal hR jA)
    have habs_lhj : lhVal (lastExp γ) + lhVal j = lhVal j :=
      finite_add_absorb_of_omega_le hlh_fin hω_le_lhj
    rw [habs_lhj]
    have hbase : kappaVal R a * ((ω : O) ^ γ + γ) ≤ lhVal a := by
      simpa only [powerTail, add_zero] using
        (terminal_wall_power_bounds hR aA E gp hμa.symm hsmall).1
    have hreach_k : powerTail R a γ (kappaVal R j) ≤ lhVal a := by
      by_contra! hlt
      let y := lhVal a - kappaVal R a * ((ω : O) ^ γ + γ)
      have hxy : kappaVal R a * ((ω : O) ^ γ + γ) + y = lhVal a :=
        Ordinal.add_sub_cancel_of_le hbase
      have hy_lt : y < kappaVal R j := by
        rw [powerTail] at hlt
        exact (add_lt_add_iff_left _).1 (hxy.trans_lt hlt)
      have ht' : kIndex y < j := (lt_kappaVal_iff_kIndex_lt hR jA).1 hy_lt
      have ht1 : kIndex y + 1 < j := hjlim.add_one_lt ht'
      have hmem := (kIndex_eq_iff_mem_compI hR (ht'.trans jA)).1 rfl
      have hy_lt_succ : y < lhVal (kIndex y + 1) := by
        rw [lhVal_succ_eq hR (ht1.trans jA)]
        exact Order.lt_add_one_iff.2 hmem.2
      have htdvd : (ω : O) ^ (kIndex y + 1) ∣ t := dvd_trans (opow_dvd_opow_of_le ht1.le) hdvd
      have hstep := ih (kIndex y + 1) ht1 (ht1.trans hjv) t ht htp htdvd hμ
      have hstep' : powerTail R a γ (lhVal (kIndex y + 1)) ≤ lhVal a :=
        (add_le_add_right le_add_self _).trans hstep
      exact lt_irrefl _ ((hxy.symm ▸ (add_lt_add_iff_left _).2 hy_lt_succ).trans_le hstep')
    have hkj_pos : 0 < kappaVal R j := hjlim.pos.trans_le (le_kappaVal hR jA)
    have hkj_le_lhj : kappaVal R j ≤ lhVal j := kappaVal_le_lhVal hR jA
    have hlhj_le_ka : lhVal j ≤ kappaVal R a :=
      (lhVal_lt_kappaVal_of_lt hR hj_lt_a aA).le
    have hRj : R 1 (kappaVal R j) (lhVal j) := (kappaVal_spec hR jA).2.1.1
    have hRlift : R 1 (powerTail R a γ (kappaVal R j)) (powerTail R a γ (lhVal j)) :=
      (smallInterval_recurrence hR a1 aA ai ((ω : O) ^ γ + γ) (kappaVal R j) (lhVal j)
        hkj_pos hkj_le_lhj hlhj_le_ka).1.2 hRj
    have hka_le_w : kappaVal R a ≤ powerTail R a γ (kappaVal R j) :=
      (Ordinal.le_mul_left _ ((opow_pos γ omega0_pos).trans_le le_self_add)).trans le_self_add
    have hRbase : R 1 (kappaVal R a) (powerTail R a γ (kappaVal R j)) :=
      (laws hR).between (kappaVal_spec hR aA).2.1.1 hka_le_w hreach_k
    exact (kappaVal_spec hR aA).2.1.2 ((laws hR).trans hRbase hRlift)

/-- **Full `lastExp γ + logend t` native lower bound** whenever `lastExp γ < ω`,
`t < veblen γ 0`, and `BandSameMu R γ t`:
`a * ω^γ + a * γ + lhVal (lastExp γ) + lhVal (logend t) ≤ lhVal a`. -/
theorem transfinite_band_native_wall_full_logend_of_finite_lastExp {R : Rows}
    (hR : presents (· ≤ 2) false R) {γ t : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (hfin : lastExp γ < ω) (ht : t < veblen γ 0) (hμ : BandSameMu R γ t) :
    let a := veblen γ t
    a * (ω : O) ^ γ + a * γ + lhVal (lastExp γ) + lhVal (logend t) ≤ lhVal a := by
  dsimp only
  let a := veblen γ t
  have hsh : veblenShift γ t = t := veblenShift_eq_self_of_lt_veblen_zero ht
  have aΓ : a < Γ₀ := veblen_lt_gamma0_of_lt gΓ
    (ht.trans (veblen_lt_gamma0_of_lt gΓ isSuccLimit_gamma0_local.bot_lt))
  have hH := shifted_veblen_all_gamma_bridge hR gp gΓ (show veblen γ (veblenShift γ _) < Γ₀ by rwa [hsh])
  have nkap : kappaVal R a = a := by
    have h := hH.1.trans hH.2.1; rwa [hsh] at h
  by_cases h0 : t = 0
  · subst h0
    have hlog : logend (0 : O) = 0 := Wilken2021.logend_eq_zero_iff.2 (Or.inl rfl)
    rw [hlog, lhVal_zero, add_zero]
    have hlow := shifted_veblen_native_wall_lastExp_lower hR gp gΓ
      (show veblen γ (veblenShift γ 0) < Γ₀ by rwa [hsh])
    simpa only [hsh] using hlow
  · have htp : 0 < t := pos_iff_ne_zero.2 h0
    have hlog_eq : logend t = lastExp t := by
      unfold logend lastExp
      rw [if_neg h0]
    have hdvd : (ω : O) ^ (logend t) ∣ t := hlog_eq ▸ opow_lastExp_dvd htp
    have hstep := transfinite_band_native_wall_of_dvd_finite_lastExp hR gp gΓ hfin
      (logend t) ((logend_le_self t).trans_lt ht) t ht htp hdvd hμ
    change kappaVal R a * ((ω : O) ^ γ + γ) + (lhVal (lastExp γ) + lhVal (logend t)) ≤ lhVal a at hstep
    rw [nkap, mul_add, ← add_assoc] at hstep
    exact hstep

/-! ### Section 5: `R1Calculator` `by decide` Checks Below `ε₀` -/

section NumericBelowEps0
open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero), by decide⟩
private def nOmegaSq : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 .zero, by decide⟩
private def nOmegaSqEnd : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero), by decide⟩
private def nOmegaCube : NONote := ⟨.oadd (.oadd .zero 3 .zero) 1 .zero, by decide⟩
private def nOmegaCubeEnd : NONote := ⟨.oadd (.oadd .zero 3 .zero) 1 (.oadd .zero 3 .zero), by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd (.oadd (.oadd .zero 1 .zero) 1 .zero) 1 .zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote :=
  ⟨.oadd (.oadd (.oadd .zero 1 .zero) 1 .zero) 1 (.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero)), by decide⟩

theorem r1calc_one_endpoint : endpoint nOne.val = nOne.val := by decide
theorem r1calc_two_endpoint : endpoint nTwo.val = nTwo.val := by decide
theorem r1calc_three_endpoint : endpoint nThree.val = nThree.val := by decide
theorem r1calc_omega_endpoint : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_omega_interval : intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem r1calc_omegaSq_endpoint : endpoint nOmegaSq.val = nOmegaSqEnd.val := by decide
theorem r1calc_omegaSq_interval : intervalCheck nOmegaSq nOmegaSqEnd = true := by decide
theorem r1calc_omegaCube_endpoint : endpoint nOmegaCube.val = nOmegaCubeEnd.val := by decide
theorem r1calc_omegaCube_interval : intervalCheck nOmegaCube nOmegaCubeEnd = true := by decide
theorem r1calc_omegaPowOmega_endpoint : endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val := by decide
theorem r1calc_omegaPowOmega_interval : intervalCheck nOmegaPowOmega nOmegaPowOmegaEnd = true := by decide

end NumericBelowEps0

#print axioms power_slot_tail_pull
#print axioms power_slot_tail_succ_of_cofinal_copy
#print axioms power_slot_tail_of_opow_dvd
#print axioms opow_lastExp_dvd
#print axioms terminal_wall_lastExp_lower_of_mu
#print axioms terminal_lh2_exact_of_mu
#print axioms terminal_lh2_lt_lhVal_of_limit_mu
#print axioms shifted_veblen_native_wall_lastExp_lower
#print axioms veblen_zero_repaired_le_native_of_lastExp
#print axioms veblen_zero_repaired_le_native_below_phi_two
#print axioms phi_omega_pow_nat_zero_repaired_le_native
#print axioms phi_omega_pow_omega_zero_repaired_le_native
#print axioms phi_eps0_zero_repaired_le_native
#print axioms transfinite_band_native_wall_add_nat_of_sameMu
#print axioms phi_gamma_omega_repaired_le_native_of_sameMu
#print axioms phi_omega_omega_repaired_le_native_of_sameMu
#print axioms transfinite_band_native_wall_of_dvd_finite_lastExp
#print axioms transfinite_band_native_wall_full_logend_of_finite_lastExp
#print axioms r1calc_one_endpoint
#print axioms r1calc_two_endpoint
#print axioms r1calc_three_endpoint
#print axioms r1calc_omega_endpoint
#print axioms r1calc_omega_interval
#print axioms r1calc_omegaSq_endpoint
#print axioms r1calc_omegaSq_interval
#print axioms r1calc_omegaCube_endpoint
#print axioms r1calc_omegaCube_interval
#print axioms r1calc_omegaPowOmega_endpoint
#print axioms r1calc_omegaPowOmega_interval

end
end LogicUnity.CrossRepo.WilkenBridgeTransfiniteLastExpNativeWalls
