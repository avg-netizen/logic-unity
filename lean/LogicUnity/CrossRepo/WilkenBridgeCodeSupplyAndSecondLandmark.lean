import LogicUnity.CrossRepo.DotWilkenBridgeNativeTowerSaturation
import LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower
import LogicUnity.CrossRepo.DotWilkenBridgePairedCofinality
import LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerMu

namespace LogicUnity.CrossRepo.WilkenBridgeCodeSupplyAndSecondLandmark
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open RnKappaIndex (laws)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows_refl rows2_rows1)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeEpsilonHullMarkers DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeMarkedGate DotWilkenBridgeAllNonterminalWidths DotWilkenBridgeTerminalGuardRebase
open DotWilkenBridgeEpsilonTowerEnvelope DotWilkenBridgeBarAssembly
open DotWilkenBridgeNativeTowerSaturation
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit strict_at_cycle_limit_of_normal_fixed)
open DotWilkenBridgeExactRelativeGridFan (rootPower)
open DotWilkenBridgeExactNativeGridFanCut (GridFanHere native_grid_fan_exact_cut)
open DotWilkenBridgeFirstHostFanSupremum (FanHost minimum_fan_host)
open DotWilkenBridgePairedFanLandmarks (fanCut paired_fan_landmarks)
open DotWilkenBridgePairedCofinality (nBase wBase nBase_lt_host wBase_lt_host)
open DotWilkenBridgeSecondTowerTheta (point point_lt_smallVeblen)
open HeightThetaSvo (svo_lt_bigTheta_std_two_three_zero)
open HeightStopsTernaryVeblen (kappa_fixed_of_eps_le_nativeChainIndex_one)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 12000000

/-!
## Section 1: Single-Code Cofinal Supply and General Linked-Code Lower Bounds

Generalizes `DotWilkenBridgeNativeTowerSaturation.native_comp_diagram_copy` from
full `TowerSupply` to a single `EpsilonHull.Code` `t`.
-/

/-- Cofinal supply of epsilon bases `b < a` (with `κ(b) = b`) where a fixed
`EpsilonHull.Code` `t` evaluates strictly below `μ_R(b)`. -/
def CodeSupply (R : Rows) (a : O) (t : Code) : Prop :=
  ∀ z < a, ∃ b, z < b ∧ b < a ∧ (ω:O)^b = b ∧ kappaVal R b = b ∧
    atBase b t < muVal R b

theorem code_atBase_lt_nextEps {a k : O} (E : (ω:O)^a = a)
    (k0 : 0 < k) (ka : k ≤ a) {t : Code} (T : Fits a k t) :
    atBase a t < nextEps a := by
  obtain ⟨n, N⟩ := code_has_uniform_tower_depth T
  exact (N a E E k0 ka ka).trans (tower_below_next n)

theorem code_supply_diagram_copy {R : Rows} (hR : presents (· ≤ 2) false R)
    {a e k : O} {t : Code} (aA : a < A) (E : (ω:O)^a = a) (K : kappaVal R a = a)
    (D : e < nextEps a) (H : (ω:O)^e = muVal R a)
    (ka : k < a) (T : Fits a k t)
    (P : (ω:O)^(e + 1) ≤ atBase a t) (Supply : CodeSupply R a t)
    (Y : Finset O) (Ya : ∀ y ∈ Y, a ≤ y ∧ y ≤ lhVal a) :
    ∃ b < a, ∃ f : O → O, IsIsoOn R Y f ∧ ∀ y ∈ Y, kappaVal R b ≤ f y ∧ f y ≤ lhVal b := by
  classical
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have aL : IsSuccLimit a := E ▸ isSuccLimit_omega0_opow a1.pos
  have cE := nextEps_isEps a
  have ec : e + 1 < nextEps a := (principal_of_eps cE) D (admissible_epsilon cE).1
  let p := (ω:O)^(e + 1)
  have pc : p < nextEps a := ((isNormal_opow one_lt_omega0).strictMono ec).trans_eq cE
  have muc : muVal R a < nextEps a := H.symm.trans_lt
    (((isNormal_opow one_lt_omega0).strictMono D).trans_eq cE)
  have mp : muVal R a < p := H.symm.trans_lt ((isNormal_opow one_lt_omega0).strictMono (lt_add_one e))
  obtain ⟨z, zc, ZW, Zlink⟩ := guard_terminal_bar hR aA E K D H
  have ExistsBar (x) (hx : x ∈ Y) : ∃ i ≤ muVal R a, x ∈ blockJBar R a i :=
    (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 ⟨K.trans_le (Ya x hx).1, (Ya x hx).2⟩
  let ix := fun x : O => if hx : x ∈ Y then (ExistsBar x hx).choose else 0
  have Xa (x) (hx : x ∈ Y) : ix x ≤ muVal R a ∧ x ∈ blockJBar R a (ix x) := by
    simp only [ix, dif_pos hx]
    exact (ExistsBar x hx).choose_spec
  let s := fun x : O => nuVal R a (ix x)
  let d := fun x : O => x - s x
  let i := fun x : O => d x / a
  let r := fun x : O => d x % a
  let g := fun x : O => a * i x
  let u := fun x : O => g x + kIndex (r x)
  let w := fun x : O => if ix x < muVal R a then nuWidth R a (ix x) else z
  have DX (x) (hx : x ∈ Y) : s x + d x = x :=
    Ordinal.add_sub_cancel_of_le (DotWilkenBridgeNativeCellFold.in_bar_lower (Xa x hx).2)
  have Q (x) : g x + r x = d x := Ordinal.div_add_mod _ _
  have Cwidth (x) (hx : x ∈ Y) : w x < nextEps a := by
    by_cases W : ix x < muVal R a
    · simp only [w, if_pos W]
      exact nonterminal_width_lt_next hR aA E K W (W.trans muc)
    · exact (if_neg W : w x = z).trans_lt zc
  have Dx (x) (hx : x ∈ Y) : d x < w x := by
    rcases (Xa x hx).1.lt_or_eq with L | L
    · have F := (Xa x hx).2
      unfold blockJBar at F
      rw [if_pos L, ← nuWidth_endpoint hR aA E L] at F
      exact (add_lt_add_iff_left _).1 ((DX x hx).trans_lt F.2) |>.trans_eq (if_pos L).symm
    · have V : s x = nuVal R a ((ω:O)^e) := congrArg (nuVal R a) (L.trans H.symm)
      have D' : s x + d x < s x + z := by rw [DX x hx, V]; exact (Ya x hx).2.trans_lt ZW
      exact ((add_lt_add_iff_left _).1 D').trans_eq (if_neg L.not_lt).symm
  have rA (x) : r x < a := Ordinal.mod_lt _ a1.pos.ne'
  have dA (x) : kIndex (r x) < a :=
    (lt_kappaVal_iff_kIndex_lt hR aA).1 ((rA x).trans_eq K.symm)
  have gC (x) (hx : x ∈ Y) : g x < nextEps a :=
    (le_self_add.trans_eq (Q x)).trans_lt ((Dx x hx).trans (Cwidth x hx))
  have uC (x) (hx : x ∈ Y) : u x < nextEps a :=
    (principal_of_eps cE) (gC x hx) ((dA x).trans (lt_nextEps a))
  let F : Finset O := insert e (insert p (insert z (((Y.image ix ∪ Y.image g) ∪ Y.image u) ∪ Y.image w)))
  have eF : e ∈ F := Finset.mem_insert_self _ _
  have pF : p ∈ F := by simp [F]
  have zF : z ∈ F := by simp [F]
  have fromUnion {x : O} (hx : x ∈ (((Y.image ix ∪ Y.image g) ∪ Y.image u) ∪ Y.image w)) :
      x ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
  have xF (x) (hx : x ∈ Y) : ix x ∈ F := fromUnion
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))))
  have gF (x) (hx : x ∈ Y) : g x ∈ F := fromUnion
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))))
  have uF (x) (hx : x ∈ Y) : u x ∈ F := fromUnion
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  have wF (x) (hx : x ∈ Y) : w x ∈ F := fromUnion
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  have Fc (x) (hx : x ∈ F) : x < nextEps a := by
    simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | rfl | rfl | (((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · exact D
    · exact pc
    · exact zc
    · exact (Xa y hy).1.trans_lt muc
    · exact gC y hy
    · exact uC y hy
    · exact Cwidth y hy
  obtain ⟨m, ma, Chart⟩ := finite_signed_linked_chart E F Fc
  let hgt := fun y => max (r y) (kIndex (r y))
  let j := Y.sup hgt
  have ja : j < a := (Finset.sup_lt_iff a1.pos).2 fun y _ => max_lt (rA y) (dA y)
  let bound := max m (max k (j + 1))
  have ba : bound < a := max_lt ma (max_lt ka (aL.add_one_lt ja))
  obtain ⟨b, BB, BA, B, KB, HB⟩ := Supply bound ba
  have bA := BA.trans aA
  obtain ⟨b1, bi⟩ := admissible_epsilon B
  let SB : Setup a b b := ⟨E, B, B, BA.le, le_rfl⟩
  have mb : m ≤ b := (le_max_left _ _).trans BB.le
  have kb : k ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans BB.le
  have jb : j < b := (lt_add_one j).trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans BB.le))
  obtain ⟨h, CH, LF⟩ := Chart b B mb BA.le
  let e' := h e
  let p' := (ω:O)^(e' + 1)
  have Lp : Linked a b b p p' :=
    linked_opow SB (linked_add SB (LF _ eF) (linked_const b1))
  have Ph : h p = p' := (linked_eq SB (LF _ pF) Lp).1 rfl
  have Lt : Linked a b b (atBase a t) (atBase b t) :=
    ⟨t, fits_weaken kb T, rfl, rfl⟩
  have p'_le_t : p' ≤ atBase b t := by
    refine le_of_not_gt fun hlt => ?_
    exact P.not_gt ((linked_compare SB Lt Lp).2 hlt)
  have ph : p' < muVal R b := p'_le_t.trans_lt HB
  obtain ⟨z', ZZ, ZD⟩ := Zlink bA SB b1 (LF _ eF) ph
  have zh : h z = z' := (linked_eq SB (LF _ zF) ZZ).1 rfl
  have q'bar (x) (hx : x ∈ Y) : h (ix x) < p' :=
    Ph ▸ (CH.order _ (xF x hx) _ pF).1 ((Xa x hx).1.trans_lt mp)
  let ix' := fun x : O => if ix x < muVal R a then h (ix x) else p'
  have ix'H (x) (hx : x ∈ Y) : ix' x < muVal R b := by
    by_cases M : ix x < muVal R a
    · exact (if_pos M : ix' x = h (ix x)).trans_lt ((q'bar x hx).trans ph)
    · exact (if_neg M : ix' x = p').trans_lt ph
  have ix'_eq (x y) (J : ix x = ix y) : ix' x = ix' y := by simp only [ix', J]
  have ix'_lt (x y) (hx : x ∈ Y) (hy : y ∈ Y) (J : ix x < ix y) : ix' x < ix' y := by
    have p_lt := J.trans_le (Xa y hy).1
    by_cases M : ix y < muVal R a
    · rw [show ix' x = h (ix x) from if_pos p_lt, show ix' y = h (ix y) from if_pos M]
      exact (CH.order _ (xF x hx) _ (xF y hy)).1 J
    · rw [show ix' x = h (ix x) from if_pos p_lt, show ix' y = p' from if_neg M]
      exact q'bar x hx
  have rb (x) (hx : x ∈ Y) : r x < b :=
    ((le_max_left _ _).trans (Finset.le_sup (f := hgt) hx)).trans_lt jb
  have kb' (x) (hx : x ∈ Y) : kIndex (r x) < b :=
    ((le_max_right _ _).trans (Finset.le_sup (f := hgt) hx)).trans_lt jb
  have Ucomp (x) (hx : x ∈ Y) : h (u x) = h (g x) + kIndex (r x) :=
    (linked_eq SB (LF _ (uF x hx))
      (linked_add SB (LF _ (gF x hx)) (linked_const (kb' x hx)))).1 rfl
  have wcomp (x) (hx : x ∈ Y) (M : ix x < muVal R a) : h (w x) = nuWidth R b (ix' x) := by
    have W := LF _ (wF x hx)
    rw [show w x = nuWidth R a (ix x) from if_pos M] at W
    rw [show ix' x = h (ix x) from if_pos M, show w x = nuWidth R a (ix x) from if_pos M]
    exact (linked_eq SB W
      (linked_native_width hR aA bA SB b1 K KB (LF _ (xF x hx)) M ((q'bar x hx).trans ph))).1 rfl
  have grdB (x) (hx : x ∈ Y) : b ∣ h (g x) :=
    (linked_dvd_mark SB (LF _ (gF x hx))).1 (dvd_mul_right _ _)
  let i' := fun x => h (g x) / b
  have I' (x) (hx : x ∈ Y) : b * i' x = h (g x) := by
    have Q' := Ordinal.div_add_mod (h (g x)) b
    rw [Ordinal.mod_eq_zero_of_dvd (grdB x hx), add_zero] at Q'
    exact Q'
  let d' := fun x => h (g x) + r x
  let f := fun x => nuVal R b (ix' x) + d' x
  have FX (x) (hx : x ∈ Y) : f x = nuVal R b (ix' x) + (b * i' x + r x) := by
    change nuVal R b (ix' x) + (h (g x) + r x) = _
    rw [I' x hx]
  have Ld (x) (hx : x ∈ Y) : Linked a b b (d x) (d' x) := by
    rw [← Q x]
    exact linked_add SB (LF _ (gF x hx)) (linked_const (rb x hx))
  have d'W (x) (hx : x ∈ Y) : d' x < nuWidth R b (ix' x) := by
    have J := (linked_compare SB (Ld x hx) (LF _ (wF x hx))).1 (Dx x hx)
    by_cases M : ix x < muVal R a
    · exact J.trans_eq (wcomp x hx M)
    · have T' : h (w x) = z' := congrArg h (if_neg M) |>.trans zh
      have W := powerWidthIdx_mul hR bA B ph
      rw [KB] at W
      rw [show ix' x = p' from if_neg M, ← W, ← powerCap]
      exact (J.trans_eq T').trans_le ZD
  have By (x) (hx : x ∈ Y) : f x ∈ blockJBar R b (ix' x) := by
    unfold blockJBar
    rw [if_pos (ix'H x hx), ← nuWidth_endpoint hR bA B (ix'H x hx)]
    exact ⟨le_self_add, (add_lt_add_iff_left _).2 (d'W x hx)⟩
  have gate (x) (hx : x ∈ Y) (M : ix x < muVal R a) :
      R 1 x (nuVal R a (ix x + 1)) ↔ R 1 (f x) (nuVal R b (ix' x + 1)) := by
    have Cg := LF _ (gF x hx)
    rw [← I' x hx] at Cg
    have cq : rel1 a (a * i x) (nuWidth R a (ix x)) ↔
        rel1 b (b * i' x) (nuWidth R b (ix' x)) := by
      have Q' := CH.first _ (gF x hx) _ (wF x hx)
      rw [← I' x hx, wcomp x hx M, show w x = nuWidth R a (ix x) from if_pos M] at Q'
      exact Q'
    have F' := gate_respects_linked_floor hR aA bA SB K KB M (ix'H x hx) (rb x hx)
      Cg ((Q x).trans_lt ((Dx x hx).trans_eq (if_pos M)))
      (((congrArg (· + r x) (I' x hx))).trans_lt (d'W x hx)) cq
    change (R 1 (s x + (g x + r x)) _ ↔ R 1 (nuVal R b (ix' x) + (b * i' x + r x)) _) at F'
    rw [Q x, DX x hx, ← FX x hx] at F'
    exact F'
  have crossOrder (x y) (hx : x ∈ Y) (hy : y ∈ Y) (M : ix x < ix y) : x < y := by
    have X := (Xa x hx).2
    unfold blockJBar at X
    rw [if_pos (M.trans_le (Xa y hy).1)] at X
    have B' := Order.add_one_le_of_lt M
    exact X.2.trans_le (((nuVal_le_nuVal_iff hR a1 aA ai (B'.trans (Xa y hy).1) (Xa y hy).1).2 B').trans
      (DotWilkenBridgeNativeCellFold.in_bar_lower (Xa y hy).2))
  have pair (x y) (hx : x ∈ Y) (hy : y ∈ Y) (xy : x < y) :
      f x < f y ∧ (R 1 x y ↔ R 1 (f x) (f y)) ∧ (R 2 x y ↔ R 2 (f x) (f y)) := by
    rcases lt_trichotomy (ix x) (ix y) with M | M | M
    · have C := distinct_bar_pair_rebase hR aA bA E B M (ix'_lt x y hx hy M) (Xa y hy).1
        (ix'H y hy).le (Xa x hx).2 (Xa y hy).2 (By x hx) (By y hy)
        (gate x hx (M.trans_le (Xa y hy).1))
      exact C.2
    · have M' := ix'_eq x y M
      have Dxy : d x < d y := by
        have T' := (DX x hx).trans_lt (xy.trans_eq (DX y hy).symm)
        change nuVal R a (ix x) + d x < nuVal R a (ix y) + d y at T'
        rw [M] at T'
        exact (add_lt_add_iff_left _).1 T'
      have Pxy := (linked_compare SB (Ld x hx) (Ld y hy)).1 Dxy
      have ord : f x < f y := by
        change nuVal R b (ix' x) + d' x < nuVal R b (ix' y) + d' y
        rw [M']
        exact (add_lt_add_iff_left _).2 Pxy
      have Cx := LF _ (gF x hx)
      have Cy := LF _ (gF y hy)
      rw [← I' x hx] at Cx
      rw [← I' y hy] at Cy
      have S1 := CH.first _ (gF x hx) _ (uF y hy)
      rw [Ucomp y hy, ← I' x hx, ← I' y hy] at S1
      have Ya' : nuVal R a (ix y) + (g y + r y) ∈ blockJBar R a (ix y) := by
        change s y + (g y + r y) ∈ _
        rw [Q y, DX y hy]
        exact (Xa y hy).2
      have Yb := By y hy
      rw [FX y hy] at Yb
      have cmp := native_bar_pair_linked hR aA bA SB K KB (Xa y hy).1 (ix'H y hy).le
        (rb x hx) (rb y hy) Cx Cy S1 ((Q x).trans_lt (Dxy.trans_eq (Q y).symm)) Ya' Yb
      change (R 1 (nuVal R a (ix y) + (g x + r x)) (nuVal R a (ix y) + (g y + r y)) ↔
          R 1 (nuVal R b (ix' y) + (b * i' x + r x)) (nuVal R b (ix' y) + (b * i' y + r y))) ∧
        (R 2 (nuVal R a (ix y) + (g x + r x)) (nuVal R a (ix y) + (g y + r y)) ↔
          R 2 (nuVal R b (ix' y) + (b * i' x + r x)) (nuVal R b (ix' y) + (b * i' y + r y))) at cmp
      rw [← M, ← M', Q x, Q y] at cmp
      have Apx : nuVal R a (ix x) + d x = x := DX x hx
      have Apy : nuVal R a (ix x) + d y = y := by rw [M]; exact DX y hy
      have Bpx := (FX x hx).symm
      have Bpy : nuVal R b (ix' x) + (b * i' y + r y) = f y := by rw [M']; exact (FX y hy).symm
      rw [Apx, Apy, Bpx, Bpy] at cmp
      exact ⟨ord, cmp⟩
    · exact False.elim (xy.not_gt (crossOrder y x hy hx M))
  refine ⟨b, BA, f, ⟨fun x hx y hy xy => (pair x y hx hy xy).1, ?_, ?_⟩, ?_⟩
  · intro x hx y hy
    rcases lt_trichotomy x y with L | rfl | L
    · exact (pair x y hx hy L).2.1
    · exact iff_of_true ((laws hR).refl _) ((laws hR).refl _)
    · exact iff_of_false (fun R' => L.not_ge ((laws hR).le R'))
        (fun R' => (pair y x hy hx L).1.not_ge ((laws hR).le R'))
  · intro x hx y hy
    rcases lt_trichotomy x y with L | rfl | L
    · exact (pair x y hx hy L).2.2
    · exact iff_of_true (rows_refl hR (by decide) (by decide) _) (rows_refl hR (by decide) (by decide) _)
    · exact iff_of_false (fun R' => L.not_ge ((laws hR).le (rows2_rows1 hR R')))
        (fun R' => (pair y x hy hx L).1.not_ge ((laws hR).le (rows2_rows1 hR R')))
  · intro y hy
    exact (mem_compI_iff_exists_blockJBar hR b1 bA bi).2 ⟨ix' y, (ix'H y hy).le, By y hy⟩

/-- General single-code cofinal lower bound: if `atBase b t < μ_R(b)` holds
cofinally below `a`, then `atBase a t < μ_R(a) * ω`. -/
theorem code_supply_forces_mul_omega_gt {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k : O} {t : Code} (aA : a < A) (E : (ω:O)^a = a) (K : kappaVal R a = a)
    (k0 : 0 < k) (ka : k < a) (T : Fits a k t) (Supply : CodeSupply R a t) :
    atBase a t < muVal R a * ω := by
  by_contra! H
  obtain ⟨e, _, Q⟩ := muVal_exists_opow hR aA E
  have P : (ω:O)^(e + 1) ≤ atBase a t := by
    rw [opow_add_one, ← Q]
    exact H
  have tc : atBase a t < nextEps a := code_atBase_lt_nextEps E k0 ka.le T
  have D : e < nextEps a :=
    ((Ordinal.right_le_opow e one_lt_omega0).trans
      ((isNormal_opow one_lt_omega0).monotone le_self_add)).trans_lt (P.trans_lt tc)
  have aL := (kappaVal_spec hR aA).2.1.1
  have C : lhVal a + 1 < Alexander313.Carlson.coreBound :=
    HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt (lhVal_lt_coreBound aA)
  have L : a ≤ lhVal a + 1 := (K.symm.trans_le ((laws hR).le aL)).trans le_self_add
  have R' := DotWilkenBridgeRootedCover.cover_cut_from_unanchored hR aA E K L C (fun Y HY => by
    have PY (x) (hx : x ∈ Y) : a ≤ x ∧ x ≤ lhVal a := ⟨(HY x hx).1, Order.lt_add_one_iff.1 (HY x hx).2⟩
    obtain ⟨b, ba, f, I, F⟩ := code_supply_diagram_copy hR aA E K D Q.symm ka T P Supply Y PY
    have lb := lhVal_lt_kappaVal_of_lt hR ba aA
    rw [K] at lb
    exact ⟨f, ⟨I.1, fun x hx y hy => (I.2.1 x hx y hy).1, fun x hx y hy => (I.2.2 x hx y hy).1⟩,
      fun x hx => (F x hx).2.trans_lt lb⟩)
  have W : R 1 (kappaVal R a) (lhVal a + 1) := K.symm ▸ R'
  exact (lt_add_one _).not_ge ((kappaVal_spec hR aA).2.1.2 W)

/-- For any `ω`-power code `t`, cofinal `atBase b t < μ_R(b)` forces
`atBase a t ≤ μ_R(a)`. -/
theorem code_supply_forces_opow_le {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k : O} {t : Code} (aA : a < A) (E : (ω:O)^a = a) (K : kappaVal R a = a)
    (k0 : 0 < k) (ka : k < a) (T : Fits a k t)
    (Pow : ∃ u : O, (ω:O)^u = atBase a t) (Supply : CodeSupply R a t) :
    atBase a t ≤ muVal R a := by
  by_contra! H
  obtain ⟨e, _, Q⟩ := muVal_exists_opow hR aA E
  obtain ⟨u, U⟩ := Pow
  have eu : e < u := (opow_lt_opow_iff_right one_lt_omega0).1 (Q.symm.trans_lt (H.trans_eq U.symm))
  have le1 : muVal R a * ω ≤ atBase a t := by
    rw [Q, ← opow_add_one, ← U]
    exact (isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt eu)
  exact (code_supply_forces_mul_omega_gt hR aA E K k0 ka T Supply).not_ge le1

/-- Contrapositive tail-bound law: whenever `μ_R(a) < atBase a t` for an
`ω`-power code `t`, `μ_R(b) ≤ atBase b t` holds for all sufficiently large
epsilons `b < a` with `κ(b) = b`. -/
theorem opow_code_tail_upper_bound {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k : O} {t : Code} (aA : a < A) (E : (ω:O)^a = a) (K : kappaVal R a = a)
    (k0 : 0 < k) (ka : k < a) (T : Fits a k t)
    (Pow : ∃ u : O, (ω:O)^u = atBase a t) (Low : muVal R a < atBase a t) :
    ∃ z < a, ∀ b, z < b → b < a → (ω:O)^b = b → kappaVal R b = b →
      muVal R b ≤ atBase b t := by
  have no : ¬ CodeSupply R a t := fun S =>
    Low.not_ge (code_supply_forces_opow_le hR aA E K k0 ka T Pow S)
  unfold CodeSupply at no
  push Not at no
  exact no

/-!
## Section 2: Exact `EpsilonHull.Code` Representations (`Fits a 2`)
-/

private theorem two_lt_of_eps {a : O} (E : (ω:O)^a = a) : (2 : O) < a :=
  (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)

/-- Exact `Code` for `rootPower a n` (`a`, `a * a`, `ω^(a * a)`, ...). -/
def rootPowerCode : Nat → Code
  | 0 => .mark
  | 1 => .cons (.cons .mark .mark) (.low 0)
  | n + 2 => .cons (rootPowerCode (n + 1)) (.low 0)

theorem rootPowerCode_high (n : Nat) : high (rootPowerCode n) := by
  cases n with
  | zero => trivial
  | succ n => cases n <;> trivial

theorem rootPowerCode_fits (a : O) (n : Nat) : Fits a 2 (rootPowerCode n) := by
  induction n with
  | zero => exact .mark
  | succ n IH =>
    cases n with
    | zero =>
      exact .cons (.cons .mark .mark trivial (fun _ => le_rfl))
        (.low (by norm_num : (0 : O) < 2)) trivial (fun h => False.elim h)
    | succ m =>
      exact .cons IH (.low (by norm_num : (0 : O) < 2)) (rootPowerCode_high (m + 1))
        (fun h => False.elim h)

theorem rootPowerCode_eval {a : O} (E : (ω:O)^a = a) (n : Nat) :
    atBase a (rootPowerCode n) = rootPower a n := by
  induction n with
  | zero => rfl
  | succ n IH =>
    cases n with
    | zero =>
      change (ω:O)^((ω:O)^a + a) + 0 = a * (ω:O)^a
      rw [add_zero, E, opow_add, E]
    | succ m =>
      change (ω:O)^(atBase a (rootPowerCode (m + 1))) + 0 = a * (ω:O)^(rootPower a (m + 1))
      rw [add_zero, IH]
      have hgt : a < rootPower a (m + 1) := by
        clear IH
        induction m with
        | zero =>
          change a < a * (ω:O)^a
          rw [E]
          have a1 := (admissible_epsilon E).1
          simpa only [mul_one] using mul_lt_mul_of_pos_left a1 a1.pos
        | succ k IHk =>
          change a < a * (ω:O)^(rootPower a (k + 1))
          have a1 := (admissible_epsilon E).1
          have h1 : (1 : O) < (ω:O)^(rootPower a (k + 1)) := by
            rw [← opow_zero (ω:O)]
            exact (isNormal_opow one_lt_omega0).strictMono (a1.pos.trans IHk)
          simpa only [mul_one] using mul_lt_mul_of_pos_left h1 a1.pos
      have hprinc : IsPrincipal (· + ·) (rootPower a (m + 1)) := by
        cases m with
        | zero =>
          change IsPrincipal (· + ·) (a * (ω:O)^a)
          rw [show a * (ω:O)^a = (ω:O)^(a + a) by rw [opow_add, E]]
          exact isPrincipal_add_omega0_opow _
        | succ k =>
          change IsPrincipal (· + ·) (a * (ω:O)^(rootPower a (k + 1)))
          rw [show a * (ω:O)^(rootPower a (k + 1)) = (ω:O)^(a + rootPower a (k + 1)) by
            rw [opow_add, E]]
          exact isPrincipal_add_omega0_opow _
      calc
        (ω:O)^(rootPower a (m + 1)) = (ω:O)^(a + rootPower a (m + 1)) := by
          rw [hprinc.add_eq_right hgt]
        _ = a * (ω:O)^(rootPower a (m + 1)) := by rw [opow_add, E]

/-- Exact `Code` for `fanCut a n = ω^(ω^(rootPower a n) + 1)`. -/
def fanCutCode (n : Nat) : Code :=
  .cons (.cons (rootPowerCode n) (.low 1)) (.low 0)

theorem fanCutCode_fits (a : O) (n : Nat) : Fits a 2 (fanCutCode n) :=
  .cons
    (.cons (rootPowerCode_fits a n) (.low (by norm_num : (1 : O) < 2))
      (rootPowerCode_high n) (fun h => False.elim h))
    (.low (by norm_num : (0 : O) < 2))
    trivial (fun h => False.elim h)

theorem fanCutCode_eval {a : O} (E : (ω:O)^a = a) (n : Nat) :
    atBase a (fanCutCode n) = fanCut a n := by
  change (ω:O)^((ω:O)^(atBase a (rootPowerCode n)) + 1) + 0 = (ω:O)^((ω:O)^(rootPower a n) + 1)
  rw [add_zero, rootPowerCode_eval E n]

/-- Exact `Code` for `tower a n`. -/
def towerCode : Nat → Code
  | 0 => .cons .mark (.low 1)
  | n + 1 => .cons (towerCode n) (.low 0)

theorem towerCode_high (n : Nat) : high (towerCode n) := by
  cases n <;> trivial

theorem towerCode_fits (a : O) (n : Nat) : Fits a 2 (towerCode n) := by
  induction n with
  | zero =>
    exact .cons .mark (.low (by norm_num : (1 : O) < 2)) trivial (fun h => False.elim h)
  | succ n IH =>
    exact .cons IH (.low (by norm_num : (0 : O) < 2)) (towerCode_high n) (fun h => False.elim h)

theorem towerCode_eval {a : O} (E : (ω:O)^a = a) (n : Nat) :
    atBase a (towerCode n) = tower a n := by
  induction n with
  | zero =>
    change (ω:O)^a + 1 = a + 1
    rw [E]
  | succ n IH =>
    change (ω:O)^(atBase a (towerCode n)) + 0 = (ω:O)^(tower a n)
    rw [add_zero, IH]

/-- Exact `Code` for `a^ω = ω^(a * ω) = ω^(ω^(a + 1)) = tower a 2`. -/
def omegaPowerCode : Code := towerCode 2

theorem omegaPowerCode_fits (a : O) : Fits a 2 omegaPowerCode := towerCode_fits a 2

theorem omegaPowerCode_eval {a : O} (E : (ω:O)^a = a) :
    atBase a omegaPowerCode = a^ω := by
  rw [omegaPowerCode, towerCode_eval E 2]
  change (ω:O)^((ω:O)^(a + 1)) = a^ω
  rw [opow_add_one, E, opow_mul, E]

/-- Exact `Code` for `a^ω * ω = ω^(a * ω + 1)`. -/
def omegaPowerTimesOmegaCode : Code :=
  .cons (.cons (towerCode 0) (.low 1)) (.low 0)

theorem omegaPowerTimesOmegaCode_fits (a : O) : Fits a 2 omegaPowerTimesOmegaCode :=
  .cons
    (.cons (towerCode_fits a 0) (.low (by norm_num : (1 : O) < 2))
      (towerCode_high 0) (fun h => False.elim h))
    (.low (by norm_num : (0 : O) < 2))
    trivial (fun h => False.elim h)

theorem omegaPowerTimesOmegaCode_eval {a : O} (E : (ω:O)^a = a) :
    atBase a omegaPowerTimesOmegaCode = a^ω * ω := by
  change (ω:O)^((ω:O)^(atBase a (towerCode 0)) + 1) + 0 = a^ω * ω
  rw [add_zero, towerCode_eval E 0]
  change (ω:O)^((ω:O)^(a + 1) + 1) = a^ω * ω
  rw [opow_add_one, opow_add_one, E, opow_mul, E]

/-!
### Cofinal lower-bound & tail upper-bound corollaries below `nativeChainIndex 1`
-/

theorem fanCut_cofinal_lower_bound {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (ah : a ≤ nativeChainIndex 1) (E : (ω:O)^a = a) (n : Nat)
    (Supply : ∀ z < a, ∃ b, z < b ∧ b < a ∧ (ω:O)^b = b ∧ fanCut b n < muVal R b) :
    fanCut a n ≤ muVal R a := by
  have aA := ah.trans_lt (nativeChainIndex_lt_A 1)
  have K := kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
  have S : CodeSupply R a (fanCutCode n) := by
    intro z za
    obtain ⟨b, zb, ba, B, H⟩ := Supply z za
    have Kb := kappa_fixed_of_eps_le_nativeChainIndex_one hR (ba.le.trans ah) B
    exact ⟨b, zb, ba, B, Kb, (fanCutCode_eval B n).trans_lt H⟩
  rw [← fanCutCode_eval E n]
  exact code_supply_forces_opow_le hR aA E K (by norm_num : (0 : O) < 2)
    (two_lt_of_eps E) (fanCutCode_fits a n)
    ⟨(ω:O)^rootPower a n + 1, (fanCutCode_eval E n).symm⟩ S

theorem fanCut_tail_upper_bound {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (ah : a ≤ nativeChainIndex 1) (E : (ω:O)^a = a) (n : Nat)
    (Low : muVal R a < fanCut a n) :
    ∃ z < a, ∀ b, z < b → b < a → (ω:O)^b = b → muVal R b ≤ fanCut b n := by
  by_contra! H
  exact Low.not_ge (fanCut_cofinal_lower_bound hR ah E n H)

theorem tower_cofinal_lower_bound {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (ah : a ≤ nativeChainIndex 1) (E : (ω:O)^a = a) (n : Nat)
    (Supply : ∀ z < a, ∃ b, z < b ∧ b < a ∧ (ω:O)^b = b ∧ tower b (n + 1) < muVal R b) :
    tower a (n + 1) ≤ muVal R a := by
  have aA := ah.trans_lt (nativeChainIndex_lt_A 1)
  have K := kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
  have S : CodeSupply R a (towerCode (n + 1)) := by
    intro z za
    obtain ⟨b, zb, ba, B, H⟩ := Supply z za
    have Kb := kappa_fixed_of_eps_le_nativeChainIndex_one hR (ba.le.trans ah) B
    exact ⟨b, zb, ba, B, Kb, (towerCode_eval B (n + 1)).trans_lt H⟩
  rw [← towerCode_eval E (n + 1)]
  exact code_supply_forces_opow_le hR aA E K (by norm_num : (0 : O) < 2)
    (two_lt_of_eps E) (towerCode_fits a (n + 1))
    ⟨tower a n, (towerCode_eval E (n + 1)).symm⟩ S

theorem tower_tail_upper_bound {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (ah : a ≤ nativeChainIndex 1) (E : (ω:O)^a = a) (n : Nat)
    (Low : muVal R a < tower a (n + 1)) :
    ∃ z < a, ∀ b, z < b → b < a → (ω:O)^b = b → muVal R b ≤ tower b (n + 1) := by
  by_contra! H
  exact Low.not_ge (tower_cofinal_lower_bound hR ah E n H)

theorem a_opow_omega_cofinal_lower_bound {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (ah : a ≤ nativeChainIndex 1) (E : (ω:O)^a = a)
    (Supply : ∀ z < a, ∃ b, z < b ∧ b < a ∧ (ω:O)^b = b ∧ b^ω < muVal R b) :
    a^ω ≤ muVal R a := by
  have aA := ah.trans_lt (nativeChainIndex_lt_A 1)
  have K := kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
  have S : CodeSupply R a omegaPowerCode := by
    intro z za
    obtain ⟨b, zb, ba, B, H⟩ := Supply z za
    have Kb := kappa_fixed_of_eps_le_nativeChainIndex_one hR (ba.le.trans ah) B
    exact ⟨b, zb, ba, B, Kb, (omegaPowerCode_eval B).trans_lt H⟩
  rw [← omegaPowerCode_eval E]
  exact code_supply_forces_opow_le hR aA E K (by norm_num : (0 : O) < 2)
    (two_lt_of_eps E) (omegaPowerCode_fits a)
    ⟨a * ω, by rw [omegaPowerCode_eval E, opow_mul, E]⟩ S

theorem a_opow_omega_tail_upper_bound {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (ah : a ≤ nativeChainIndex 1) (E : (ω:O)^a = a)
    (Low : muVal R a < a^ω) :
    ∃ z < a, ∀ b, z < b → b < a → (ω:O)^b = b → muVal R b ≤ b^ω := by
  by_contra! H
  exact Low.not_ge (a_opow_omega_cofinal_lower_bound hR ah E H)

theorem a_opow_omega_mul_omega_cofinal_lower_bound {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (ah : a ≤ nativeChainIndex 1) (E : (ω:O)^a = a)
    (Supply : ∀ z < a, ∃ b, z < b ∧ b < a ∧ (ω:O)^b = b ∧ b^ω * ω < muVal R b) :
    a^ω * ω ≤ muVal R a := by
  have aA := ah.trans_lt (nativeChainIndex_lt_A 1)
  have K := kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
  have S : CodeSupply R a omegaPowerTimesOmegaCode := by
    intro z za
    obtain ⟨b, zb, ba, B, H⟩ := Supply z za
    have Kb := kappa_fixed_of_eps_le_nativeChainIndex_one hR (ba.le.trans ah) B
    exact ⟨b, zb, ba, B, Kb, (omegaPowerTimesOmegaCode_eval B).trans_lt H⟩
  rw [← omegaPowerTimesOmegaCode_eval E]
  exact code_supply_forces_opow_le hR aA E K (by norm_num : (0 : O) < 2)
    (two_lt_of_eps E) (omegaPowerTimesOmegaCode_fits a)
    ⟨a * ω + 1, by rw [omegaPowerTimesOmegaCode_eval E, opow_add_one, opow_mul, E]⟩ S

/-!
## Section 3: Applications to `WILKEN-BRIDGE` Landmarks & the `veblenWith G` Hierarchy
-/

/-- Every fixed point of `G = φ(ω, 0, ·)` — in particular every `veblenWith G η i`
with `0 < η` — satisfies `a^ω * ω ≤ μ_R(a)` whenever `a ≤ nativeChainIndex 1`.
Extends `DotWilkenBridgeNativeSecondTower.nextCheck_native_second_tower` from the
single point `φ(ω, 1, 0)` to the entire `φ(ω, η, i)` hierarchy (`η ≥ 1`). -/
theorem veblen_G_fixed_native_second_tower {R : Rows} (hR : presents (· ≤ 2) false R)
    {η i : O} (hη : 0 < η) (H : veblenWith G η i ≤ nativeChainIndex 1) :
    let a := veblenWith G η i
    (ω:O)^a = a ∧ a^ω * ω ≤ muVal R a := by
  let a := veblenWith G η i
  have fix : G a = a := by
    have h := veblenWith_veblenWith_of_lt G_normal hη i
    rwa [veblenWith_zero] at h
  have E : (ω:O)^a = a := by simpa only [fix] using G_eps a
  have L := strict_at_cycle_limit_of_normal_fixed hR G G_normal G_eps (G_admits_limit hR) fix H
  have aA := H.trans_lt (nativeChainIndex_lt_A 1)
  obtain ⟨e, _, M⟩ := muVal_exists_opow hR aA E
  have P : a * ω < e := (opow_lt_opow_iff_right one_lt_omega0).1 (L.trans_eq M)
  refine ⟨E, ?_⟩
  rw [← idx_power E, idx, ← opow_add_one, M]
  exact (isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt P)

/-- Any epsilon `a ≤ nativeChainIndex 1` that is a limit of `deriv G` satisfies
`a^ω ≤ μ_R(a)` via `a_opow_omega_cofinal_lower_bound`. -/
theorem derivG_limit_muVal_ge_opow_omega {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (ah : a ≤ nativeChainIndex 1) (E : (ω:O)^a = a)
    (Lim : ∀ z < a, ∃ i : O, z < deriv G i ∧ deriv G i < a) :
    a^ω ≤ muVal R a := by
  refine a_opow_omega_cofinal_lower_bound hR ah E ?_
  intro z za
  obtain ⟨i, zi, ia⟩ := Lim z za
  have eq1 : deriv G i = veblenWith G 1 i := (veblenWith_one G_normal).symm ▸ rfl
  have H1 := veblen_G_fixed_native_second_tower hR one_pos (eq1 ▸ ia.le.trans ah)
  rw [← eq1] at H1
  have b1 := (admissible_epsilon H1.1).1
  have hlt : (deriv G i)^ω < (deriv G i)^ω * ω := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0
      (opow_pos ω b1.pos)
  exact ⟨deriv G i, zi, ia, H1.1, hlt.trans_le H1.2⟩

/-- If `fanCut b n < μ_R(b)` holds cofinally on epsilons `b < a` for an epsilon
`a ≤ nativeChainIndex 1`, then the `n`-th native fan landmark satisfies `nBase R n ≤ a`. -/
theorem fanCut_cofinal_implies_nBase_le {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (ah : a ≤ nativeChainIndex 1) (E : (ω:O)^a = a) (n : Nat)
    (Supply : ∀ z < a, ∃ b, z < b ∧ b < a ∧ (ω:O)^b = b ∧ fanCut b n < muVal R b) :
    nBase R n ≤ a := by
  have cut := fanCut_cofinal_lower_bound hR ah E n Supply
  have aA := ah.trans_lt (nativeChainIndex_lt_A 1)
  have K := kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
  obtain ⟨ξ, hξ, l, hlen, hG, hW⟩ := (native_grid_fan_exact_cut hR aA E K n).2 cut
  have F : FanHost R (n + 1) a :=
    ⟨aA, E, ξ, hξ, l, hlen, hG, fun x hx =>
      ⟨nuVal R a ξ + x, hW x hx, (Ordinal.add_sub_cancel _ _).symm⟩⟩
  exact (minimum_fan_host hR (n + 1)).1.2 F

/-- Cofinal `fanCut b n < μ_R(b)` below `wBase n` (assuming `wBase n ≤ nativeChainIndex 1`)
forces `nBase R n ≤ wBase n`. -/
theorem nBase_le_wBase_of_cofinal_fanCut_exceedance {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : Nat) (H : wBase n ≤ nativeChainIndex 1)
    (Supply : ∀ z < wBase n, ∃ b, z < b ∧ b < wBase n ∧ (ω:O)^b = b ∧ fanCut b n < muVal R b) :
    nBase R n ≤ wBase n :=
  fanCut_cofinal_implies_nBase_le hR H
    (DotWilkenBridgeWilkenExactFanLandmarks.wilken_first_exact_grid_fan_cut n).1.2.1 n Supply

/-- Packaged comparison diagnostic for `a₁ = nBase R 1` vs `wBase 1 = Θ²₀(3)` and
`point = φ(ω, 1, 0)`. -/
theorem point_lt_wBase_one : point < wBase 1 :=
  point_lt_smallVeblen.trans svo_lt_bigTheta_std_two_three_zero

theorem second_landmark_vs_wBase_one_diagnostic {R : Rows} (hR : presents (· ≤ 2) false R) :
    (nBase R 1 ≤ point → nBase R 1 < wBase 1 ∧ muBase 1 (nBase R 1) < muVal R (nBase R 1)) ∧
    (nBase R 1 = wBase 1 → muVal R (wBase 1) = muBase 1 (wBase 1)) ∧
    (wBase 1 < nBase R 1 → wBase 1 < nativeChainIndex 1 ∧ muVal R (wBase 1) < muBase 1 (wBase 1)) := by
  have P := paired_fan_landmarks hR 1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hlt : nBase R 1 < wBase 1 := h.trans_lt point_lt_wBase_one
    exact ⟨hlt, P.2.1 hlt⟩
  · exact h ▸ P.1 h
  · exact ⟨h.trans (nBase_lt_host hR 1), P.2.2 h⟩

#print axioms code_atBase_lt_nextEps
#print axioms code_supply_diagram_copy
#print axioms code_supply_forces_mul_omega_gt
#print axioms code_supply_forces_opow_le
#print axioms opow_code_tail_upper_bound
#print axioms rootPowerCode_eval
#print axioms fanCutCode_eval
#print axioms towerCode_eval
#print axioms omegaPowerCode_eval
#print axioms omegaPowerTimesOmegaCode_eval
#print axioms fanCut_cofinal_lower_bound
#print axioms fanCut_tail_upper_bound
#print axioms tower_cofinal_lower_bound
#print axioms tower_tail_upper_bound
#print axioms a_opow_omega_cofinal_lower_bound
#print axioms a_opow_omega_tail_upper_bound
#print axioms a_opow_omega_mul_omega_cofinal_lower_bound
#print axioms veblen_G_fixed_native_second_tower
#print axioms derivG_limit_muVal_ge_opow_omega
#print axioms fanCut_cofinal_implies_nBase_le
#print axioms nBase_le_wBase_of_cofinal_fanCut_exceedance
#print axioms point_lt_wBase_one
#print axioms second_landmark_vs_wBase_one_diagnostic
end
end LogicUnity.CrossRepo.WilkenBridgeCodeSupplyAndSecondLandmark
