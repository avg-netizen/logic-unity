import LogicUnity.CrossRepo.DotWilkenListTerminalMode
import LogicUnity.CrossRepo.DotWilkenShiftedDegreeBound
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsArithmetic

/-!
# Uniform terminal room, baseline, and exact grid identification for arbitrary finite lists

Extends `DotWilkenListTerminalMode` uniformly to all nonempty strictly decreasing
polynomial lists `w = v :: l` (`2 ≤ v.degree`, `DigitsOK a N w`, `δ < a`):
1. `ListHost`, `ListOuterHost`, `ListRoom`, `listOffset`, `list_width_native`,
   `ListRoom_in_bar`, `list_wall_before_next_cell`, `list_higher_all_room`, `list_baseline`.
2. `list_room_mono`, `list_room_at_kappa_iff_wall`, `list_all_room_iff`,
   `list_mode_next_iff`, `list_base_iff`.
3. `list_inner_grid_read`, `list_terminal_at_grid`: uniform exact terminal grid
   identification (handling both `ackExp a < prefixValue a 0 w` via `aligned_width_before`
   and the minimal list `prefixValue a 0 w = ackExp a` via `ack_cap_previous`).
4. `list_tail_reach`: uniform raw tail-reach `ReachWall (rel1 a) (a * (p + d)) (a * (p + d) + logend d)`
   for every positive offset `0 < d < a`, via `finite_cell_tail_reach`.
-/

namespace LogicUnity.CrossRepo.DotWilkenListTerminalRoom
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1 admissible_epsilon native_kappa_gt_one on_grid)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open AnswerCoreFirstChainThreshold HeightStopsTerminalCaps
open DotWilkenFiniteDegreeGrid DotWilkenPolynomialGrid DotWilkenDegreeExhaustDigits
open DotWilkenDegreeExhaustCaps
open DotWilkenShiftedDegreeRaw DotWilkenShiftedDegreeBound
open DotWilkenListPrefixBudget DotWilkenListPrefixRealize DotWilkenListTerminalMode
open DotWilkenMixedLeadingWidth DotWilkenLeadingInnerMode
open DotWilkenBridgeEpsilonHullOrdinalOps DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeRelativeWallAdd RelativeKappaWallRecurrence RelativeBelowEpsilon RelativeBelowEpsilonCaps
open DotWilkenBridgeNativeCellFold (in_bar_lower bar_bounds)
open DotWilkenBridgeRankedCapRaw (ReachWall)
open DotWilkenBridgeNoAlignedTerminalLimit (terminal_limit_no_successor_grid)
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ ack_cap_previous)
open DotWilkenCubeOuterBound (cOuter_nonterminal_width)
open DotWilkenQuinaryVertexRead (factor_two)
noncomputable section
set_option maxHeartbeats 12000000

def listOffset (w : List Place) (a δ r : O) : O := listGrid a w δ + r

def ListHost (N : ℕ) (w : List Place) (R : Rows) (δ a : O) : Prop :=
  ∃ v l, w = v :: l ∧ 2 ≤ v.degree ∧ DigitsOK a N (v :: l) ∧ δ < a ∧
    a ≤ nativeChainIndex 1 ∧ IsEps a ∧ listMode a (v :: l) δ ≤ muVal R a

def ListOuterHost (N : ℕ) (w : List Place) (R : Rows) (a : O) : Prop :=
  ∃ v l, w = v :: l ∧ 2 ≤ v.degree ∧ DigitsOK a N (v :: l) ∧
    a ≤ nativeChainIndex 1 ∧ IsEps a ∧ (ω : O) ^ prefixValue a 0 (v :: l) ≤ muVal R a

def ListRoom (w : List Place) (R : Rows) (a δ r : O) : Prop :=
  r < a ∧ listCrest R a w δ + r ≤ lhVal a

theorem listRes_lt {a : O} (E : IsEps a) {N : ℕ} {w : List Place}
    (NE : w ≠ []) (OK : DigitsOK a N w) {δ : O} (D : δ < a) :
    listRes w δ < a := by
  unfold listRes widthResid
  split
  · exact (logend_le_self _).trans_lt (list_last_digit NE OK).2.2.2
  · exact (logend_le_self _).trans_lt (tail_adm_lt E D)

theorem listRes_zero (w : List Place) : listRes w 0 = tailLog w := by
  by_cases H : tailLog w = 0
  · have L : logend (1 : O) = 0 := by simpa only [zero_add] using finite_logend_add_one 0
    simp [listRes, tailAdm, widthResid, H, L]
  · simp [listRes, tailAdm, widthResid, H]

theorem listMode_strict (a : O) (w : List Place) : StrictMono (listMode a w) := by
  intro δ ζ H
  apply (isNormal_opow one_lt_omega0).strictMono
  apply (add_lt_add_iff_left _).2
  unfold tailAdm
  split
  · exact (add_lt_add_iff_left _).2 H
  · exact H

theorem list_prefix_lt_degree {a : O} (E : IsEps a) {N : ℕ} {w : List Place}
    (OK : DigitsOK a N w) : prefixValue a 0 w < degreeFactor a (N + 1) :=
  prefix_before_degree E fun u U =>
    ⟨Nat.lt_succ_of_le (OK.2 u U).2.1, (OK.2 u U).2.2.2⟩

theorem list_prefix_eq_ackExp_tailLog {a : O} (E : IsEps a) {N : ℕ} {v : Place} {l : List Place}
    (H : 2 ≤ v.degree) (OK : DigitsOK a N (v :: l)) (Eq : prefixValue a 0 (v :: l) = ackExp a) :
    lastDegree (v :: l) = 2 ∧ tailLog (v :: l) = 0 := by
  obtain ⟨DP, _, CP, CA⟩ := OK.2 v List.mem_cons_self
  have hterm : degreeFactor a v.degree * v.coeff ≤ ackExp a := by
    rw [← Eq, prefix_cons, shiftedExp, zero_add]
    exact prefix_le_value a _ l
  have hge : ackExp a ≤ degreeFactor a v.degree * v.coeff := by
    calc
      ackExp a = degreeFactor a 2 * 1 := by rw [factor_two E, mul_one]
      _ ≤ degreeFactor a v.degree * v.coeff :=
        mul_le_mul' (degree_factor_mono E H) (one_le_iff_pos.2 CP)
  have heq_term : degreeFactor a v.degree * v.coeff = ackExp a := le_antisymm hterm hge
  have hdeg : v.degree = 2 := by
    by_contra hne
    have h3 : 3 ≤ v.degree := by omega
    have hgt : ackExp a < degreeFactor a v.degree := by
      have h23 : degreeFactor a 2 < degreeFactor a 3 := by
        rw [degree_factor_succ E 2]
        exact (mul_one _).symm.trans_lt
          ((isNormal_mul_right (degree_factor_pos a 2)).strictMono (one_lt_of_eps E))
      exact (factor_two E).symm ▸ h23.trans_le (degree_factor_mono E h3)
    have hge2 : degreeFactor a v.degree ≤ degreeFactor a v.degree * v.coeff :=
      (mul_one _).symm.trans_le (mul_le_mul_right (one_le_iff_pos.2 CP) _)
    exact (hgt.trans_le hge2).ne' heq_term
  have hcoeff : v.coeff = 1 := by
    rw [hdeg, factor_two E] at heq_term
    have hap : 0 < ackExp a := mul_pos (one_lt_of_eps E).pos (one_lt_of_eps E).pos
    exact (isNormal_mul_right hap).strictMono.injective (heq_term.trans (mul_one _).symm)
  have hnil : l = [] := by
    cases l with
    | nil => rfl
    | cons u rest =>
      obtain ⟨uDP, _, uCP, _⟩ := OK.2 u (List.mem_cons_of_mem _ List.mem_cons_self)
      have hpos : 0 < prefixValue a 0 (u :: rest) := by
        rw [prefix_cons, shiftedExp, zero_add]
        exact (mul_pos (degree_factor_pos a u.degree) uCP).trans_le (prefix_le_value a _ rest)
      have hsum : prefixValue a 0 (v :: u :: rest) =
          degreeFactor a v.degree * v.coeff + prefixValue a 0 (u :: rest) := by
        rw [prefix_cons, shiftedExp, zero_add, ← add_zero (degreeFactor a v.degree * v.coeff),
          prefix_shift, add_zero]
      rw [hsum, heq_term] at Eq
      exact ((lt_add_of_pos_right (ackExp a) hpos).ne' Eq).elim
  subst hnil
  refine ⟨by simp [lastDegree, hdeg], ?_⟩
  simp only [tailLog, lastCoeff, hcoeff]
  simpa only [zero_add] using finite_logend_add_one 0

theorem list_width_native {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) {N : ℕ} {v : Place} {l : List Place}
    (H : 2 ≤ v.degree) (OK : DigitsOK a N (v :: l)) {δ : O} (D : δ < a)
    (Q : listMode a (v :: l) δ < muVal R a) :
    nuWidth R a (listMode a (v :: l) δ) = a * (listGridExp a (v :: l) δ + 1) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have W := powerWidthIdx_mul hR AA E Q
  rw [K] at W
  exact W.symm.trans (list_width hR AA E H OK D Q)

theorem ListRoom_in_bar {R : Rows} (hR : presents (· ≤ 2) false R)
    {a δ r x : O} {N : ℕ} {v : Place} {l : List Place}
    (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (_ : kappaVal R a = a)
    (H : 2 ≤ v.degree) (OK : DigitsOK a N (v :: l)) (D : δ < a)
    (M : listMode a (v :: l) δ ≤ muVal R a) (W : ListRoom (v :: l) R a δ r)
    (X : x ≤ listOffset (v :: l) a δ r) :
    nuVal R a (listMode a (v :: l) δ) + x ∈ blockJBar R a (listMode a (v :: l) δ) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have S := (add_le_add_iff_left (nuVal R a (listMode a (v :: l) δ))).2 X
  unfold blockJBar
  rcases M.lt_or_eq with NT | T
  · rw [if_pos NT]
    have Q := nuWidth_endpoint hR AA E NT
    rw [list_width_native hR AH E H OK D NT, mul_add_one] at Q
    exact ⟨le_self_add, S.trans_lt (((add_lt_add_iff_left _).2
      ((add_lt_add_iff_left _).2 W.1)).trans_eq Q)⟩
  · rw [if_neg T.not_lt]
    exact ⟨le_self_add, S.trans (by simpa only [listCrest, listOffset, add_assoc] using W.2)⟩

theorem list_wall_before_next_cell {R : Rows} (hR : presents (· ≤ 2) false R)
    {a δ : O} {N : ℕ} {v : Place} {l : List Place}
    (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (H : 2 ≤ v.degree)
    (OK : DigitsOK a N (v :: l)) (D : δ < a) (M : muVal R a = listMode a (v :: l) δ) :
    lhVal a < listCrest R a (v :: l) δ + a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 AA ai M.ge
  have Cap := (list_bounds hR AA E H OK D M).2
  have Q : liftChart R a (nuVal R a (listMode a (v :: l) δ))
      (a * (listGridExp a (v :: l) δ + 1)) = listCrest R a (v :: l) δ + a := by
    rw [← add_zero (a * (listGridExp a (v :: l) δ + 1)), lift_mul_add a1.pos, K,
      kappaVal_zero hR, add_zero, mul_add_one, listCrest, listGrid, add_assoc]
  exact lt_of_not_ge fun P => Cap.not_ge ((chart_adjunction hR AA E V.1.2).1 (Q.trans_le P))

theorem list_higher_all_room {R : Rows} (hR : presents (· ≤ 2) false R)
    {a δ r : O} {N : ℕ} {v : Place} {l : List Place}
    (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (H : 2 ≤ v.degree)
    (OK : DigitsOK a N (v :: l)) (D : δ < a)
    (M : listMode a (v :: l) δ < muVal R a) (R0 : r < a) :
    ListRoom (v :: l) R a δ r := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have L := nuWidth_endpoint hR AA E M
  rw [list_width_native hR AH E H OK D M, mul_add_one, ← add_assoc] at L
  exact ⟨R0, (((add_lt_add_iff_left _).2 R0).trans_eq L).le.trans
    (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt M)).1.2⟩

theorem list_baseline {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {a δ : O} (H : ListHost N w R δ a) :
    ListRoom w R a δ (lhVal (listRes w δ)) := by
  obtain ⟨v, l, rfl, DT, OK, D, AH, E, Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  let r := listRes (v :: l) δ
  let g := listGridExp a (v :: l) δ
  let qv := nuVal R a (listMode a (v :: l) δ)
  let p := listCrest R a (v :: l) δ
  have RA : r < a := listRes_lt E (List.cons_ne_nil _ _) OK D
  have LR := (lhVal_lt_kappaVal_of_lt hR RA AA).trans_eq K
  rcases Q.lt_or_eq with NT | TT
  · exact list_higher_all_room hR AH E DT OK D NT LR
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have L := (list_bounds hR AA E DT OK D TT.symm).1
  have J := (chart_adjunction hR AA E V.1.2).2 L
  change liftChart R a qv (a * g + r) ≤ lhVal a at J
  rw [lift_mul_add RA, K] at J
  have J' : p + kappaVal R r ≤ lhVal a := J
  refine ⟨LR, ?_⟩
  change p + lhVal r ≤ lhVal a
  rcases eq_zero_or_pos r with R0 | R0
  · simpa only [R0, kappaVal_zero hR, lhVal_zero, add_zero] using J'
  have DV : a ∣ qv := (congrArg (fun k => k ∣ qv) K).mp V.2.1
  have DP : a ∣ p := dvd_add DV (dvd_mul_right _ _)
  obtain ⟨j, Jj⟩ := DP
  have S : R 1 (p + kappaVal R r) (p + lhVal r) := by
    rw [Jj]
    have L0 := (smallInterval_recurrence hR a1 AA ai j _ _
      (R0.trans_le (le_kappaVal hR (RA.trans AA))) (kappaVal_le_lhVal hR (RA.trans AA))
      (LR.le.trans_eq K.symm)).1.2 (kappaVal_spec hR (RA.trans AA)).2.1.1
    simpa only [K] using L0
  have H0 := (kappaVal_spec hR AA).2.1.1
  exact (kappaVal_spec hR AA).2.1.2 ((laws hR).trans
    ((laws hR).between H0 (V.1.1.trans (le_self_add.trans le_self_add)) J') S)

theorem list_room_mono {w : List Place} {R : Rows} {a δ r s : O}
    (H : ListRoom w R a δ s) (L : r ≤ s) : ListRoom w R a δ r :=
  ⟨L.trans_lt H.1, ((add_le_add_iff_left _).2 L).trans H.2⟩

theorem list_room_at_kappa_iff_wall {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {a δ x : O} (Base : ListHost N w R δ a) (X : x < a) :
    ListRoom w R a δ (kappaVal R x) ↔ ListRoom w R a δ (lhVal x) := by
  obtain ⟨v, l, rfl, DT, OK, D, AH, E, Q⟩ := Base
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have Xr := (lhVal_lt_kappaVal_of_lt hR X AA).trans_eq K
  have KP := kappaVal_le_lhVal hR (X.trans AA)
  refine ⟨?_, fun W => list_room_mono W KP⟩
  intro M
  rcases eq_zero_or_pos x with rfl | X0
  · simpa only [lhVal_zero, kappaVal_zero hR] using M
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  let p := listCrest R a (v :: l) δ
  let qv := nuVal R a (listMode a (v :: l) δ)
  have DV : kappaVal R a ∣ qv := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Pd : a ∣ p := dvd_add (show a ∣ qv from K ▸ DV) (dvd_mul_right a (listGridExp a (v :: l) δ))
  obtain ⟨j, J⟩ := Pd
  have PR : R 1 (p + kappaVal R x) (p + lhVal x) := by
    rw [J, ← show kappaVal R a * j = a * j from congrArg (· * j) K]
    exact (smallInterval_recurrence hR a1 AA ai j _ _
      (X0.trans_le (le_kappaVal hR (X.trans AA))) KP (Xr.le.trans_eq K.symm)).1.2
      (kappaVal_spec hR (X.trans AA)).2.1.1
  have Root := (kappaVal_spec hR AA).2.1.1
  have LB : kappaVal R a ≤ p + kappaVal R x :=
    (nuVal_mem_nuSet hR a1 AA ai Q).1.1.trans (le_self_add.trans le_self_add)
  exact ⟨Xr, (kappaVal_spec hR AA).2.1.2 ((laws hR).trans ((laws hR).between Root LB M.2) PR)⟩

theorem list_all_room_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {a δ : O} (H : ListHost N w R δ a) :
    listMode a w δ < muVal R a ↔ ∀ r < a, ListRoom w R a δ r := by
  obtain ⟨v, l, rfl, DT, OK, D, AH, E, Q⟩ := H
  refine ⟨fun J _ L => list_higher_all_room hR AH E DT OK D J L, ?_⟩
  intro W
  rcases Q.lt_or_eq with T | T
  · exact T
  have Limit := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have Hi := list_wall_before_next_cell hR AH E DT OK D T.symm
  rw [(isNormal_add_right (listCrest R a (v :: l) δ)).apply_of_isSuccLimit Limit] at Hi
  exact ((Ordinal.iSup_le fun j : Set.Iio a => (W j.1 j.2).2).not_gt Hi).elim

theorem list_mode_next_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    {a δ : O} {w : List Place} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) :
    listMode a w (δ + 1) ≤ muVal R a ↔ listMode a w δ < muVal R a := by
  refine ⟨(listMode_strict a w (lt_add_one δ)).trans_le, ?_⟩
  intro S
  obtain ⟨e, _, M⟩ := muVal_exists_opow hR (AH.trans_lt (nativeChainIndex_lt_A 1)) E
  let F := (isNormal_opow one_lt_omega0).strictMono
  have X : listModeExp a w δ < e := F.lt_iff_lt.1 (S.trans_eq M)
  have Y : tailAdm w (δ + 1) = tailAdm w δ + 1 := by
    unfold tailAdm
    split
    · rw [add_assoc]
    · rfl
  rw [listMode, listModeExp, Y, ← add_assoc, M]
  exact F.monotone (add_one_le_of_lt X)

theorem list_base_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {a : O} :
    ListHost N w R 0 a ↔ ListOuterHost N w R a := by
  constructor
  · rintro ⟨v, l, rfl, DT, OK, _, AH, E, Q⟩
    exact ⟨v, l, rfl, DT, OK, AH, E, ((isNormal_opow one_lt_omega0).monotone le_self_add).trans Q⟩
  · rintro ⟨v, l, rfl, DT, OK, AH, E, Q⟩
    refine ⟨v, l, rfl, DT, OK, (one_lt_of_eps E).pos, AH, E, ?_⟩
    rcases eq_zero_or_pos (tailLog (v :: l)) with Z | Z
    · have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
      obtain ⟨_, _, Lim, _, W⟩ := list_wall_data E DT OK
      have J : ∃ j, relativeWallIndex a (a * prefixValue a 0 (v :: l)) = a * (j + 1) := by
        refine ⟨prefixValue a 0 (v :: l) + (tailLength (v :: l) : O), ?_⟩
        rw [W, Z, add_zero, Nat.cast_succ, add_assoc]
      have Lt : (ω : O) ^ prefixValue a 0 (v :: l) < muVal R a := Q.lt_of_ne fun Eq =>
        (terminal_limit_no_successor_grid hR AA E Lim Eq) J
      obtain ⟨e, _, M⟩ := muVal_exists_opow hR AA E
      let F := (isNormal_opow one_lt_omega0).strictMono
      rw [listMode, listModeExp, tailAdm, if_pos Z, add_zero, M]
      exact F.monotone (add_one_le_of_lt (F.lt_iff_lt.1 (Lt.trans_eq M)))
    · simpa only [listMode, listModeExp, tailAdm, if_neg Z.ne', add_zero] using Q

theorem list_inner_grid_read {R : Rows} (hR : presents (· ≤ 2) false R)
    {a δ ξ p j : O} {N : ℕ} {v : Place} {l : List Place}
    (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (DT : 2 ≤ v.degree)
    (OK : DigitsOK a N (v :: l)) (D : δ < a)
    (Low : (ω : O) ^ prefixValue a 0 (v :: l) ≤ muVal R a)
    (Small : muVal R a ≤ listMode a (v :: l) δ)
    (Q : ξ ≤ muVal R a) (B : p ∈ blockJBar R a ξ)
    (Grid : p = nuVal R a ξ + kappaVal R a * j) :
    j ≤ listGridExp a (v :: l) δ ∧
      (j = listGridExp a (v :: l) δ → ξ = muVal R a ∧ muVal R a = listMode a (v :: l) δ) := by
  let w := v :: l
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  obtain ⟨u, _, HU⟩ := muVal_exists_opow hR AA E
  obtain ⟨PG, _⟩ := full_list_prefix E DT OK
  obtain ⟨GFloor, GP, GLim, GTLog, GWall⟩ := list_wall_data E DT OK
  have hdp : 0 < lastDegree w := (list_last_digit (List.cons_ne_nil _ _) OK).1
  let g := prefixValue a 0 w
  let F := (isNormal_opow one_lt_omega0).strictMono
  have L : g ≤ u := F.le_iff_le.1 (Low.trans_eq HU)
  have U : u ≤ g + tailAdm w δ := F.le_iff_le.1 (HU.symm.trans_le (by
    simpa only [listMode, listModeExp] using Small))
  obtain ⟨r, Ur⟩ := exists_add_of_le L
  have RD : r ≤ tailAdm w δ := (add_le_add_iff_left _).1 (Ur.symm.trans_le U)
  have RA := RD.trans_lt (tail_adm_lt E D)
  let b := widthIndex g (tailLength w) (tailLog w) r
  have BT : b ≤ listGridExp a w δ :=
    (widthIndex_strict g (tailLength w) (tailLog w)).monotone RD |>.trans_eq
      (tail_grid_formula a hdp δ)
  have gu : g ≤ b := le_self_add.trans le_self_add
  have Bcap : muVal R a = (ω : O) ^ (g + r) := HU.trans (congrArg ((ω : O) ^ ·) Ur)
  rcases Q.lt_or_eq with NT | T
  · have BB : nuWidth R a ξ ≤ a * b := by
      rcases eq_zero_or_pos ξ with rfl | P
      · have L0 := nuWidth_endpoint hR AA E NT
        rw [nuVal_succ_eq_lh2_add_kappa hR a1 AA ai NT, lh2_nuVal_zero hR a1 AA ai,
          nuVal_zero hR a1 AA ai] at L0
        rw [add_left_cancel L0, K]
        have h1b : (1 : O) ≤ b :=
          (one_le_iff_pos.2 ((mul_pos a1.pos a1.pos).trans_le GFloor)).trans gu
        simpa only [mul_one] using mul_le_mul_right h1b a
      obtain ⟨ζ, J, W⟩ := cOuter_nonterminal_width hR AH E NT P
      have I := J.trans_lt NT
      have U0 := F.lt_iff_lt.1 (I.trans_eq HU)
      rw [W]
      rcases lt_or_ge ζ g with hlt | hge
      · rcases GFloor.lt_or_eq with hgt | heq
        · have hcut : ackQ a ≤ muVal R a :=
            (F.monotone (add_one_le_of_lt hgt)).trans Low
          exact (aligned_width_before hR AH E (list_prefix_lt_degree E OK).le
            PG.aligned hgt hcut hlt I).trans (mul_le_mul_right gu _)
        · have hEq : g = ackExp a := heq.symm
          obtain ⟨hld, htl⟩ := list_prefix_eq_ackExp_tailLog E DT OK hEq
          have hJ : ∃ jj, relativeWallIndex a (a * g) = a * (jj + 1) := by
            refine ⟨g + (tailLength w : O), ?_⟩
            rw [GWall, htl, add_zero, Nat.cast_succ, add_assoc]
          have hlt_mu : (ω : O) ^ g < muVal R a := Low.lt_of_ne fun Eq =>
            (terminal_limit_no_successor_grid hR AA E GLim Eq) hJ
          have hgu : g + 1 ≤ u := add_one_le_of_lt (F.lt_iff_lt.1 (hlt_mu.trans_eq HU))
          have hr1 : (1 : O) ≤ r := (add_le_add_iff_left g).1 (hgu.trans_eq Ur)
          have hcut : ackQ a ≤ muVal R a := by
            rw [ackQ, ← hEq, HU]
            exact F.monotone hgu
          have hQ : (ω : O) ^ ackExp a < muVal R a := hEq ▸ hlt_mu
          have hζ : ζ < ackExp a := hEq ▸ hlt
          have hpc : powerCap R a ζ ≤ a * (ackExp a + 2) :=
            (powerCap_strict hR AA E hζ hQ).le.trans_eq (ack_cap_previous hR AA E hcut)
          have h2b : ackExp a + 2 ≤ b := by
            change ackExp a + 2 ≤ widthIndex g (tailLength w) (tailLog w) r
            rw [widthIndex_formula, hEq, htl, if_neg (lt_irrefl _), add_zero]
            have hlen : tailLength w = 1 := by rw [tailLength, hld]
            rw [hlen, Nat.cast_one, add_assoc]
            exact (add_le_add_iff_left _).2 (by
              rw [show (2 : O) = 1 + 1 by norm_num]
              exact (add_le_add_iff_left 1).2 hr1)
          exact hpc.trans (mul_le_mul_right h2b a)
      · obtain ⟨z, ZE⟩ := exists_add_of_le hge
        have ZR : z < r := (add_lt_add_iff_left _).1 (ZE.symm.trans_lt (U0.trans_eq Ur))
        rw [ZE, finite_cell_nonterminal hR AA E GFloor GP GLim _ GTLog GWall _ (ZR.trans RA) (ZE ▸ I)]
        exact mul_le_mul_right (add_one_le_of_lt (widthIndex_strict g (tailLength w) (tailLog w) ZR)) _
    unfold blockJBar at B
    rw [if_pos NT, ← nuWidth_endpoint hR AA E NT, Grid, K] at B
    have LT : j < b := (mul_lt_mul_iff_right₀ a1.pos).1
      ((add_lt_add_iff_left _).1 (B.2.trans_le ((add_le_add_iff_left _).2 BB)))
    exact ⟨LT.le.trans BT, fun J => (LT.not_ge (J.symm ▸ BT)).elim⟩
  have P : liftChart R a (nuVal R a ξ) (a * j) = p := by
    rw [← add_zero (a * j), lift_mul_add a1.pos, kappaVal_zero hR, add_zero, Grid]
  have W := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ, Q, B⟩).2
  have L' := (chart_adjunction hR AA E (nuVal_mem_nuSet hR a1 AA ai Q).1.2).1 (P.trans_le W)
  change a * j ≤ lowerChart R a (nuVal R a ξ) (lhVal a) at L'
  rw [T, Bcap] at L'
  change a * j ≤ terminalCap R a (g + r) at L'
  have J := Order.lt_add_one_iff.1 ((mul_lt_mul_iff_right₀ a1.pos).1
    (L'.trans_lt (finite_cell_terminal_bounds hR AA E GFloor GP GLim _ GTLog GWall RA Bcap).2))
  refine ⟨J.trans BT, fun JE => ⟨T, ?_⟩⟩
  have M : r = tailAdm w δ := RD.antisymm (le_of_not_gt fun Hlt =>
    (widthIndex_strict g (tailLength w) (tailLog w) Hlt).not_ge (by
      have JV := JE ▸ J
      rwa [← tail_grid_formula a hdp δ] at JV))
  rw [Bcap, M, listMode, listModeExp]

theorem list_terminal_at_grid {R : Rows} (hR : presents (· ≤ 2) false R)
    {a δ ξ p : O} {N : ℕ} {v : Place} {l : List Place}
    (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (DT : 2 ≤ v.degree)
    (OK : DigitsOK a N (v :: l)) (D : δ < a)
    (L : (ω : O) ^ prefixValue a 0 (v :: l) ≤ muVal R a)
    (M : muVal R a ≤ listMode a (v :: l) δ) (Q : ξ ≤ muVal R a)
    (LOW : nuVal R a ξ + listGrid a (v :: l) δ ≤ p) (P : R 2 (nuVal R a ξ) p) :
    muVal R a = listMode a (v :: l) δ ∧ ξ = listMode a (v :: l) δ ∧ p = listCrest R a (v :: l) δ := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 P
  obtain ⟨j, J⟩ := on_grid (native_kappa_gt_one hR AA E).pos
    (nuVal_mem_nuSet hR a1 AA ai Q).2.1 PP.2 (in_bar_lower PP.1)
  obtain ⟨V, W⟩ := list_inner_grid_read hR AH E DT OK D L M Q PP.1 J
  have JL : listGridExp a (v :: l) δ ≤ j := (mul_le_mul_iff_right₀ a1.pos).1
    ((add_le_add_iff_left _).1 (LOW.trans_eq (J.trans (by rw [K]))))
  have JE := V.antisymm JL
  have I := W JE
  exact ⟨I.2, I.1.trans I.2, by rw [J, I.1, I.2, JE, K, listCrest, listGrid]⟩

theorem list_tail_reach {a d : O} (E : IsEps a) {N : ℕ} {v : Place} {l : List Place}
    (DT : 2 ≤ v.degree) (OK : DigitsOK a N (v :: l)) (DP : 0 < d) (DA : d < a) :
    ReachWall (rel1 a) (a * (prefixValue a 0 (v :: l) + d))
      (a * (prefixValue a 0 (v :: l) + d) + logend d) := by
  obtain ⟨PG, GW⟩ := full_list_prefix E DT OK
  obtain ⟨hdp, hdn, _, hca⟩ := list_last_digit (List.cons_ne_nil _ _) OK
  have hlen : tailLength (v :: l) + 1 = lastDegree (v :: l) := by unfold tailLength; omega
  let T : FiniteCell a (prefixValue a 0 (v :: l) + d) N := {
    p := prefixValue a 0 (v :: l)
    r := d
    m := tailLength (v :: l)
    ρ := tailLog (v :: l)
    exp_eq := rfl
    floor := PG.floor
    base_lt := PG.bounded
    limit := polynomial_base_is_limit E PG.floor 0 PG.aligned
    residual_lt := (logend_le_self _).trans_lt hca
    pos_tail_lt := DA
    degree_le := hlen ▸ hdn
    wall := by rwa [hlen]
  }
  exact finite_cell_tail_reach E T DP

#print axioms list_width_native
#print axioms ListRoom_in_bar
#print axioms list_baseline
#print axioms list_all_room_iff
#print axioms list_base_iff
#print axioms list_inner_grid_read
#print axioms list_terminal_at_grid
#print axioms list_tail_reach
end
end LogicUnity.CrossRepo.DotWilkenListTerminalRoom
