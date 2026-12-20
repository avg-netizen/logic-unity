import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalTransfinite
import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalFan
import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalRealize
import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapCNF
import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapPacket
import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapNormalize
import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapDivisibility
import LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls

namespace LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RnCarlson2016Part1Sec2
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeGridCoordinates DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalFan
open DotWilkenBridgePostDiagonalRealize DotWilkenBridgePostDiagonalTransfinite
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapDivisibility
open DotWilkenBridgeMixedCapNormalize DotWilkenBridgeMixedCapRealize DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapCNF
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open AnswerCoreFirstChainThreshold
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero secOmegaSucc_eps secOmegaSucc_lt_svo)
open WilkenBridgeAllEpsBelowBHOWalls (all_eps_below_BHO_wall_grid_dichotomy)
open DotWilkenBridgePostDiagonalComparison (postLandmark)
open DotWilkenBridgePostDiagonalEarly (positive_post_mode_cannot_occur_at_or_before_diagonal)
open WilkenBridgePostDiagonalTransfiniteWalls
open private omega_lt_svo from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
noncomputable section
set_option maxHeartbeats 6000000

private theorem omega0_lt_of_eps {a : O} (E : IsEps a) : (ω : O) < a := by
  simpa only [opow_one] using ((isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps E)).trans_eq E

/-! ### Section 1: Post-Diagonal Transfinite Grid Bound and Local Divisibility -/

theorem postMixedExp_eq_diagonal_add (a δ : O) :
    postMixedExp a δ = diagonalExp a + δ := by
  simp only [postMixedExp, diagonalExp, cutExp, add_assoc]

theorem grid_coeff_below_later_transfinite_diagonal_mode {R : Rows} (hR : presents (· ≤ 2) false R)
    {a δ ξ p j : O} (AA : a < A) (E : IsEps a) (W : ω ≤ δ) (DB : δ < a)
    (Low : diagonalPower a ≤ muVal R a) (Small : muVal R a < postMixedIndex a δ)
    (Q : ξ ≤ muVal R a) (B : p ∈ blockJBar R a ξ) (Grid : p = nuVal R a ξ + kappaVal R a * j) :
    j < postMixedExp a δ := by
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  let e := diagonalExp a
  have e1 : e + 1 < postMixedExp a δ := by
    rw [postMixedExp_eq_diagonal_add]
    exact (add_lt_add_iff_left e).2 (one_lt_omega0.trans_le W)
  obtain ⟨u, _, HU⟩ := muVal_exists_opow hR AA E
  have EU : e ≤ u := (isNormal_opow one_lt_omega0).strictMono.le_iff_le.1 (Low.trans_eq HU)
  have UT : u < postMixedExp a δ :=
    (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (HU.symm.trans_lt Small)
  rcases Q.lt_or_eq with I | I
  · have Wd : nuWidth R a ξ ≤ kappaVal R a * u := by
      rcases lt_or_ge ξ (diagonalPower a) with F | F
      · exact (pre_diagonal_width_le hR AA E (omega0_le_of_opow_self E) le_rfl Low F).trans
          (mul_le_mul_right EU _)
      · have X0 : 0 < ξ := (opow_pos _ omega0_pos).trans_le F
        obtain ⟨ζ, f, G⟩ := exact_last_power X0
        have NE : (ω : O) ^ ζ ≤ ξ := by
          rw [G]
          conv_lhs => rw [← mul_one ((ω : O) ^ ζ)]
          exact mul_le_mul_right (one_le_iff_pos.2 (lt_add_one f).bot_lt) _
        have N := NE.trans_lt I
        have ZU := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (N.trans_eq HU)
        have W0 : nuWidth R a ξ = kappaVal R a * powerWidthIdx R a ζ := by
          have H : ξ = (ω : O) ^ ζ * f + (ω : O) ^ ζ := G.trans (mul_add_one _ _)
          rw [H, nuWidth_shift hR AA E (opow_pos _ omega0_pos) (H ▸ I), ← powerWidthIdx_mul hR AA E N]
        rw [W0]
        rcases lt_or_ge ζ e with Z | Z
        · have Z0 : (ω : O) ^ ζ < diagonalPower a := (isNormal_opow one_lt_omega0).strictMono Z
          have Z1 := pre_diagonal_width_le hR AA E (omega0_le_of_opow_self E) le_rfl Low Z0
          rw [← powerWidthIdx_mul hR AA E N] at Z1
          exact Z1.trans (mul_le_mul_right EU _)
        · obtain ⟨r, RR⟩ := exists_add_of_le Z
          rcases eq_zero_or_pos r with rfl | RP
          · have ζE : ζ = e + ((0 : ℕ) : O) := by simpa using RR
            have C := post_powerCap_finite_translate hR AA E 0 (by rwa [← ζE])
            have EQ : powerWidthIdx R a ζ = ζ + 1 := mul_left_cancel₀ a1.pos.ne' (ζE.symm ▸ C)
            rw [EQ]
            exact mul_le_mul_right (add_one_le_of_lt ZU) _
          · have Rδ : r < δ := (add_lt_add_iff_left e).1
              (RR.symm.trans_lt (ZU.trans (UT.trans_eq (postMixedExp_eq_diagonal_add a δ))))
            have ζM : ζ = postMixedExp a r := RR.trans (postMixedExp_eq_diagonal_add a r).symm
            have N' : postMixedIndex a r < muVal R a := by simpa [postMixedIndex, ζM] using N
            have HW := (post_diagonal_positive_band_bar_geometry hR AA E RP (Rδ.trans DB)).1 N'
            rw [postMixedIndex, ← powerWidthIdx_mul hR AA E N'] at HW
            have EQ : powerWidthIdx R a (postMixedExp a r) = postMixedExp a r + 1 :=
              mul_left_cancel₀ (native_kappa_gt_one hR AA E).pos.ne' HW
            rw [ζM, EQ]
            exact mul_le_mul_right (add_one_le_of_lt (ζM ▸ ZU)) _
    unfold blockJBar at B
    rw [if_pos I, ← nuWidth_endpoint hR AA E I, Grid] at B
    exact ((mul_lt_mul_iff_right₀ (native_kappa_gt_one hR AA E).pos).1
      ((add_lt_add_iff_left _).1 (B.2.trans_le ((add_le_add_iff_left _).2 Wd)))).trans UT
  · have V : liftChart R a (nuVal R a ξ) (a * j) = p := by
      rw [← add_zero (a * j), lift_mul_add a1.pos, kappaVal_zero hR, add_zero, Grid]
    have Wall := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ, Q, B⟩).2
    have L := (chart_adjunction hR AA E (nuVal_mem_nuSet hR a1 AA ai Q).1.2).1 (V.trans_le Wall)
    have T : a * j ≤ terminalCap R a u := by
      change a * j ≤ lowerChart R a (nuVal R a ((ω : O) ^ u)) (lhVal a)
      rw [← HU, ← I]
      exact L
    rcases EU.lt_or_eq with Elt | Eeq
    · obtain ⟨r, RR⟩ := exists_add_of_le EU
      have RP : 0 < r := (add_lt_add_iff_left e).1 ((add_zero e).trans_lt (Elt.trans_eq RR))
      have Rδ : r < δ := (add_lt_add_iff_left e).1
        (RR.symm.trans_lt (UT.trans_eq (postMixedExp_eq_diagonal_add a δ)))
      have uM : u = postMixedExp a r := RR.trans (postMixedExp_eq_diagonal_add a r).symm
      have HU' : muVal R a = postMixedIndex a r := by simpa [postMixedIndex, uM] using HU
      have CB := (post_diagonal_positive_band_bar_geometry hR AA E RP (Rδ.trans DB)).2 HU'
      rw [← uM] at CB
      exact (lt_add_one_iff.1 ((mul_lt_mul_iff_right₀ a1.pos).1 (T.trans_lt CB.2))).trans_lt UT
    · have C := terminal_limit_root_wall hR AA E
        (cutExp_limit a (NativeMuFirstLevel.eps_limit E a1.pos))
        (show (ω : O) ^ e = muVal R a from (congrArg ((ω : O) ^ ·) Eeq).trans HU.symm)
      obtain ⟨w, W0, _, Hi⟩ := C
      have Rel := (raw_diagonal_adjacent_grid E).2.1
      change w = relativeWallIndex a (a * e) at W0
      change terminalCap R a e < w + a at Hi
      rw [Rel] at W0
      rw [← Eeq] at T
      rw [W0, ← mul_add_one] at Hi
      exact (lt_add_one_iff.1 ((mul_lt_mul_iff_right₀ a1.pos).1 (T.trans_lt Hi))).trans_lt e1

theorem post_grid_rank_seed_forces_local_divisor {R : Rows} (hR : presents (· ≤ 2) false R)
    {b ξ p t j d η : O} {Y : Finset O}
    (AA : b < A) (E : IsEps b) (K : kappaVal R b = b) (Q : ξ ≤ muVal R b)
    (D : j = diagonalExp b + d) (DP : 0 < d) (DB : d < b) (HB : η < b)
    (Grid : p = nuVal R b ξ + kappaVal R b * j)
    (Edge : R 2 (nuVal R b ξ) p) (Reach : R 1 p t) (PE : p ≤ t)
    (TE : t ≤ lhVal b)
    {f : O → O} (Seed : SeedMap R Y f) (Bounds : ∀ y ∈ Y, p < f y ∧ f y ≤ t)
    (Rank : SeedRank R Y (lhVal η)) :
    (ω : O) ^ η ∣ d := by
  obtain ⟨b1, bi⟩ := admissible_epsilon E
  let v := nuVal R b ξ
  have J0 : 0 < j := D.symm ▸ (zero_le.trans_lt (lt_add_of_pos_right _ DP))
  have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 Edge
  have ⟨β, βA, Bd, Raw⟩ : ∃ β < b, (ω : O) ^ β ∣ d ∧ ReachWall (rel1 b) (b * j) (b * j + β) := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit d with rfl | ⟨s, rfl⟩ | L
    · exact (DP.ne rfl).elim
    · have J : b * j = b * (diagonalExp b + s + 1) := by
        rw [D, Order.succ_eq_add_one, add_assoc]
      refine ⟨0, b1.pos, by rw [opow_zero]; exact one_dvd _, ?_⟩
      rw [J, add_zero]
      exact rel_isLh_succ_mul b1.pos
    · obtain ⟨r, R0, β, BP, Align, F, _⟩ := limit_index_aligned_last_power L
      have βA : β < b := ((Ordinal.right_le_opow β one_lt_omega0).trans
        (F ▸ le_add_self)).trans_lt DB
      have Eq : (b + r) + (ω : O) ^ β = b + d := by rw [add_assoc, ← F]
      have B' := Eq.trans_lt (added_subbase_lt_next E DB)
      have Z := (principal_tail_after_wide_grid E BP βA B'
        (post_transfinite_grid_wall_bound E r (R0.trans DB))).2.2
      rw [Eq] at Z
      have CG : cutGrid b (b + d) = b * j := by
        rw [cutGrid, ← postMixedExp, postMixedExp_eq_diagonal_add, ← D]
      rw [CG] at Z
      exact ⟨β, βA, F.symm ▸ dvd_add Align (dvd_refl _), Z⟩
  apply dvd_trans (opow_dvd_opow ω ?_) Bd
  apply le_of_not_gt
  intro Βη
  have bb : β + 1 < b := (NativeMuFirstLevel.eps_limit E b1.pos).add_one_lt (Βη.trans HB)
  let r := kappaVal R (β + 1)
  have RL : r < kappaVal R b := kappaVal_strictMono hR bb AA
  have rK : kIndex r = β + 1 := kIndex_kappaVal hR (bb.trans AA)
  have Rβ : r = lhVal β + 1 := kappaVal_succ hR (bb.trans AA)
  have tP : t < p + r := lt_of_not_ge fun F => by
    have PBar : p + r ∈ blockJBar R b ξ := by
      rcases Q.lt_or_eq with N | N
      · unfold blockJBar
        rw [if_pos N]
        have P2 := ((rowTwo_nuVal_iff_mem_blockJ_dvd hR b1 AA bi Q).1 Edge).1.2
        have V := nuVal_succ_eq_lh2_add_kappa hR b1 AA bi N
        exact ⟨(in_bar_lower PP.1).trans le_self_add,
          (((add_lt_add_iff_left _).2 RL).trans_le (add_le_add_left P2 _)).trans_eq V.symm⟩
      · unfold blockJBar
        rw [if_neg N.not_lt]
        exact ⟨(in_bar_lower PP.1).trans le_self_add, F.trans TE⟩
    have R' := (laws hR).between Reach le_self_add F
    have PBar' : v + kappaVal R b * j + r ∈ blockJBar R b ξ := by
      rw [show v + kappaVal R b * j = p from Grid.symm]
      exact PBar
    have H := (native_grid_to_residual hR AA E Q J0 RL PBar').1.1
      (by rwa [show v + kappaVal R b * j = p from Grid.symm])
    rw [rK] at H
    exact (lt_add_one (b * j + β)).not_ge (by rw [add_assoc]; exact Raw.2 H)
  rw [Rβ, ← add_assoc] at tP
  have TT : t ≤ p + lhVal β := Order.lt_add_one_iff.1 tP
  have TT' : t - p ≤ lhVal β := (add_le_add_iff_left _).1
    ((Ordinal.add_sub_cancel_of_le PE).trans_le TT)
  have hβ : lhVal β < b := (lhVal_lt_kappaVal_of_lt hR (Βη.trans HB) AA).trans_eq K
  have R0 := seeded_rank_read_inside_any_grid_cell hR AA E K PP.2 PE (TT'.trans_lt hβ) Seed Bounds Rank
  exact (lhVal_strictMono Βη (HB.trans AA)).not_ge (R0.trans TT')

/-! ### Section 2: Post-Diagonal Word Packets, Reflection, and Normalization -/

def PostWordPacket (R : Rows) (w : List Tag) (Z : Finset O) (x t : O) : Prop :=
  ∃ p, LaterGridCarry R x p ∧ WordRead R x w p t ∧ R 1 x t ∧
    ∃ g : O → O, SeedMap R Z g ∧ ∀ u ∈ Z, x < g u ∧ g u ≤ t

theorem reflect_post_word_packet {R : Rows} (hR : presents (· ≤ 2) false R)
    {a t L : O} {w : List Tag} {Z : Finset O}
    (H : R 1 a L) (T : t < L) (J : ∃ x, 0 < x ∧ PostWordPacket R w Z x t) :
    ∃ e < a, ∃ x, 0 < x ∧ PostWordPacket R w Z x e := by
  obtain ⟨x, X, p, Carry, W, RT, g, G, Q⟩ := J
  have xp : x < p := (post_fan_root_and_rows (n := 0) Carry).1
  obtain ⟨U1, UX1, UP1, UB1, M1⟩ := post_fan_support (n := 0) Carry
  obtain ⟨U2, UX2, UP2, UT2, UB2, M2⟩ := word_read_support xp.le W
  let S := insert (0 : O) ((U1 ∪ U2) ∪ Z.image g)
  have mem0 : (0 : O) ∈ S := Finset.mem_insert_self _ _
  have incl1 {q : O} (Pq : q ∈ U1) : q ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ Pq))
  have incl2 {q : O} (Pq : q ∈ U2) : q ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ Pq))
  have gS (u) (U : u ∈ Z) : g u ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ U))
  have memx : x ∈ S := incl2 UX2
  have memp : p ∈ S := incl2 UP2
  have memt : t ∈ S := incl2 UT2
  have PT : p ≤ t := word_read_start_le W
  have SL (u : O) (U0 : u ∈ S) : u < L := by
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at U0
    rcases U0 with rfl | (U0 | U0) | ⟨u, U0, rfl⟩
    · have xt : x < t := xp.trans_le PT
      exact X.trans (xt.trans T)
    · exact ((UB1 _ U0).2.trans PT).trans_lt T
    · exact (UB2 _ U0).2.trans_lt T
    · exact (Q _ U0).2.trans_lt T
  obtain ⟨h, C, HA, HL⟩ := covering_lt_of_rowOne hR H SL
  have h0 := (HL _ mem0).antisymm zero_le
  have hx : 0 < h x := by simpa only [h0] using C.1 _ mem0 _ memx X
  have N {u v : O} (U : u ∈ S) (V : v ∈ S) (Le : u ≤ v) : h u ≤ h v := by
    rcases Le.lt_or_eq with J | rfl
    · exact (C.1 _ U _ V J).le
    · exact le_rfl
  refine ⟨h t, HA _ memt, h x, hx, h p,
    M1 h ⟨(fun q Pq r Pr => C.1 q (incl1 Pq) r (incl1 Pr)),
      (fun q Pq r Pr => C.2.1 q (incl1 Pq) r (incl1 Pr)),
      (fun q Pq r Pr => C.2.2 q (incl1 Pq) r (incl1 Pr))⟩,
    M2 h ⟨(fun q Pq r Pr => C.1 q (incl2 Pq) r (incl2 Pr)),
      (fun q Pq r Pr => C.2.1 q (incl2 Pq) r (incl2 Pr)),
      (fun q Pq r Pr => C.2.2 q (incl2 Pq) r (incl2 Pr))⟩,
    C.2.1 _ memx _ memt RT, h ∘ g, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u U v V Le
    exact C.1 _ (gS u U) _ (gS v V) (G.1 u U v V Le)
  · intro u U v V Le R1
    exact C.2.1 _ (gS u U) _ (gS v V) (G.2.1 u U v V Le R1)
  · intro u U v V Le R2
    exact C.2.2 _ (gS u U) _ (gS v V) (G.2.2 u U v V Le R2)
  · intro u U
    exact ⟨C.1 _ memx _ (gS u U) (Q u U).1, N (gS u U) memt (Q u U).2⟩

theorem post_low_cap_word_bounds {R : Rows} (hR : presents (· ≤ 2) false R)
    {b Δ ξ e : O} (BH : b ≤ nativeChainIndex 1) (E : IsEps b) (W : ω ≤ Δ) (D : Δ < b)
    (Low : diagonalPower b ≤ muVal R b) (Small : muVal R b < postMixedIndex b Δ)
    (Q : ξ ≤ muVal R b) (EL : e ≤ lhVal b) :
    ∀ {w : List Tag}, w ≠ [] → descendingWord w → rankWord R w → (∀ u ∈ w, u.1 < b) →
      ∀ {c s : O}, (∀ u ∈ w, (ω : O) ^ u.1 ∣ c) →
        nuVal R b ξ + b * (diagonalExp b + c) ≤ s → WordRead R (nuVal R b ξ) w s e →
        c + wordValue w < Δ := by
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1, bi⟩ := admissible_epsilon E
  let v := nuVal R b ξ
  have VK := (nuVal_mem_nuSet hR b1 AA bi Q).2.1
  intro w
  induction w with
  | nil => intro Ne; exact (Ne rfl).elim
  | cons u w IH =>
    intro _ Desc Rank Exps c s Prefix Start Read
    obtain ⟨p, t, SP, PT, TE, RP, RT, ⟨f, Seed, Bounds⟩, Tail⟩ := Read
    have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 RP
    obtain ⟨j, Grid⟩ := on_grid (native_kappa_gt_one hR AA E).pos VK PP.2 (in_bar_lower PP.1)
    have Lower : diagonalExp b + c < j := by
      have T := Start.trans_lt SP
      rw [Grid, K] at T
      exact (mul_lt_mul_iff_right₀ b1.pos).1 ((add_lt_add_iff_left v).1 T)
    obtain ⟨d, DJ⟩ := exists_add_of_le (le_self_add.trans Lower.le)
    have CD : c < d := (add_lt_add_iff_left (diagonalExp b)).1 (Lower.trans_eq DJ)
    have DP : 0 < d := zero_le.trans_lt CD
    have JLim := grid_coeff_below_later_transfinite_diagonal_mode hR AA E W D Low Small Q PP.1 Grid
    have DLim : d < Δ := (add_lt_add_iff_left (diagonalExp b)).1
      (DJ.symm.trans_lt (JLim.trans_eq (postMixedExp_eq_diagonal_add b Δ)))
    have Div := post_grid_rank_seed_forces_local_divisor hR AA E K Q DJ DP (DLim.trans D)
      (Exps u List.mem_cons_self) Grid RP RT PT (TE.trans EL) Seed Bounds
      (Rank u List.mem_cons_self)
    have Step : c + (ω : O) ^ u.1 ≤ d :=
      aligned_room_next_index (opow_pos u.1 omega0_pos) (Prefix u List.mem_cons_self) Div CD
    cases w with
    | nil =>
      simpa only [wordValue, add_zero] using Step.trans_lt DLim
    | cons u' w' =>
      have NewStart : v + b * (diagonalExp b + (c + (ω : O) ^ u.1)) ≤ t := by
        have P1 : v + b * (diagonalExp b + (c + (ω : O) ^ u.1)) ≤ p := by
          rw [Grid, K, DJ]
          exact (add_le_add_iff_left v).2 (mul_le_mul_right ((add_le_add_iff_left _).2 Step) b)
        exact P1.trans PT
      have Desc' := List.pairwise_cons.1 Desc
      rw [wordValue, ← add_assoc]
      refine IH (List.cons_ne_nil _ _) Desc'.2 (fun q H => Rank q (List.mem_cons_of_mem _ H))
        (fun q H => Exps q (List.mem_cons_of_mem _ H)) ?_ NewStart Tail
      intro q H
      exact dvd_add (Prefix q (List.mem_cons_of_mem _ H)) (opow_dvd_opow ω (Desc'.1 q H))

theorem post_word_packet_normalizes {R : Rows} (hR : presents (· ≤ 2) false R)
    {w : List Tag} (W : ω ≤ wordValue w) (Desc : descendingWord w) (Rank : rankWord R w)
    {guard x t : O} {Z : Finset O} (Guard : wordValue w ≤ guard) (GA : guard + 1 < A)
    (TH : t < nativeChainIndex 1) (X : 0 < x) (H : PostWordPacket R w Z x t)
    (RankZ : SeedRank R Z (lhVal (guard + 1))) :
    ∃ b < t, guard < b ∧ b ≤ nativeChainIndex 1 ∧ IsEps b ∧
      postMixedIndex b (wordValue w) ≤ muVal R b := by
  obtain ⟨p, Carry, Read, RT, g, G, GB⟩ := H
  have ⟨y, z, s, d, q0, F, DP, PQ, _, _, _, _⟩ := Carry
  have PT : p ≤ t := word_read_start_le Read
  have DT : d ≤ t := (DP.trans PQ).le.trans PT
  obtain ⟨N⟩ := normalized_layer_fan hR TH X (show GridFan R x y z s 0 d from F) DT RT
  let b := N.a
  let k := N.shift
  let ξ := N.ξ
  let v := nuVal R b ξ
  let L := N.local_iso
  obtain ⟨BH, E, Cut⟩ := N.phase
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1, bi⟩ := admissible_epsilon E
  have XP : x < p := (post_fan_root_and_rows (n := 0) Carry).1
  have XT : x ≤ t := XP.le.trans PT
  have G' := seed_map_through_local_chart L G (fun u U => ⟨(GB u U).1.le, (GB u U).2⟩)
  have Pos (u) (U : u ∈ Z) : 0 < g u - k := zero_le.trans_lt
    ((L x (g u) le_rfl XT (GB u U).1.le (GB u U).2).1.2 (GB u U).1)
  have Up (u) (U : u ∈ Z) : g u - k ≤ t - k := L.le (GB u U).1.le (GB u U).2 le_rfl
  have D0 := RankZ _ G' Pos _ Up
  have Gbound : guard < b := by
    by_contra! Neg
    exact (lhVal_strictMono (Neg.trans_lt (lt_add_one guard)) GA).not_ge (D0.trans N.endpoint)
  obtain ⟨U1, _, _, Bounds1, Map1⟩ := post_fan_support (n := 0) Carry
  have Carry' : LaterGridCarry R v (p - k) := by
    rw [show v = x - k from N.start]
    exact Map1 (· - k) ⟨
      (fun q Pq r Pr J => (L q r (Bounds1 q Pq).1 ((Bounds1 q Pq).2.trans PT)
        (Bounds1 r Pr).1 ((Bounds1 r Pr).2.trans PT)).1.2 J),
      (fun q Pq r Pr J => (L q r (Bounds1 q Pq).1 ((Bounds1 q Pq).2.trans PT)
        (Bounds1 r Pr).1 ((Bounds1 r Pr).2.trans PT)).2.1.2 J),
      (fun q Pq r Pr J => (L q r (Bounds1 q Pq).1 ((Bounds1 q Pq).2.trans PT)
        (Bounds1 r Pr).1 ((Bounds1 r Pr).2.trans PT)).2.2.2 J)⟩
  obtain ⟨j0, J0, JP0⟩ := post_fan_grid_lower_bound hR AA E N.admitted (n := 0) Carry'
  have Low : diagonalPower b ≤ muVal R b := by
    by_contra! Small
    have Zbar := ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi N.admitted).1
      (post_fan_root_and_rows (n := 0) Carry').2.1).1
    have Jbound := grid_coeff_bound_up_to_diagonal hR AA E (omega0_le_of_opow_self E) le_rfl
      Cut Small N.admitted Zbar J0
    exact Jbound.not_ge (le_self_add.trans (le_self_add.trans JP0))
  refine ⟨b, N.base_lt, Gbound, BH, E, le_of_not_gt ?_⟩
  intro Small
  obtain ⟨U2, _, _, _, Bounds2, Map2⟩ := word_read_support XP.le Read
  have Read' : WordRead R v w (p - k) (t - k) := by
    rw [show v = x - k from N.start]
    exact Map2 (· - k) ⟨
      (fun q Pq r Pr J => (L q r (Bounds2 q Pq).1 (Bounds2 q Pq).2
        (Bounds2 r Pr).1 (Bounds2 r Pr).2).1.2 J),
      (fun q Pq r Pr J => (L q r (Bounds2 q Pq).1 (Bounds2 q Pq).2
        (Bounds2 r Pr).1 (Bounds2 r Pr).2).2.1.2 J),
      (fun q Pq r Pr J => (L q r (Bounds2 q Pq).1 (Bounds2 q Pq).2
        (Bounds2 r Pr).1 (Bounds2 r Pr).2).2.2.2 J)⟩
  have D := Guard.trans_lt Gbound
  have Base : v + b * (diagonalExp b + 0) ≤ p - k := by
    rw [J0, K, add_zero]
    exact (add_le_add_iff_left v).2
      (mul_le_mul_right (le_self_add.trans (le_self_add.trans JP0)) b)
  have Nonempty : w ≠ [] := by
    intro L0
    rw [L0, wordValue] at W
    exact omega0_pos.not_ge W
  have Exps (u) (U : u ∈ w) : u.1 < b :=
    ((Ordinal.right_le_opow u.1 one_lt_omega0).trans (tag_pow_le_word_value U)).trans_lt D
  have hLt : (0 : O) + wordValue w < wordValue w :=
    post_low_cap_word_bounds hR BH E W D Low Small N.admitted N.endpoint
      Nonempty Desc Rank Exps (c := 0) (fun _ _ => dvd_zero _) Base Read'
  rw [zero_add] at hLt
  exact (lt_irrefl (wordValue w)) hLt

/-! ### Section 3: Realization of Post-Diagonal Transfinite Word Packets -/

def postMixedPoint (R : Rows) (a ξ c β : O) : O :=
  nuVal R a ξ + cutGrid a (a + c) + lhVal β

def postMixedCrest (R : Rows) (a : O) (w : List Tag) : O :=
  postMixedPoint R a (postMixedIndex a (wordValue w)) (wordValue w) (lastRank w)

theorem lastRank_le_head {u : Tag} {w : List Tag} (D : descendingWord (u :: w)) :
    lastRank (u :: w) ≤ u.1 := by
  induction w generalizing u with
  | nil => exact le_rfl
  | cons t w IH =>
    have D' := List.pairwise_cons.1 D
    have htu : t.1 ≤ u.1 := D'.1 t List.mem_cons_self
    exact (IH D'.2).trans htu

theorem word_split_last_aligned {u : Tag} {w : List Tag} (D : descendingWord (u :: w)) :
    ∃ c, (ω : O) ^ lastRank (u :: w) ∣ c ∧ wordValue (u :: w) = c + (ω : O) ^ lastRank (u :: w) := by
  induction w generalizing u with
  | nil => exact ⟨0, dvd_zero _, by simp [wordValue, lastRank]⟩
  | cons t w IH =>
    have D' := List.pairwise_cons.1 D
    obtain ⟨c, Cd, Cv⟩ := IH D'.2
    have hle : lastRank (t :: w) ≤ u.1 := (lastRank_le_head D'.2).trans (D'.1 t List.mem_cons_self)
    refine ⟨(ω : O) ^ u.1 + c, dvd_add (opow_dvd_opow ω hle) Cd, ?_⟩
    rw [wordValue, lastRank, Cv, add_assoc]

theorem logend_wordValue_eq_lastRank {u : Tag} {w : List Tag} (D : descendingWord (u :: w)) :
    logend (wordValue (u :: w)) = lastRank (u :: w) := by
  obtain ⟨c, ⟨k, hk⟩, hval⟩ := word_split_last_aligned D
  have F0 : wordValue (u :: w) = (ω : O) ^ lastRank (u :: w) * (k + 1) := by
    rw [hval, hk, mul_add_one]
  exact logend_eq_of_last_power F0

theorem postMixedCrest_eq_logend {R : Rows} {a : O} {u : Tag} {w : List Tag}
    (D : descendingWord (u :: w)) :
    postMixedCrest R a (u :: w) =
      nuVal R a (postMixedIndex a (wordValue (u :: w))) +
        a * postMixedExp a (wordValue (u :: w)) + lhVal (logend (wordValue (u :: w))) := by
  rw [postMixedCrest, postMixedPoint, logend_wordValue_eq_lastRank D]
  rfl

theorem post_mixed_point_lt_later_grid {R : Rows} {a ξ c β d : O}
    (_aP : 0 < a) (P : lhVal β < a) (CD : c < d) :
    postMixedPoint R a ξ c β < nuVal R a ξ + cutGrid a (a + d) := by
  have C : cutExp a (a + c) + 1 ≤ cutExp a (a + d) :=
    add_one_le_of_lt ((add_lt_add_iff_left (a * ω)).2 ((add_lt_add_iff_left a).2 CD))
  unfold postMixedPoint
  apply lt_of_lt_of_le ((_ : _ < (nuVal R a ξ + cutGrid a (a + c)) + a)) _
  · exact (add_lt_add_iff_left _).2 P
  · rw [cutGrid, add_assoc, ← mul_add_one]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right C a)

theorem post_mixed_point_bar_and_reach {R : Rows} (hR : presents (· ≤ 2) false R)
    {a Δ c β : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (W : ω ≤ Δ) (B : Δ < a)
    (C : c + (ω : O) ^ β ≤ Δ) (Q : postMixedIndex a Δ ≤ muVal R a) :
    let q := postMixedIndex a Δ
    let p := nuVal R a q + cutGrid a (a + (c + (ω : O) ^ β))
    let e := postMixedPoint R a q (c + (ω : O) ^ β) β
    e ∈ blockJBar R a q ∧ R 1 p e ∧ (q < muVal R a → e < lhVal a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  let δ := c + (ω : O) ^ β
  let q := postMixedIndex a Δ
  let v := nuVal R a q
  let p := v + cutGrid a (a + δ)
  let g := p + kappaVal R β
  let e := postMixedPoint R a q δ β
  change e ∈ blockJBar R a q ∧ R 1 p e ∧ (q < muVal R a → e < lhVal a)
  have DA : δ < a := C.trans_lt B
  have EA : β < a := ((Ordinal.right_le_opow β one_lt_omega0).trans le_add_self).trans_lt DA
  have VX := nuVal_mem_nuSet hR a1 AA ai Q
  have va : a ≤ v := K.symm.trans_le VX.1.1
  have Rr := (lhVal_lt_kappaVal_of_lt hR EA AA).trans_eq K
  have pa : a ∣ p := dvd_add (K ▸ VX.2.1) (dvd_mul_right a (cutExp a (a + δ)))
  have GE : g ≤ e := (add_le_add_iff_left _).2 (kappaVal_le_lhVal hR (EA.trans AA))
  have PE : p ≤ e := le_self_add
  have RK : kappaVal R β < kappaVal R a := kappaVal_strictMono hR EA AA
  have scale : cutGrid a (a + δ) ≤ cutGrid a (a + Δ) :=
    mul_le_mul_right ((add_le_add_iff_left _).2 ((add_le_add_iff_left a).2 C)) a
  have Next : e < v + a * (postMixedExp a Δ + 1) := by
    have S : e < p + a := (add_lt_add_iff_left _).2 Rr
    have T : p + a = v + a * (cutExp a (a + δ) + 1) := by
      rw [show p = v + a * cutExp a (a + δ) from rfl, add_assoc, ← mul_add_one]
    exact (S.trans_eq T).trans_le ((add_le_add_iff_left _).2 (mul_le_mul_right
      (add_le_add_left ((add_le_add_iff_left _).2 ((add_le_add_iff_left a).2 C)) 1) a))
  have Nonterm (I : q < muVal R a) : e < nuVal R a (q + 1) := by
    have U := nuWidth_endpoint hR AA E I
    rw [post_mixed_nonterminal_width hR AA E W B I, K] at U
    exact Next.trans_eq U
  have Low : v ≤ e := le_self_add.trans PE
  have cLt : c < a := (lt_add_of_pos_right c (opow_pos β omega0_pos)).trans DA
  have Tail (P : 0 < β) := by
    have Eq : (a + c) + (ω : O) ^ β = a + δ := by rw [add_assoc]
    have H := principal_tail_after_wide_grid E P EA
      (Eq.trans_lt (added_subbase_lt_next E DA)) (post_transfinite_grid_wall_bound E c cLt)
    simpa only [Eq] using H
  have TerminalRel (I : q = muVal R a) : cutGrid a (a + δ) + β ≤ lowerChart R a v (lhVal a) := by
    have L := (post_mixed_terminal_bounds hR AA E W B I.symm).1
    change cutGrid a (a + Δ) ≤ lowerChart R a v (lhVal a) at L
    rcases eq_zero_or_pos β with Z | P
    · simpa only [Z, add_zero] using scale.trans L
    rcases C.lt_or_eq with U | U
    · have V : cutGrid a (a + δ) + β < cutGrid a (a + (δ + 1)) := by
        rw [cutGrid, cutGrid, ← add_assoc a δ 1, cutExp_succ a (a + δ), mul_add_one]
        exact (add_lt_add_iff_left _).2 EA
      exact V.le.trans ((mul_le_mul_right ((add_le_add_iff_left _).2
        ((add_le_add_iff_left a).2 (add_one_le_of_lt U))) a).trans L)
    · have DLim : IsSuccLimit Δ := by
        rw [← U]
        exact Ordinal.isSuccLimit_add _ (RnCarlsonRecurrence.isSuccLimit_omega0_opow P)
      obtain ⟨wall, w0, LB, _⟩ := terminal_limit_root_wall hR AA E
        (cutExp_limit a (Ordinal.isSuccLimit_add _ DLim)) I
      change wall = relativeWallIndex a (cutGrid a (a + Δ)) at w0
      change wall ≤ lowerChart R a v (lhVal a) at LB
      rw [← U, (Tail P).2.1] at w0
      exact w0.symm.trans_le LB
  have Terminal_g (I : q = muVal R a) : g ≤ lhVal a := by
    have LL := (chart_adjunction hR AA E VX.1.2).2 (TerminalRel I)
    rw [cutGrid, lift_mul_add EA, K] at LL
    exact LL
  have Ag : g ∈ blockJBar R a q := by
    unfold blockJBar
    rcases Q.lt_or_eq with I | I
    · rw [if_pos I]
      exact ⟨le_self_add.trans le_self_add, GE.trans_lt (Nonterm I)⟩
    · rw [if_neg I.not_lt]
      exact ⟨le_self_add.trans le_self_add, Terminal_g I⟩
  have Gr : R 1 g e := by
    rcases eq_zero_or_pos β with Z | HP
    · have Gh : g = p := by simp [g, Z, kappaVal_zero hR]
      have Eh : e = p := by simp [e, postMixedPoint, Z, lhVal_zero, p, v]
      rw [Gh, Eh]
      exact (laws hR).refl _
    obtain ⟨j, J⟩ := pa
    have X := (kappaVal_spec hR (EA.trans AA)).2.1.1
    change R 1 (p + kappaVal R β) (p + lhVal β)
    rw [J]
    simpa only [K] using (smallInterval_recurrence hR a1 AA ai j _ _
      (HP.trans_le (le_kappaVal hR (EA.trans AA))) (kappaVal_le_lhVal hR (EA.trans AA))
      (Rr.le.trans_eq K.symm)).1.2 X
  have Pg : R 1 p g := by
    rcases eq_zero_or_pos β with Z | HP
    · have Gh : g = p := by simp [g, Z, kappaVal_zero hR]
      rw [Gh]
      exact (laws hR).refl _
    have G' : v + kappaVal R a * cutExp a (a + δ) + kappaVal R β ∈ blockJBar R a q := by
      rw [K]; exact Ag
    have T := (native_grid_to_residual hR AA E Q (i := cutExp a (a + δ))
      (zero_le.trans_lt (lt_add_of_pos_right (a * ω) (a1.pos.trans_le le_self_add))) RK G').1.2
    rw [kIndex_kappaVal hR (EA.trans AA)] at T
    change R 1 (v + a * cutExp a (a + δ)) (v + a * cutExp a (a + δ) + kappaVal R β)
    simpa only [K] using T (Tail HP).2.2.1
  refine ⟨?_, (laws hR).trans Pg Gr, fun I => (Nonterm I).trans_le
    (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt I)).1.2⟩
  unfold blockJBar
  rcases Q.lt_or_eq with I | I
  · rw [if_pos I]
    exact ⟨Low, Nonterm I⟩
  · rw [if_neg I.not_lt]
    have R0 := (kappaVal_spec hR AA).2.1.1
    rw [K] at R0
    have T := (laws hR).between R0 (va.trans (le_self_add.trans le_self_add)) (Terminal_g I)
    exact ⟨Low, (kappaVal_spec hR AA).2.1.2 (K.symm ▸ (laws hR).trans T Gr)⟩

theorem later_grid_carry_of_mem_bar {R : Rows} (hR : presents (· ≤ 2) false R)
    {a q : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (Q : q ≤ muVal R a)
    (Bar0 : nuVal R a q + a * (diagonalExp a + 1) ∈ blockJBar R a q) :
    LaterGridCarry R (nuVal R a q) (nuVal R a q + a * (diagonalExp a + 1)) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have ap := a1.pos
  let e := diagonalExp a
  let v := nuVal R a q
  let p := v + a * e
  let t0 := v + a * (e + 1)
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have P : p < t0 := (add_lt_add_iff_left _).2 ((isNormal_mul_right ap).strictMono (lt_add_one e))
  have Jp : v + kappaVal R a * (e + 1) + kappaVal R 0 ∈ blockJBar R a q := by
    rw [K, kappaVal_zero hR, add_zero]; exact Bar0
  have EP : 0 < e := zero_le.trans_lt (lt_add_of_pos_right _ ap)
  have Raw := (native_grid_to_residual hR AA E Q EP (by rw [kappaVal_zero hR]; exact
    (native_kappa_gt_one hR AA E).pos) Jp).1.2
  rw [kIndex_kappaVal hR AA.pos, kappaVal_zero hR, add_zero, add_zero] at Raw
  have RP : R 1 p t0 := by
    change R 1 (v + a * e) (v + a * (e + 1))
    simpa only [K] using Raw (raw_diagonal_adjacent_grid E).2.2.1
  let y := v + a * (a * ω)
  let z := v + a * (a * ω + 1)
  let s := z + 1
  let d := v + a * (a * ω + 2)
  have vy : v < y := lt_add_of_pos_right _ (mul_pos ap (mul_pos ap omega0_pos))
  have yz : y < z := (add_lt_add_iff_left v).2 ((isNormal_mul_right ap).strictMono (lt_add_one _))
  have zs : z < s := lt_add_one _
  have sd : s < d := by
    have J : z + a = d := by
      change v + a * (a * ω + 1) + a = v + a * (a * ω + 2)
      rw [add_assoc, ← mul_add_one, add_assoc (a * ω), one_add_one_eq_two]
    exact ((add_lt_add_iff_left z).2 a1).trans_eq J
  have da : d < p := (add_lt_add_iff_left v).2 ((isNormal_mul_right ap).strictMono
    ((add_lt_add_iff_left (a * ω)).2 ((by simpa only [Nat.cast_two] using natCast_lt_omega0 2 : (2 : O) < ω).trans_le
      (omega0_le_of_opow_self E))))
  have R2 (i : O) (L : v + a * i ≤ t0) : R 2 v (v + a * i) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds Bar0 le_self_add L, K.symm ▸ dvd_add (show a ∣ v from K ▸ V.2.1) (dvd_mul_right a i)⟩
  have RS : R 1 y s := by
    have SB := bar_bounds Bar0 (vy.trans (yz.trans zs)).le (sd.le.trans (da.le.trans P.le))
    have SS : v + kappaVal R a * (a * ω + 1) + 1 ∈ blockJBar R a q := by rwa [K]
    have T := (native_grid_to_residual hR AA E Q (i := a * ω) (mul_pos ap omega0_pos)
      (native_kappa_gt_one hR AA E) SS).1.2
    obtain ⟨_, W0, _⟩ := relative_first_cycle_limit_exact_lh E
    simp only [relative_first_cycle_limit_ordinal E] at W0
    rw [show kIndex (1 : O) = 1 from by simpa using kIndex_nat 1, mul_add_one] at T
    simpa only [K] using T W0.1
  have RT := bar_rowone hR a1 AA ai Q Bar0
  exact ⟨y, z, s, d, p, ⟨vy, yz, zs, sd,
    R2 _ (yz.le.trans (zs.le.trans (sd.le.trans (da.le.trans P.le)))),
    R2 _ (zs.le.trans (sd.le.trans (da.le.trans P.le))),
    R2 _ (da.le.trans P.le), RS⟩,
    da, P, R2 _ P.le, R2 _ le_rfl, RP, RT⟩

theorem actual_post_word_read {R : Rows} (hR : presents (· ≤ 2) false R)
    {a Δ : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (W : ω ≤ Δ) (B : Δ < a)
    (Q : postMixedIndex a Δ ≤ muVal R a)
    {u : Tag} {w : List Tag} {c s : O} (C : c + wordValue (u :: w) = Δ)
    (S : s < nuVal R a (postMixedIndex a Δ) + cutGrid a (a + (c + (ω : O) ^ u.1)))
    (Seeds : ∀ t ∈ u :: w, ∀ y ∈ t.2, 0 < y ∧ y ≤ lhVal t.1) :
    WordRead R (nuVal R a (postMixedIndex a Δ)) (u :: w) s
      (postMixedPoint R a (postMixedIndex a Δ) Δ (lastRank (u :: w))) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  let q := postMixedIndex a Δ
  let v := nuVal R a q
  have VV := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Vd : a ∣ v := K ▸ VV
  induction w generalizing u c s with
  | nil =>
    have F : c + (ω : O) ^ u.1 = Δ := by simpa only [wordValue, add_zero] using C
    have T := post_mixed_point_bar_and_reach hR AH E W B F.le Q
    let p := v + cutGrid a (a + (c + (ω : O) ^ u.1))
    let t := postMixedPoint R a q (c + (ω : O) ^ u.1) u.1
    have Pt : p ≤ t := le_self_add
    have Prev : v ≤ p := le_self_add
    have d : a ∣ p := dvd_add Vd (dvd_mul_right a _)
    have H : lhVal u.1 < a := (lhVal_lt_kappaVal_of_lt hR
      (((Ordinal.right_le_opow u.1 one_lt_omega0).trans le_add_self).trans_lt (F.trans_lt B)) AA).trans_eq K
    change WordRead R v [u] s (postMixedPoint R a q Δ u.1)
    rw [← F]
    refine ⟨p, t, S, Pt, le_rfl, (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds T.1 Prev Pt, K.symm ▸ d⟩, T.2.1, ⟨(p + ·), ?_, ?_⟩, le_rfl⟩
    · exact shift_positive_seed_at_grid hR AA E K d
        (fun y U => ⟨(Seeds u (by simp) y U).1, (Seeds u (by simp) y U).2.trans_lt H⟩)
    · intro y U
      exact ⟨lt_add_of_pos_right _ (Seeds u (by simp) y U).1,
        (add_le_add_iff_left _).2 (Seeds u (by simp) y U).2⟩
  | cons t w IH =>
    let c' := c + (ω : O) ^ u.1
    have F : c' + wordValue (t :: w) = Δ := by simpa only [c', wordValue, add_assoc] using C
    have Fp : c' < Δ := (lt_add_of_pos_right _ (word_value_nonzero (List.cons_ne_nil _ _))).trans_eq F
    have Cu : u.1 < a := ((Ordinal.right_le_opow u.1 one_lt_omega0).trans le_add_self).trans_lt (Fp.trans B)
    let p := v + cutGrid a (a + c')
    let e := postMixedPoint R a q c' u.1
    have H : lhVal u.1 < a := (lhVal_lt_kappaVal_of_lt hR Cu AA).trans_eq K
    have Pt : p ≤ e := le_self_add
    have Pv : v ≤ p := le_self_add
    have T := post_mixed_point_bar_and_reach hR AH E W B Fp.le Q
    have d : a ∣ p := dvd_add Vd (dvd_mul_right a _)
    have Gap := post_mixed_point_lt_later_grid (R := R) (ξ := q) a1.pos H
      (lt_add_of_pos_right c' (opow_pos t.1 omega0_pos))
    have J := IH F Gap (fun z Z => Seeds z (List.mem_cons_of_mem _ Z))
    change WordRead R v (u :: t :: w) s (postMixedPoint R a q Δ (lastRank (t :: w)))
    refine ⟨p, e, S, Pt, Gap.le.trans ?_, (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds T.1 Pv Pt, K.symm ▸ d⟩, T.2.1, ⟨(p + ·), ?_, ?_⟩, J⟩
    · have QQ : c' + (ω : O) ^ t.1 ≤ Δ := by rw [← F, wordValue, ← add_assoc]; exact le_self_add
      have G' : cutGrid a (a + (c' + (ω : O) ^ t.1)) ≤ cutGrid a (a + Δ) :=
        mul_le_mul_right ((add_le_add_iff_left _).2 ((add_le_add_iff_left a).2 QQ)) a
      exact ((add_le_add_iff_left _).2 G').trans le_self_add
    · exact shift_positive_seed_at_grid hR AA E K d
        (fun y U => ⟨(Seeds u (by simp) y U).1, (Seeds u (by simp) y U).2.trans_lt H⟩)
    · intro y U
      exact ⟨lt_add_of_pos_right _ (Seeds u (by simp) y U).1,
        (add_le_add_iff_left _).2 (Seeds u (by simp) y U).2⟩

theorem actual_post_word_packet {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    {u : Tag} {w : List Tag} (UP : 0 < u.1)
    (B : wordValue (u :: w) < a) (Q : postMixedIndex a (wordValue (u :: w)) ≤ muVal R a)
    (Seeds : ∀ t ∈ u :: w, ∀ y ∈ t.2, 0 < y ∧ y ≤ lhVal t.1)
    (Z : Finset O) (ZB : ∀ z ∈ Z, 0 < z ∧ z < a) :
    (∃ x, 0 < x ∧ PostWordPacket R (u :: w) Z x (postMixedCrest R a (u :: w))) ∧
      postMixedCrest R a (u :: w) ≤ lhVal a ∧
      (postMixedIndex a (wordValue (u :: w)) < muVal R a → postMixedCrest R a (u :: w) < lhVal a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have ap := a1.pos
  let Δ := wordValue (u :: w)
  let q := postMixedIndex a Δ
  let v := nuVal R a q
  let e := postMixedCrest R a (u :: w)
  have VX := nuVal_mem_nuSet hR a1 AA ai Q
  have vp : 0 < v := ap.trans_le (K.symm.trans_le VX.1.1)
  have W := word_at_least_omega (w := w) UP
  obtain ⟨c, C⟩ := word_split_last (u := u) (w := w)
  have T := post_mixed_point_bar_and_reach hR AH E W B C.symm.le Q
  rw [← C] at T
  have EB : e ∈ blockJBar R a q := T.1
  have EL := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨q, Q, EB⟩).2
  let t0 := v + a * (diagonalExp a + 1)
  have t0_lt_first : t0 < v + cutGrid a (a + (0 + (ω : O) ^ u.1)) := by
    rw [zero_add, cutGrid, ← postMixedExp, postMixedExp_eq_diagonal_add]
    exact (add_lt_add_iff_left v).2 ((isNormal_mul_right ap).strictMono
      ((add_lt_add_iff_left (diagonalExp a)).2
        (one_lt_omega0.trans_le (by
          simpa only [opow_one] using (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 UP)))))
  have t0_le_e : t0 ≤ e := by
    have h1 : diagonalExp a + 1 ≤ postMixedExp a Δ := by
      rw [postMixedExp_eq_diagonal_add]
      exact (add_le_add_iff_left _).2 (one_lt_omega0.le.trans W)
    exact ((add_le_add_iff_left v).2 (mul_le_mul_right h1 a)).trans le_self_add
  have Bar0 : t0 ∈ blockJBar R a q := bar_bounds EB le_self_add t0_le_e
  have Carry := later_grid_carry_of_mem_bar hR AH E Q Bar0
  have CP : (0 : O) + wordValue (u :: w) = Δ := zero_add _
  have Read := actual_post_word_read hR AH E W B Q CP t0_lt_first Seeds
  have RT := bar_rowone hR a1 AA ai Q EB
  refine ⟨⟨v, vp, t0, Carry, Read, RT, (v + ·),
    shift_positive_seed_at_grid hR AA E K (K ▸ VX.2.1) ZB, ?_⟩, EL, T.2.2⟩
  intro z P
  have V0 : a ≤ cutGrid a (a + Δ) := by
    simpa only [cutGrid, cutExp, mul_one] using mul_le_mul_right
      (one_le_iff_pos.2 (zero_le.trans_lt (lt_add_of_pos_right (a * ω)
        (ap.trans_le le_self_add)))) a
  exact ⟨lt_add_of_pos_right _ (ZB z P).1,
    ((add_le_add_iff_left _).2 ((ZB z P).2.le.trans V0)).trans le_self_add⟩

/-! ### Section 4: Exact Post-Diagonal Transfinite First Hosts, Cofinal Donors, and Strict Monotonicity -/

def PostTransfiniteHost (R : Rows) (δ a : O) : Prop :=
  δ < a ∧ a ≤ nativeChainIndex 1 ∧ IsEps a ∧ postMixedIndex a δ ≤ muVal R a

theorem post_transfinite_excess_has_cofinal_donors {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} {u : Tag} {w : List Tag} (UP : 0 < u.1) (Desc : descendingWord (u :: w))
    (Rank : rankWord R (u :: w)) (Seeds : SeedsWithin (u :: w))
    (Host : PostTransfiniteHost R (wordValue (u :: w)) a)
    (M : postMixedCrest R a (u :: w) < lhVal a) :
    ∀ z < a, ∃ b, z < b ∧ b < a ∧ PostTransfiniteHost R (wordValue (u :: w)) b := by
  intro z Z
  obtain ⟨B, AH, E, Q⟩ := Host
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  let g := max (wordValue (u :: w)) z
  have gl : g < a := max_lt B Z
  have g1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt gl
  have Lh := (lhVal_lt_kappaVal_of_lt hR g1 AA).trans_eq K
  obtain ⟨V, VB, VR⟩ := canonical_positive_seed_rank hR (lhVal_mem (g1.trans AA)) Lh
  have P := (actual_post_word_packet hR AH E UP B Q Seeds V VB).1
  have R0 := (kappaVal_spec hR AA).2.1.1
  rw [K] at R0
  obtain ⟨t, TA, x, X, Packet⟩ := reflect_post_word_packet hR R0 M P
  obtain ⟨b, BT, GB, BH, BE, QB⟩ := post_word_packet_normalizes hR (word_at_least_omega UP) Desc Rank
    (le_max_left (wordValue (u :: w)) z) (g1.trans AA) (TA.trans_le AH) X Packet VR
  exact ⟨b, (le_max_right _ z).trans_lt GB, BT.trans TA, (le_max_left _ z).trans_lt GB, BH, BE, QB⟩

theorem exact_post_transfinite_host_above_floor {R : Rows} (hR : presents (· ≤ 2) false R)
    {a z : O} {u : Tag} {w : List Tag} (UP : 0 < u.1) (Desc : descendingWord (u :: w))
    (Rank : rankWord R (u :: w)) (Seeds : SeedsWithin (u :: w))
    (L : IsLeast {b : O | z < b ∧ PostTransfiniteHost R (wordValue (u :: w)) b} a) :
    muVal R a = postMixedIndex a (wordValue (u :: w)) ∧
      lhVal a = postMixedCrest R a (u :: w) := by
  obtain ⟨ZA, B, AH, E, Q⟩ := L.1
  obtain ⟨_, EL, Strict⟩ := actual_post_word_packet hR AH E UP B Q Seeds ∅ (by simp)
  have No : ¬ postMixedCrest R a (u :: w) < lhVal a := by
    intro Bad
    obtain ⟨b, ZB, BA, Host⟩ :=
      post_transfinite_excess_has_cofinal_donors hR UP Desc Rank Seeds ⟨B, AH, E, Q⟩ Bad z ZA
    exact BA.not_ge (L.2 ⟨ZB, Host⟩)
  exact ⟨(le_of_not_gt (fun J => No (Strict J))).antisymm Q, (le_of_not_gt No).antisymm EL⟩

theorem post_transfinite_first_host_above_any_floor_exists {R : Rows} (hR : presents (· ≤ 2) false R)
    {z : O} {u : Tag} {w : List Tag} (UP : 0 < u.1) (Desc : descendingWord (u :: w))
    (Rank : rankWord R (u :: w)) (Seeds : SeedsWithin (u :: w))
    (WH : wordValue (u :: w) < nativeChainIndex 1) (ZH : z < nativeChainIndex 1) :
    ∃ a, IsLeast {b : O | z < b ∧ PostTransfiniteHost R (wordValue (u :: w)) b} a ∧
      a < nativeChainIndex 1 ∧ muVal R a = postMixedIndex a (wordValue (u :: w)) ∧
      lhVal a = postMixedCrest R a (u :: w) := by
  let H := nativeChainIndex 1
  obtain ⟨_, E, M⟩ := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1
  have Q : postMixedIndex H (wordValue (u :: w)) < nextEps H :=
    ((isNormal_opow one_lt_omega0).strictMono
      (wide_cut_exp_lt_next E (added_subbase_lt_next E WH))).trans_eq (nextEps_isEps H)
  let S := {a : O | z < a ∧ PostTransfiniteHost R (wordValue (u :: w)) a}
  have Hs : H ∈ S := ⟨ZH, WH, le_rfl, E, Q.le.trans M⟩
  let a := sInf S
  have L : IsLeast S a := isLeast_csInf ⟨H, Hs⟩
  obtain ⟨U, V⟩ := exact_post_transfinite_host_above_floor hR UP Desc Rank Seeds L
  refine ⟨a, L, (L.2 Hs).lt_of_ne ?_, U, V⟩
  intro Eq
  rw [Eq] at U
  exact U.not_gt (Q.trans_le M)

/-- Ordinal-level exact first host and exact terminal wall for every transfinite post-diagonal
mode `ω ≤ δ < nativeChainIndex 1` above any floor `z < nativeChainIndex 1`. -/
theorem post_transfinite_first_host_exact_by_ordinal {R : Rows} (hR : presents (· ≤ 2) false R)
    {δ z : O} (W : ω ≤ δ) (DH : δ < nativeChainIndex 1) (ZH : z < nativeChainIndex 1) :
    ∃ a, IsLeast {b : O | z < b ∧ PostTransfiniteHost R δ b} a ∧
      a < nativeChainIndex 1 ∧
      muVal R a = postMixedIndex a δ ∧
      lhVal a = nuVal R a (postMixedIndex a δ) + a * postMixedExp a δ + lhVal (logend δ) := by
  obtain ⟨u, w, UP, V, Desc, Rank, Seeds⟩ :=
    canonical_marked_word hR W (DH.trans (nativeChainIndex_lt_A 1))
  obtain ⟨a, L, AH, M, Wall⟩ :=
    post_transfinite_first_host_above_any_floor_exists hR UP Desc Rank Seeds (V.symm ▸ DH) ZH
  rw [postMixedCrest_eq_logend Desc, V] at Wall
  rw [V] at L M
  exact ⟨a, L, AH, M, Wall⟩

/-- Exactness at the global (zero-floor) first host of any transfinite post-diagonal mode
`ω ≤ δ < nativeChainIndex 1`. -/
theorem post_transfinite_global_first_host_exact {R : Rows} (hR : presents (· ≤ 2) false R)
    {δ : O} (W : ω ≤ δ) (DH : δ < nativeChainIndex 1) :
    ∃ a, IsLeast {b : O | PostTransfiniteHost R δ b} a ∧
      a < nativeChainIndex 1 ∧
      muVal R a = postMixedIndex a δ ∧
      lhVal a = nuVal R a (postMixedIndex a δ) + a * postMixedExp a δ + lhVal (logend δ) := by
  have Z0 : (0 : O) < nativeChainIndex 1 :=
    omega0_pos.trans (W.trans_lt DH)
  obtain ⟨a, L, AH, M, Wall⟩ := post_transfinite_first_host_exact_by_ordinal hR W DH Z0
  have EqSet : {b : O | (0 : O) < b ∧ PostTransfiniteHost R δ b} =
      {b : O | PostTransfiniteHost R δ b} := by
    ext b
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨(omega0_pos.trans_le W).trans h.1, h⟩
  rw [EqSet] at L
  exact ⟨a, L, AH, M, Wall⟩

/-- Strict monotonicity of first hosts in the post-diagonal transfinite mode `δ`:
if `ω ≤ δ₁ < δ₂ < nativeChainIndex 1` and `a₁, a₂` are the least hosts of `δ₁, δ₂` above
the same floor `z < nativeChainIndex 1`, then `a₁ < a₂`. -/
theorem post_transfinite_first_hosts_strictMono {R : Rows} (hR : presents (· ≤ 2) false R)
    {δ₁ δ₂ z a₁ a₂ : O} (W₁ : ω ≤ δ₁) (D12 : δ₁ < δ₂) (D2H : δ₂ < nativeChainIndex 1)
    (L₁ : IsLeast {b : O | z < b ∧ PostTransfiniteHost R δ₁ b} a₁)
    (L₂ : IsLeast {b : O | z < b ∧ PostTransfiniteHost R δ₂ b} a₂) :
    a₁ < a₂ := by
  obtain ⟨u₁, w₁, UP₁, V₁, Desc₁, Rank₁, Seeds₁⟩ :=
    canonical_marked_word hR W₁ ((D12.trans D2H).trans (nativeChainIndex_lt_A 1))
  have M₁ : muVal R a₁ = postMixedIndex a₁ δ₁ :=
    (exact_post_transfinite_host_above_floor hR UP₁ Desc₁ Rank₁ Seeds₁ (V₁.symm ▸ L₁)).1.trans
      (by rw [V₁])
  have Le : a₁ ≤ a₂ := by
    apply L₁.2
    obtain ⟨Za₂, D2a₂, AH₂, E₂, Q₂⟩ := L₂.1
    refine ⟨Za₂, D12.trans D2a₂, AH₂, E₂, ?_⟩
    have hle : postMixedIndex a₂ δ₁ ≤ postMixedIndex a₂ δ₂ := by
      rw [postMixedIndex, postMixedIndex, postMixedExp_eq_diagonal_add, postMixedExp_eq_diagonal_add]
      exact (isNormal_opow one_lt_omega0).monotone ((add_le_add_iff_left _).2 D12.le)
    exact hle.trans Q₂
  refine Le.lt_of_ne ?_
  intro hEq
  have Q₂' : postMixedIndex a₁ δ₂ ≤ muVal R a₁ := hEq ▸ L₂.1.2.2.2.2
  rw [M₁] at Q₂'
  have hlt : postMixedIndex a₁ δ₁ < postMixedIndex a₁ δ₂ := by
    rw [postMixedIndex, postMixedIndex, postMixedExp_eq_diagonal_add, postMixedExp_eq_diagonal_add]
    exact (isNormal_opow one_lt_omega0).strictMono ((add_lt_add_iff_left _).2 D12)
  exact hlt.not_ge Q₂'

/-! ### Section 5: Unconditional Exact-Wall Dichotomies at `φ(ω + 1, ω, 0)` and `φ(ω + 1, ω + (n + 1), 0)` -/

/-- **Unconditional Exact-Host and Exact-Wall Dichotomy at `δ = ω` (`φ(ω + 1, ω, 0)`):**
upgrades `WilkenBridgePostDiagonalTransfiniteWalls.first_post_omega_native_repaired_dichotomy`
by discharging the conditional `muVal R a = postMixedIndex a ω` hypothesis and proving
exact wall equality `lhVal a = (trackingPair [] a).total` when `a = postTransfiniteLandmark ω`. -/
theorem first_post_omega_exact_dichotomy {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∃ a, IsLeast {b : O | b ≤ nativeChainIndex 1 ∧ IsEps b ∧ postMixedIndex b ω ≤ muVal R b} a ∧
      secOmegaSuccZero < a ∧
      a ≤ postTransfiniteLandmark ω ∧
      muVal R a = postMixedIndex a ω ∧
      lhVal a = nuVal R a (postMixedIndex a ω) + a * postMixedExp a ω + 1 ∧
      (a < postTransfiniteLandmark ω →
        muBase 1 a < muVal R a ∧
        (trackingPair [] a).total + a ≤ lhVal a ∧
        (trackingPair [] a).total < lhVal a) ∧
      (a = postTransfiniteLandmark ω →
        kappaVal R a = fixedOps.kappa [] a ∧
        muVal R a = muBase 1 a ∧
        (∀ j ≤ muBase 1 a, nuVal R a j = fixedOps.nu [a] j) ∧
        lhVal a = (trackingPair [] a).total) := by
  obtain ⟨a, hL, hGtDiag, hLe, _, hLtBranch, _⟩ :=
    first_post_omega_native_repaired_dichotomy hR
  have hωH : (ω : O) < nativeChainIndex 1 :=
    omega0_lt_of_eps (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1.2.1
  obtain ⟨a', hL', _, hMu', hWall'⟩ :=
    post_transfinite_global_first_host_exact hR le_rfl hωH
  have hSameSet : {b : O | PostTransfiniteHost R ω b} =
      {b : O | b ≤ nativeChainIndex 1 ∧ IsEps b ∧ postMixedIndex b ω ≤ muVal R b} := by
    ext b
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨omega0_lt_of_eps h.2.1, h⟩
  rw [hSameSet] at hL'
  have haEq : a = a' := hL.unique hL'
  have hLogω : logend (ω : O) = 1 := by
    have F0 : (ω : O) = (ω : O) ^ (1 : O) * ((0 : O) + 1) := by simp
    exact logend_eq_of_last_power F0
  have hMu : muVal R a = postMixedIndex a ω := haEq ▸ hMu'
  have hWall : lhVal a = nuVal R a (postMixedIndex a ω) + a * postMixedExp a ω + 1 := by
    have hW := haEq ▸ hWall'
    rw [hLogω, lhVal_one] at hW
    exact hW
  refine ⟨a, hL, hGtDiag, hLe, hMu, hWall, hLtBranch, ?_⟩
  intro hEq
  obtain ⟨hKw, _, hMUw, _, _, hNuw, hWallw, _, _, _, _, _, _⟩ :=
    post_omega_native_repaired_bridge hR
  rw [hEq] at hMu hWall ⊢
  exact ⟨hKw, hMu.trans hMUw.symm, hNuw, hWall.trans hWallw.symm⟩

/-- **Unconditional Exact-Host and Exact-Wall Dichotomy at Every Post-`ω` Finite Successor
`δ = ω + (n + 1)` (`φ(ω + 1, ω + (n + 1), 0)`):**
for every `n : ℕ`, the least epsilon `a ≤ nativeChainIndex 1` with `postMixedIndex a δ ≤ muVal R a`
satisfies `muVal R a = postMixedIndex a δ` and `lhVal a = nuVal R a (postMixedIndex a δ) + a * postMixedExp a δ`
unconditionally, with `secOmegaSuccZero < a ≤ postTransfiniteLandmark δ`; if `a < postTransfiniteLandmark δ`,
native `mu` strictly exceeds `muBase 1 a` and `lhVal a` exceeds `(trackingPair [] a).total` by at least
a full `a`-cell; if `a = postTransfiniteLandmark δ`, `kappa`, `mu`, `nu`, and the full wall
`lhVal a = (trackingPair [] a).total` all agree unconditionally. -/
theorem first_post_omega_succ_exact_dichotomy {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let δ : O := ω + ((n + 1 : ℕ) : O)
    let w : O := postTransfiniteLandmark δ
    ∃ a, IsLeast {b : O | b ≤ nativeChainIndex 1 ∧ IsEps b ∧ postMixedIndex b δ ≤ muVal R b} a ∧
      secOmegaSuccZero < a ∧
      a ≤ w ∧
      muVal R a = postMixedIndex a δ ∧
      lhVal a = nuVal R a (postMixedIndex a δ) + a * postMixedExp a δ ∧
      (a < w →
        muBase 1 a < muVal R a ∧
        (trackingPair [] a).total + a ≤ lhVal a ∧
        (trackingPair [] a).total < lhVal a) ∧
      (a = w →
        kappaVal R a = fixedOps.kappa [] a ∧
        muVal R a = muBase 1 a ∧
        (∀ j ≤ muBase 1 a, nuVal R a j = fixedOps.nu [a] j) ∧
        lhVal a = (trackingPair [] a).total) := by
  intro δ w
  have hEw : IsEps w := postTransfiniteLandmark_eps δ
  have hωle : ω ≤ δ := le_self_add
  have hδltw : δ < w :=
    (principal_of_eps hEw) (omega0_lt_of_eps hEw)
      ((natCast_lt_omega0 (n + 1)).trans (omega0_lt_of_eps hEw))
  have hδsvo : δ < smallVeblenOrdinal := by
    have hE0 : IsEps (postLandmark 0) := secOmegaSucc_eps 0
    have hlt0 : δ < postLandmark 0 :=
      (principal_of_eps hE0) (omega0_lt_of_eps hE0)
        ((natCast_lt_omega0 (n + 1)).trans (omega0_lt_of_eps hE0))
    have h0svo : (0 : O) < smallVeblenOrdinal :=
      (by simpa only [Nat.cast_zero] using natCast_lt_omega0 0 : (0 : O) < ω).trans omega_lt_svo
    exact hlt0.trans (secOmegaSucc_lt_svo h0svo)
  have hBw : w < towerID 1 := postTransfiniteLandmark_lt_towerID_one hδsvo
  have hNH : w < nativeChainIndex 1 := postTransfiniteLandmark_lt_nativeChainIndex_one hδsvo
  have hδH : δ < nativeChainIndex 1 := hδltw.trans hNH
  obtain ⟨a, hL', _, hMu, hWall0⟩ :=
    post_transfinite_global_first_host_exact hR hωle hδH
  have hSameSet : {b : O | PostTransfiniteHost R δ b} =
      {b : O | b ≤ nativeChainIndex 1 ∧ IsEps b ∧ postMixedIndex b δ ≤ muVal R b} := by
    ext b
    constructor
    · exact fun h => h.2
    · intro h
      have hδltb : δ < b :=
        (principal_of_eps h.2.1) (omega0_lt_of_eps h.2.1)
          ((natCast_lt_omega0 (n + 1)).trans (omega0_lt_of_eps h.2.1))
      exact ⟨hδltb, h⟩
  rw [hSameSet] at hL'
  obtain ⟨hKw, _, hMUw, hMuLew, _, hNuw, hWallw, _, _, _, _, _, _⟩ :=
    post_omega_succ_native_repaired_bridge hR n
  have hwMem : w ∈ {b : O | b ≤ nativeChainIndex 1 ∧ IsEps b ∧ postMixedIndex b δ ≤ muVal R b} :=
    ⟨hNH.le, hEw, hMUw.symm.trans_le hMuLew⟩
  have hLe : a ≤ w := hL'.2 hwMem
  have hGtDiag : secOmegaSuccZero < a := by
    have hP1 : postPower a 1 ≤ postMixedIndex a δ := by
      rw [postPower, postMixedIndex, postExp, postMixedExp_eq_diagonal_add, add_assoc]
      apply (isNormal_opow one_lt_omega0).monotone
      exact (add_le_add_iff_left _).2
        (by rw [Nat.cast_one, show (1 : O) + 1 = ((2 : ℕ) : O) by exact_mod_cast rfl]
            exact (natCast_lt_omega0 2).le.trans hωle)
    exact positive_post_mode_cannot_occur_at_or_before_diagonal hR (by decide : 0 < 1)
      hL'.1.1 hL'.1.2.1 (hP1.trans hL'.1.2.2)
  have hLogδ : logend δ = 0 := by
    dsimp only [δ]
    rw [Nat.cast_succ, ← add_assoc]
    exact DotWilkenBridgeFiniteBranchWallsArithmetic.finite_logend_add_one _
  have hWall : lhVal a = nuVal R a (postMixedIndex a δ) + a * postMixedExp a δ := by
    rw [hLogδ, lhVal_zero, add_zero] at hWall0
    exact hWall0
  have hLtBHO : a < towerID 1 := hLe.trans_lt hBw
  obtain ⟨_, _, _, _, _, _, _, _, hStrictIff, hStrictLt⟩ :=
    all_eps_below_BHO_wall_grid_dichotomy hR hLtBHO hL'.1.2.1
  refine ⟨a, hL', hGtDiag, hLe, hMu, hWall, ?_, ?_⟩
  · intro hLt
    have hδlta : δ < a :=
      (principal_of_eps hL'.1.2.1) (omega0_lt_of_eps hL'.1.2.1)
        ((natCast_lt_omega0 (n + 1)).trans (omega0_lt_of_eps hL'.1.2.1))
    have hMuGt : muBase 1 a < muVal R a :=
      (repaired_post_transfinite_cap_strictly_smaller_before_landmark hωle hδltw
        (postTransfiniteLandmark_lt_svo hδsvo) hL'.1.2.1 hδlta hLt).trans_le hL'.1.2.2
    exact ⟨hMuGt, hStrictIff.1 hMuGt, hStrictLt hMuGt⟩
  · intro hEq
    rw [hEq] at hMu hWall ⊢
    exact ⟨hKw, hMu.trans hMUw.symm, hNuw, hWall.trans hWallw.symm⟩

end
end LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts

#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts.grid_coeff_below_later_transfinite_diagonal_mode
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts.post_grid_rank_seed_forces_local_divisor
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts.reflect_post_word_packet
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts.post_low_cap_word_bounds
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts.post_word_packet_normalizes
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts.post_mixed_point_bar_and_reach
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts.actual_post_word_packet
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts.post_transfinite_excess_has_cofinal_donors
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts.exact_post_transfinite_host_above_floor
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts.post_transfinite_first_host_above_any_floor_exists
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts.post_transfinite_first_host_exact_by_ordinal
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts.post_transfinite_global_first_host_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts.post_transfinite_first_hosts_strictMono
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts.first_post_omega_exact_dichotomy
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteHosts.first_post_omega_succ_exact_dichotomy
