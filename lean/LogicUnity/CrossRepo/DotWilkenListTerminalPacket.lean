import LogicUnity.CrossRepo.DotWilkenListTerminalTransfer
import LogicUnity.CrossRepo.DotWilkenLeadingInnerBadge
import LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakNormalize
import LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed

/-!
# Uniform signed terminal packet, reflection, and two-way successor recurrence for arbitrary finite lists

Completes the uniform finite-arity terminal engine after `DotWilkenListTerminalTransfer`:
1. Finite (`InnerFan`) and infinite (`MarkRead`, `ω ≤ δ`) suffix witnesses `ListSuffix`
   for arbitrary nonempty decreasing polynomial lists `w = v :: l` (`2 ≤ v.degree`).
2. Uniform `ListMarker` and `all_list_markers` (plus `exists_tags_for_terms` constructing
   `TagsOK R w` for any list of positive-degree positive coefficients `< A`).
3. Uniform `SignedListPacket`, `signedList_support`, `actual_signedList`,
   `signedList_normalizes`, `reflect_signedList`, and `list_room_successor_reflects`.
4. Full two-way successor recurrence `list_wall_index_successor_iff_cofinal` unifying
   reflection and transfer across every finite decreasing signed coefficient list.
-/

namespace LogicUnity.CrossRepo.DotWilkenListTerminalPacket
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1 admissible_epsilon native_kappa_gt_one on_grid)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RnSerialCalibration (rows_refl rows2_rows1)
open AnswerCoreFirstChainThreshold HeightStopsTerminalCaps
open DotWilkenFiniteDegreeGrid DotWilkenDegreeExhaustDigits DotWilkenDegreeExhaustCaps
open DotWilkenListPrefixBudget DotWilkenListPrefixChain DotWilkenListPrefixReadback
open DotWilkenListPrefixRealize
open DotWilkenListTerminalMode DotWilkenListTerminalRoom DotWilkenListTerminalTransfer
open DotWilkenBridgeUniformRestartCore (phaseIndex)
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord DotWilkenCompositeCoefficientWord
open DotWilkenCompositeCoefficientSupport
open DotWilkenBridgeMixedRoomWall (positive_last_exponent_divisibility)
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open DotWilkenBridgeNativeCellFold (in_bar_lower bar_bounds)
open DotWilkenBridgeRankedCapRaw (ReachWall)
open DotWilkenBridgeRankedCapPressure (SeedRank seeded_rank_read_inside_any_grid_cell)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open DotWilkenBridgeLimitWeakNormalize (normalized_layer_fan)
open DotWilkenBridgeUniformRestartFan (GridFan)
open DotWilkenLimitInnerFan (InnerFan inner_fan_rows inner_fan_support)
open DotWilkenCubeOuterBadge (positive_marked_word)
open WilkenBridgePostDiagonalTransfiniteHosts (logend_wordValue_eq_lastRank)
open WilkenLocation (CarryChain)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeMixedCapGeometry DotWilkenMixedLeadingWidth RnCanonicalValueLimit Proofs.N27 Proofs.N61
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
noncomputable section
set_option maxHeartbeats 12000000

/-! ## Part 1: Existence of valid `TagsOK` places for arbitrary positive-coefficient lists -/

theorem exists_tags_for_terms {R : Rows} (hR : presents (· ≤ 2) false R)
    (ts : List (ℕ × O)) (H : ∀ t ∈ ts, 0 < t.2 ∧ t.2 < A) :
    ∃ w : List Place, w.map Place.term = ts ∧ TagsOK R w := by
  induction ts with
  | nil =>
    exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons t ts IH =>
    obtain ⟨hpos, hlt⟩ := H t List.mem_cons_self
    obtain ⟨u, ws, hval, hdesc, hrank, hseeds⟩ := positive_marked_word hR hpos hlt
    obtain ⟨w, hmap, htags⟩ := IH (fun s S => H s (List.mem_cons_of_mem _ S))
    let p : Place := ⟨t.1, t.2, u :: ws⟩
    refine ⟨p :: w, by simp [p, Place.term, hmap], ?_⟩
    intro v V
    rcases List.mem_cons.1 V with rfl | V
    · exact ⟨List.cons_ne_nil _ _, hval, hdesc, hrank, hseeds⟩
    · exact htags v V

/-! ## Part 2: Finite suffix (`InnerFan`) -/

theorem list_inner_fan_read {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ j p : O} {w : List Place} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (Q : ξ ≤ muVal R a) (J : listAnchor R a ξ 0 w ≤ j) {m : ℕ}
    (F : InnerFan R (nuVal R a ξ) j m p) :
    ∃ e, p = nuVal R a ξ + kappaVal R a * e ∧ listGridExp a w (m : O) ≤ e := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have Grid {t} (T : R 2 (nuVal R a ξ) t) :=
    let B := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 T
    on_grid (native_kappa_gt_one hR AA E).pos
      (nuVal_mem_nuSet hR a1 AA ai Q).2.1 B.2 (in_bar_lower B.1)
  induction m generalizing p with
  | zero =>
    obtain ⟨rfl, F⟩ := F
    obtain ⟨e, Kp⟩ := Grid F
    refine ⟨e, Kp, ?_⟩
    rw [listGridExp, Nat.cast_zero, add_zero]
    exact (mul_le_mul_iff_right₀ a1.pos).1
      ((add_le_add_iff_left _).1 (J.trans_eq (Kp.trans (by rw [K]))))
  | succ m IH =>
    obtain ⟨s, S, F, P⟩ := F
    obtain ⟨j0, Ks, Km⟩ := IH F
    obtain ⟨i, Ip⟩ := Grid P
    have KI := (mul_lt_mul_iff_right₀ (native_kappa_gt_one hR AA E).pos).1
      ((add_lt_add_iff_left _).1 (Ks.symm.trans_lt (S.trans_eq Ip)))
    refine ⟨i, Ip, ?_⟩
    rw [listGridExp, Nat.cast_succ, ← add_assoc]
    exact add_one_le_of_lt (by rw [listGridExp] at Km; exact Km.trans_lt KI)

theorem list_inner_fan_realize {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ : O} {w : List Place} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (Q : ξ ≤ muVal R a) (m : ℕ) (B : nuVal R a ξ + listGrid a w (m : O) ∈ blockJBar R a ξ) :
    InnerFan R (nuVal R a ξ) (listAnchor R a ξ 0 w) m (nuVal R a ξ + listGrid a w (m : O)) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have Va : a ∣ nuVal R a ξ := (congrArg (fun k => k ∣ nuVal R a ξ) K).mp
    (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Row (m : ℕ) (B : nuVal R a ξ + listGrid a w (m : O) ∈ blockJBar R a ξ) :
      R 2 (nuVal R a ξ) (nuVal R a ξ + listGrid a w (m : O)) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨B, by rw [K]; exact dvd_add Va (dvd_mul_right a _)⟩
  induction m with
  | zero =>
    refine ⟨?_, Row 0 B⟩
    rw [listGrid, listGridExp, Nat.cast_zero, add_zero, listAnchor]
  | succ m IH =>
    have SP : nuVal R a ξ + listGrid a w (m : O) < nuVal R a ξ + listGrid a w ((m + 1 : ℕ) : O) := by
      rw [listGrid, listGrid, listGridExp, listGridExp, Nat.cast_succ, ← add_assoc]
      exact (add_lt_add_iff_left _).2
        ((isNormal_mul_right a1.pos).strictMono (lt_add_one _))
    exact ⟨_, SP, IH (bar_bounds B le_self_add SP.le), Row _ B⟩

/-! ## Part 3: Infinite suffix (`MarkRead`, `ω ≤ δ`) -/

theorem tailAdm_infinite {w : List Place} {δ : O} (W : ω ≤ δ) : tailAdm w δ = δ := by
  unfold tailAdm
  split
  · obtain ⟨d, rfl⟩ := exists_add_of_le W
    rw [← add_assoc, isPrincipal_add_omega0.add_eq_right one_lt_omega0]
  · rfl

theorem listGridExp_infinite {a : O} {w : List Place} {δ : O} (W : ω ≤ δ) :
    listGridExp a w δ = prefixValue a 0 w + δ := by
  obtain ⟨d, rfl⟩ := exists_add_of_le W
  rw [listGridExp, add_assoc, ← add_assoc (lastDegree w : O),
    isPrincipal_add_omega0.add_eq_right (natCast_lt_omega0 _)]

theorem listRes_infinite {w : List Place} {δ : O} (W : ω ≤ δ) : listRes w δ = logend δ := by
  rw [listRes, tailAdm_infinite W, widthResid, if_neg (omega0_pos.trans_le W).ne']

theorem list_grid_rank_seed_divisor {R : Rows} (hR : presents (· ≤ 2) false R)
    {b ξ p t j d η : O} {N : ℕ} {v : Place} {l : List Place} {Y : Finset O}
    (AA : b < A) (E : IsEps b) (K : kappaVal R b = b) (Q : ξ ≤ muVal R b)
    (DT : 2 ≤ v.degree) (OK : DigitsOK b N (v :: l))
    (D : j = prefixValue b 0 (v :: l) + d) (DP : 0 < d) (DB : d < b) (HB : η < b)
    (Grid : p = nuVal R b ξ + kappaVal R b * j)
    (Edge : R 2 (nuVal R b ξ) p) (Reach : R 1 p t) (PE : p ≤ t) (TE : t ≤ lhVal b)
    {f : O → O} (Seed : SeedMap R Y f) (Bounds : ∀ y ∈ Y, p < f y ∧ f y ≤ t)
    (Rank : SeedRank R Y (lhVal η)) :
    (ω : O) ^ η ∣ d := by
  obtain ⟨b1, bi⟩ := admissible_epsilon E
  let qv := nuVal R b ξ
  have J0 : 0 < j := D.symm ▸ (zero_le.trans_lt (lt_add_of_pos_right _ DP))
  have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 Edge
  let β := logend d
  have Bd : (ω : O) ^ β ∣ d := (positive_last_exponent_divisibility DP).2 le_rfl
  have Raw : ReachWall (rel1 b) (b * j) (b * j + β) := D.symm ▸ list_tail_reach E DT OK DP DB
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
      rcases Q.lt_or_eq with N0 | N0
      · unfold blockJBar
        rw [if_pos N0]
        have P2 := ((rowTwo_nuVal_iff_mem_blockJ_dvd hR b1 AA bi Q).1 Edge).1.2
        have V := nuVal_succ_eq_lh2_add_kappa hR b1 AA bi N0
        exact ⟨(in_bar_lower PP.1).trans le_self_add,
          (((add_lt_add_iff_left _).2 RL).trans_le (add_le_add_left P2 _)).trans_eq V.symm⟩
      · unfold blockJBar
        rw [if_neg N0.not_lt]
        exact ⟨(in_bar_lower PP.1).trans le_self_add, F.trans TE⟩
    have R' := (laws hR).between Reach le_self_add F
    have PBar' : qv + kappaVal R b * j + r ∈ blockJBar R b ξ := by
      rw [show qv + kappaVal R b * j = p from Grid.symm]
      exact PBar
    have H := (native_grid_to_residual hR AA E Q J0 RL PBar').1.1
      (by rwa [show qv + kappaVal R b * j = p from Grid.symm])
    rw [rK] at H
    exact (lt_add_one (b * j + β)).not_ge (by rw [add_assoc]; exact Raw.2 H)
  rw [Rβ, ← add_assoc] at tP
  have TT : t ≤ p + lhVal β := Order.lt_add_one_iff.1 tP
  have TT' : t - p ≤ lhVal β := (add_le_add_iff_left _).1
    ((Ordinal.add_sub_cancel_of_le PE).trans_le TT)
  have hβ : lhVal β < b := (lhVal_lt_kappaVal_of_lt hR (Βη.trans HB) AA).trans_eq K
  have R0 := seeded_rank_read_inside_any_grid_cell hR AA E K PP.2 PE (TT'.trans_lt hβ) Seed Bounds Rank
  exact (lhVal_strictMono Βη (HB.trans AA)).not_ge (R0.trans TT')

def listInnerPoint (w : List Place) (R : Rows) (a ξ δ β : O) : O :=
  nuVal R a ξ + a * (prefixValue a 0 w + δ) + lhVal β

theorem list_marked_grid {R : Rows} (hR : presents (· ≤ 2) false R)
    {b Δ ξ e endGrid : O} {N : ℕ} {v : Place} {l : List Place}
    (BH : b ≤ nativeChainIndex 1) (E : IsEps b) (DT : 2 ≤ v.degree)
    (OK : DigitsOK b N (v :: l)) (W : ω ≤ Δ) (B : Δ < b)
    (Low : (ω : O) ^ prefixValue b 0 (v :: l) ≤ muVal R b)
    (Small : muVal R b ≤ listMode b (v :: l) Δ) (Q : ξ ≤ muVal R b) (EW : e ≤ lhVal b)
    {w : List Tag} (NE : w ≠ []) (Desc : descendingWord w) (Rank : rankWord R w)
    (Exps : ∀ t ∈ w, t.1 < b) {s c : O} (Prefix : ∀ u ∈ w, (ω : O) ^ u.1 ∣ c)
    (Start : nuVal R b ξ + b * (prefixValue b 0 (v :: l) + c) ≤ s)
    (Read : MarkRead R (nuVal R b ξ) endGrid w s e) :
    nuVal R b ξ + b * (prefixValue b 0 (v :: l) + (c + wordValue w)) ≤ endGrid := by
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1, bi⟩ := admissible_epsilon E
  induction w generalizing s c with
  | nil => exact (NE rfl).elim
  | cons u w IH =>
    obtain ⟨p, t, SP, PT, TE, RP, RT, ⟨g, G, GB⟩, Last, Tail⟩ := Read
    have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 RP
    obtain ⟨j, J⟩ := on_grid (native_kappa_gt_one hR AA E).pos
      (nuVal_mem_nuSet hR b1 AA bi Q).2.1 PP.2 (in_bar_lower PP.1)
    have JL := (list_inner_grid_read hR BH E DT OK B Low Small Q PP.1 J).1
    rw [listGridExp_infinite W] at JL
    have Jb : p = nuVal R b ξ + b * j := J.trans (congrArg (fun x : O => nuVal R b ξ + x * j) K)
    have C : prefixValue b 0 (v :: l) + c < j := (mul_lt_mul_iff_right₀ b1.pos).1
      ((add_lt_add_iff_left _).1 ((Start.trans_lt SP).trans_eq Jb))
    obtain ⟨d, D⟩ := exists_add_of_le
      ((le_self_add : prefixValue b 0 (v :: l) ≤ prefixValue b 0 (v :: l) + c).trans C.le)
    have CD : c < d := (add_lt_add_iff_left _).1 (C.trans_eq D)
    have DL : d ≤ Δ := (add_le_add_iff_left _).1 (D.symm.trans_le JL)
    have Ud : u ∈ u :: w := List.mem_cons_self
    have Div := list_grid_rank_seed_divisor hR AA E K Q DT OK D (zero_le.trans_lt CD)
      (DL.trans_lt B) (Exps u Ud) J RP RT PT (TE.trans EW) G GB (Rank u Ud)
    have Next := aligned_room_next_index (opow_pos u.1 omega0_pos) (Prefix u Ud) Div CD
    have NewStart : nuVal R b ξ + b * (prefixValue b 0 (v :: l) + (c + (ω : O) ^ u.1)) ≤ t := by
      calc
        _ ≤ nuVal R b ξ + b * (prefixValue b 0 (v :: l) + d) :=
          (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 Next) b)
        _ = p := (Jb.trans (congrArg (fun x : O => nuVal R b ξ + b * x) D)).symm
        _ ≤ t := PT
    change nuVal R b ξ + b * (prefixValue b 0 (v :: l) + (c + ((ω : O) ^ u.1 + wordValue w))) ≤ endGrid
    rw [← add_assoc c ((ω : O) ^ u.1) (wordValue w)]
    by_cases L : w = []
    · rw [L, wordValue, add_zero, ← Last L, Jb, D]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 Next) b)
    · have Desc' := List.pairwise_cons.1 Desc
      apply IH L Desc'.2 (fun q H => Rank q (List.mem_cons_of_mem _ H))
        (fun q H => Exps q (List.mem_cons_of_mem _ H)) _ NewStart Tail
      intro q H
      exact dvd_add (Prefix q (List.mem_cons_of_mem _ H)) (opow_dvd_opow ω (Desc'.1 q H))

theorem list_marked_point {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {a Δ c β r : O} (H : ListHost N w R Δ a)
    (Base : lhVal (listRes w Δ) ≤ r) (Room : ListRoom w R a Δ r)
    (W : ω ≤ Δ) (C : c + (ω : O) ^ β ≤ Δ) :
    let q := listMode a w Δ
    let p := nuVal R a q + a * (prefixValue a 0 w + (c + (ω : O) ^ β))
    let e := p + lhVal β
    e ∈ blockJBar R a q ∧ R 1 p e ∧ e ≤ listCrest R a w Δ + r := by
  obtain ⟨v, l, rfl, DT, OK, B, AH, E, Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  let δ := c + (ω : O) ^ β
  let q := listMode a (v :: l) Δ
  let qv := nuVal R a q
  let j := prefixValue a 0 (v :: l) + δ
  let p := qv + a * j
  let g := p + kappaVal R β
  let e := p + lhVal β
  change e ∈ blockJBar R a q ∧ R 1 p e ∧ e ≤ listCrest R a (v :: l) Δ + r
  have DP : 0 < δ := (opow_pos _ omega0_pos).trans_le le_add_self
  have DA : δ < a := C.trans_lt B
  have EA : β < a := ((Ordinal.right_le_opow β one_lt_omega0).trans le_add_self).trans_lt DA
  have VX := nuVal_mem_nuSet hR a1 AA ai Q
  have Rr := (lhVal_lt_kappaVal_of_lt hR EA AA).trans_eq K
  have pa : a ∣ p := dvd_add (K ▸ VX.2.1) (dvd_mul_right a j)
  have GE : g ≤ e := (add_le_add_iff_left _).2 (kappaVal_le_lhVal hR (EA.trans AA))
  have RK : kappaVal R β < kappaVal R a := kappaVal_strictMono hR EA AA
  have Log : logend δ = β := by
    change logend (c + (ω : O) ^ β) = β
    rw [logend_add_tail (opow_pos _ omega0_pos), mu_log_pow]
  have Crest : listCrest R a (v :: l) Δ = qv + a * (prefixValue a 0 (v :: l) + Δ) := by
    rw [listCrest, listGrid, listGridExp_infinite W]
  have F : e ≤ listCrest R a (v :: l) Δ + r := by
    rw [Crest]
    rcases C.lt_or_eq with L | L
    · have G : e < qv + a * (j + 1) := by
        change qv + a * j + lhVal β < qv + a * (j + 1)
        rw [mul_add_one, ← add_assoc]
        exact (add_lt_add_iff_left _).2 Rr
      exact G.le.trans (((add_le_add_iff_left _).2 (mul_le_mul_right
        (by rw [show j = prefixValue a 0 (v :: l) + δ from rfl, add_assoc]
            exact (add_le_add_iff_left _).2 (add_one_le_of_lt L)) _)).trans le_self_add)
    · have Res : listRes (v :: l) Δ = β := by rw [listRes_infinite W, ← L, Log]
      exact ((add_le_add_iff_left _).2 (Res ▸ Base)).trans_eq (by simp only [p, j, δ, L])
  have BE : e ∈ blockJBar R a q := by
    simpa only [e, p, j, qv, q, add_assoc] using ListRoom_in_bar hR AH E K DT OK B Q Room
      ((add_le_add_iff_left qv).1 (show qv + (a * j + lhVal β) ≤ qv + listOffset (v :: l) a Δ r from by
        simpa only [e, p, listCrest, listOffset, ← add_assoc] using F))
  refine ⟨BE, ?_, F⟩
  rcases eq_zero_or_pos β with Z | P
  · have T : e = p := by change p + lhVal β = p; rw [Z, lhVal_zero, add_zero]
    exact T.symm ▸ (rows_refl hR) (by decide : 0 < (1 : ℕ)) (by decide : (1 : ℕ) ≤ 2) p
  have BG : g ∈ blockJBar R a q := bar_bounds BE (le_self_add.trans le_self_add) GE
  have G : R 1 p g := by
    have J0 : 0 < j := zero_le.trans_lt (lt_add_of_pos_right _ DP)
    have BG' : qv + kappaVal R a * j + kappaVal R β ∈ blockJBar R a q := by rw [K]; exact BG
    have T := (native_grid_to_residual hR AA E Q (i := j) (j := j) J0 RK BG').1.2
    rw [kIndex_kappaVal hR (EA.trans AA)] at T
    simpa only [p, g, K] using T (Log ▸ (list_tail_reach E DT OK DP DA).1)
  have Rg : R 1 g e := by
    obtain ⟨i, I⟩ := pa
    change R 1 (p + kappaVal R β) (p + lhVal β)
    rw [I]
    simpa only [K] using (smallInterval_recurrence hR a1 AA ai i _ _
      (P.trans_le (le_kappaVal hR (EA.trans AA))) (kappaVal_le_lhVal hR (EA.trans AA))
      (Rr.le.trans_eq K.symm)).1.2 (kappaVal_spec hR (EA.trans AA)).2.1.1
  exact (laws hR).trans G Rg

theorem list_actual_mark_read {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {a Δ r : O} (H : ListHost N w R Δ a)
    (Base : lhVal (listRes w Δ) ≤ r) (Room : ListRoom w R a Δ r) (W : ω ≤ Δ)
    {u : Tag} {ws : List Tag} {c s : O} (C : c + wordValue (u :: ws) = Δ)
    (S : s < nuVal R a (listMode a w Δ) + a * (prefixValue a 0 w + (c + (ω : O) ^ u.1)))
    (Seeds : ∀ t ∈ u :: ws, ∀ y ∈ t.2, 0 < y ∧ y ≤ lhVal t.1) :
    MarkRead R (nuVal R a (listMode a w Δ))
      (nuVal R a (listMode a w Δ) + a * (prefixValue a 0 w + Δ)) (u :: ws) s
      (listInnerPoint w R a (listMode a w Δ) Δ (lastRank (u :: ws))) := by
  have HH := H
  obtain ⟨v, l, rfl, DT, OK, B, AH, E, Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  let q := listMode a (v :: l) Δ
  let qv := nuVal R a q
  have VV := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Vd : a ∣ qv := K ▸ VV
  induction ws generalizing u c s with
  | nil =>
    have F : c + (ω : O) ^ u.1 = Δ := by simpa only [wordValue, add_zero] using C
    have T := list_marked_point hR HH Base Room W F.le
    let p := qv + a * (prefixValue a 0 (v :: l) + (c + (ω : O) ^ u.1))
    let t := listInnerPoint (v :: l) R a q (c + (ω : O) ^ u.1) u.1
    have Pt : p ≤ t := le_self_add
    have Prev : qv ≤ p := le_self_add
    have d : a ∣ p := dvd_add Vd (dvd_mul_right a _)
    have Hlh : lhVal u.1 < a := (lhVal_lt_kappaVal_of_lt hR
      (((Ordinal.right_le_opow u.1 one_lt_omega0).trans le_add_self).trans_lt (F.trans_lt B)) AA).trans_eq K
    change MarkRead R qv (qv + a * (prefixValue a 0 (v :: l) + Δ)) [u] s
      (listInnerPoint (v :: l) R a q Δ u.1)
    rw [← F]
    refine ⟨p, t, S, Pt, le_rfl, (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds T.1 Prev Pt, K.symm ▸ d⟩, T.2.1, ⟨(p + ·), ?_, ?_⟩, (fun _ => rfl), le_rfl⟩
    · exact shift_positive_seed_at_grid hR AA E K d
        (fun y U => ⟨(Seeds u (by simp) y U).1, (Seeds u (by simp) y U).2.trans_lt Hlh⟩)
    · intro y U
      exact ⟨lt_add_of_pos_right _ (Seeds u (by simp) y U).1,
        (add_le_add_iff_left _).2 (Seeds u (by simp) y U).2⟩
  | cons t ws IH =>
    let c' := c + (ω : O) ^ u.1
    have F : c' + wordValue (t :: ws) = Δ := by simpa only [c', wordValue, add_assoc] using C
    have Fp : c' < Δ := (lt_add_of_pos_right _ (word_value_nonzero (List.cons_ne_nil _ _))).trans_eq F
    have Cu : u.1 < a := ((Ordinal.right_le_opow u.1 one_lt_omega0).trans le_add_self).trans_lt (Fp.trans B)
    let p := qv + a * (prefixValue a 0 (v :: l) + c')
    let e := listInnerPoint (v :: l) R a q c' u.1
    have Hlh : lhVal u.1 < a := (lhVal_lt_kappaVal_of_lt hR Cu AA).trans_eq K
    have Pt : p ≤ e := le_self_add
    have Pv : qv ≤ p := le_self_add
    have T := list_marked_point hR HH Base Room W Fp.le
    have d : a ∣ p := dvd_add Vd (dvd_mul_right a _)
    have Gap : e < qv + a * (prefixValue a 0 (v :: l) + (c' + (ω : O) ^ t.1)) := by
      have J : c' + 1 ≤ c' + (ω : O) ^ t.1 := add_one_le_of_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
      exact ((add_lt_add_iff_left p).2 Hlh).trans_le (by
        change qv + a * (prefixValue a 0 (v :: l) + c') + a ≤ _
        rw [add_assoc, ← mul_add_one, add_assoc]
        exact (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 J) a))
    have J := IH F (fun z Z => Seeds z (List.mem_cons_of_mem _ Z)) Gap
    change MarkRead R qv (qv + a * (prefixValue a 0 (v :: l) + Δ)) (u :: t :: ws) s
      (listInnerPoint (v :: l) R a q Δ (lastRank (t :: ws)))
    refine ⟨p, e, S, Pt, Gap.le.trans ?_, (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds T.1 Pv Pt, K.symm ▸ d⟩, T.2.1, ⟨(p + ·), ?_, ?_⟩,
      (fun h => (List.cons_ne_nil _ _ h).elim), J⟩
    · have QQ : c' + (ω : O) ^ t.1 ≤ Δ := by rw [← F, wordValue, ← add_assoc]; exact le_self_add
      have G' : a * (prefixValue a 0 (v :: l) + (c' + (ω : O) ^ t.1)) ≤
          a * (prefixValue a 0 (v :: l) + Δ) :=
        mul_le_mul_right ((add_le_add_iff_left _).2 QQ) a
      exact ((add_le_add_iff_left _).2 G').trans le_self_add
    · exact shift_positive_seed_at_grid hR AA E K d
        (fun y U => ⟨(Seeds u (by simp) y U).1, (Seeds u (by simp) y U).2.trans_lt Hlh⟩)
    · intro y U
      exact ⟨lt_add_of_pos_right _ (Seeds u (by simp) y U).1,
        (add_le_add_iff_left _).2 (Seeds u (by simp) y U).2⟩

/-! ## Part 4: Uniform `ListSuffix`, `ListMarker`, and `SignedListPacket` -/

structure ListSuffix (N : ℕ) (w : List Place) (R : Rows) (δ : O) where
  readPat : O → O → O → O → Prop
  bounds : ∀ {x j p t}, readPat x j p t → j ≤ p ∧ p ≤ t ∧ R 2 x p
  support : ∀ {x j p t}, x ≤ j → readPat x j p t →
    ∃ U : Finset O, x ∈ U ∧ j ∈ U ∧ p ∈ U ∧ t ∈ U ∧ (∀ y ∈ U, x ≤ y ∧ y ≤ t) ∧
      ∀ f : O → O, IsCovering R U f → readPat (f x) (f j) (f p) (f t)
  realize : ∀ {a r}, ListHost N w R δ a → lhVal (listRes w δ) ≤ r → ListRoom w R a δ r →
    readPat (nuVal R a (listMode a w δ)) (listAnchor R a (listMode a w δ) 0 w)
      (listCrest R a w δ) (listCrest R a w δ + r)
  read : ∀ {a ξ j p t v l}, w = v :: l → 2 ≤ v.degree → DigitsOK a N (v :: l) → δ < a →
    a ≤ nativeChainIndex 1 → IsEps a → (ω : O) ^ prefixValue a 0 (v :: l) ≤ muVal R a →
    muVal R a ≤ listMode a (v :: l) δ → ξ ≤ muVal R a → t ≤ lhVal a →
    listAnchor R a ξ 0 (v :: l) ≤ j → readPat (nuVal R a ξ) j p t →
    nuVal R a ξ + listGrid a (v :: l) δ ≤ p

def list_finite_suffix {R : Rows} (hR : presents (· ≤ 2) false R) (N : ℕ) (w : List Place) (m : ℕ) :
    ListSuffix N w R (m : O) where
  readPat x j p t := InnerFan R x j m p ∧ p ≤ t
  bounds F := ⟨(inner_fan_rows F.1).1, F.2, (inner_fan_rows F.1).2⟩
  support := by
    rintro x j p t XJ ⟨F, U⟩
    obtain ⟨D, X, J, P, B, M⟩ := inner_fan_support XJ F
    have I {y} (H : y ∈ D) : y ∈ insert t D := Finset.mem_insert_of_mem H
    have T : t ∈ insert t D := Finset.mem_insert_self _ _
    refine ⟨insert t D, I X, I J, I P, T, ?_, ?_⟩
    · intro y Y
      rcases Finset.mem_insert.1 Y with rfl | Y
      · exact ⟨(B p P).1.trans U, le_rfl⟩
      · exact ⟨(B y Y).1, (B y Y).2.trans U⟩
    · intro f C
      exact ⟨M f (cover_restrict C (fun _ Y => I Y)), cover_mono_le C (I P) T U⟩
  realize := by
    rintro a r ⟨v, l, rfl, DT, OK, DA, AH, E, Q⟩ _ W
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    exact ⟨list_inner_fan_realize hR AH E Q m
      (ListRoom_in_bar hR AH E K DT OK DA Q W le_self_add), le_self_add⟩
  read := by
    rintro a ξ j p t v l rfl DT OK D AH E _ _ Q _ J ⟨F, _⟩
    obtain ⟨e, Kp, K0⟩ := list_inner_fan_read hR AH E Q J F
    rw [Kp, HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E, listGrid]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right K0 _)

theorem list_infinite_suffix {R : Rows} (hR : presents (· ≤ 2) false R)
    (N : ℕ) (w : List Place) {δ : O} (W : ω ≤ δ) (D : δ < A) :
    Nonempty (ListSuffix N w R δ) := by
  obtain ⟨u, ws, UP, rfl, Desc, Rank, Seeds⟩ := canonical_marked_word hR W D
  have NE := List.cons_ne_nil u ws
  refine ⟨⟨(fun x j p t => MarkRead R x p (u :: ws) j t), ?_, ?_, ?_, ?_⟩⟩
  · intro x j p t F
    obtain ⟨J, P, Rp⟩ := mark_read_gives_grid NE F
    exact ⟨J.le, P, Rp⟩
  · intro x j p t X F
    obtain ⟨U, X, J, T, P, B, M⟩ := mark_read_support X F
    exact ⟨U, X, J, P NE, T, B, M⟩
  · intro a r H L Room
    have HH := H
    obtain ⟨v, l, rfl, DT, OK, DA, AH, E, Q⟩ := H
    have I : listAnchor R a (listMode a (v :: l) (wordValue (u :: ws))) 0 (v :: l) <
        nuVal R a (listMode a (v :: l) (wordValue (u :: ws))) +
          a * (prefixValue a 0 (v :: l) + (0 + (ω : O) ^ u.1)) := by
      have M : (lastDegree (v :: l) : O) < (ω : O) ^ u.1 :=
        (natCast_lt_omega0 _).trans_le (by
          simpa only [opow_one] using (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 UP))
      rw [listAnchor, zero_add]
      exact (add_lt_add_iff_left _).2 ((isNormal_mul_right (one_lt_of_eps E).pos).strictMono
        ((add_lt_add_iff_left _).2 M))
    have P := list_actual_mark_read hR HH L Room W (zero_add _) I Seeds
    rw [listCrest, listGrid, listGridExp_infinite W]
    refine mark_read_end_mono P ?_
    rw [listInnerPoint, ← logend_wordValue_eq_lastRank Desc]
    rw [listRes_infinite W] at L
    exact (add_le_add_iff_left _).2 L
  · rintro a ξ j p t v l rfl DT OK B AH E L U Q EW J F
    have Start : nuVal R a ξ + a * (prefixValue a 0 (v :: l) + 0) ≤ j := by
      rw [listAnchor] at J
      exact ((add_le_add_iff_left _).2 (mul_le_mul_right
        ((add_le_add_iff_left _).2 zero_le) _)).trans J
    have P := list_marked_grid hR AH E DT OK W B L U Q EW NE Desc Rank
      (fun q hq => ((Ordinal.right_le_opow q.1 one_lt_omega0).trans
        (tag_pow_le_word_value hq)).trans_lt B)
      (fun _ _ => dvd_zero _) Start F
    simpa only [listGrid, listGridExp_infinite W, zero_add] using P

theorem list_baseline_anchor_top {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {a δ r : O}
    (H : ListHost N w R δ a) (B : lhVal (listRes w δ) ≤ r) :
    listTop R a (listMode a w δ) 0 w ≤ listCrest R a w δ + r := by
  obtain ⟨v, l, rfl, DT, OK, D, AH, E, Q⟩ := H
  let p := prefixValue a 0 (v :: l) + (lastDegree (v :: l) : O)
  let qv := nuVal R a (listMode a (v :: l) δ)
  change qv + a * p + lhVal (tailLog (v :: l)) ≤ qv + a * (p + δ) + r
  rcases eq_zero_or_pos δ with rfl | DP
  · rw [listRes_zero] at B
    rw [add_zero]
    exact (add_le_add_iff_left _).2 B
  · have RA : tailLog (v :: l) < a :=
      (logend_le_self _).trans_lt (list_last_digit (List.cons_ne_nil _ _) OK).2.2.2
    have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    have RL := (lhVal_lt_kappaVal_of_lt hR RA AA).trans_eq K
    calc
      _ ≤ qv + a * p + a := (add_le_add_iff_left _).2 RL.le
      _ = qv + a * (p + 1) := by rw [mul_add_one, add_assoc]
      _ ≤ qv + a * (p + δ) := (add_le_add_iff_left _).2
        (mul_le_mul_right ((add_le_add_iff_left _).2 (one_le_iff_pos.2 DP)) a)
      _ ≤ _ := le_self_add

theorem list_actual_bar_top {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {a δ r : O} (H : ListHost N w R δ a) (W : ListRoom w R a δ r) :
    listCrest R a w δ + r ∈ blockJBar R a (listMode a w δ) := by
  obtain ⟨v, l, rfl, DT, OK, D, AH, E, Q⟩ := H
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  simpa only [listCrest, listOffset, add_assoc] using
    ListRoom_in_bar hR AH E K DT OK D Q W (le_rfl : listOffset (v :: l) a δ r ≤ listOffset (v :: l) a δ r)

structure ListMarker (N : ℕ) (w : List Place) (R : Rows) (δ : O) where
  test : O → O → O → Prop
  bounds : ∀ {x p t}, test x p t → x < p ∧ p ≤ t ∧ R 2 x p ∧ R 1 x t
  support : ∀ {x p t}, test x p t →
    ∃ U : Finset O, x ∈ U ∧ p ∈ U ∧ t ∈ U ∧ (∀ y ∈ U, x ≤ y ∧ y ≤ t) ∧
      ∀ f : O → O, IsCovering R U f → test (f x) (f p) (f t)
  realize : ∀ {a r}, ListHost N w R δ a → lhVal (listRes w δ) ≤ r → ListRoom w R a δ r →
    test (nuVal R a (listMode a w δ)) (listCrest R a w δ) (listCrest R a w δ + r)
  read : ∀ {b ξ p t v l}, w = v :: l → 2 ≤ v.degree → DigitsOK b N (v :: l) → δ < b →
    b ≤ nativeChainIndex 1 → IsEps b → phaseIndex b 0 ≤ muVal R b →
    ξ ≤ muVal R b → t ≤ lhVal b → test (nuVal R b ξ) p t →
    listMode b (v :: l) δ ≤ muVal R b ∧
      (muVal R b = listMode b (v :: l) δ → nuVal R b ξ + listGrid b (v :: l) δ ≤ p)
  baseline : ∀ {a}, ListHost N w R δ a → ListRoom w R a δ (lhVal (listRes w δ))
  anchor : ∀ {x p t}, test x p t → ∃ s, CarryChain R x 0 s ∧ s ≤ p

theorem all_list_markers {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {v : Place} {l : List Place} {δ : O}
    (Tags : TagsOK R (v :: l)) (D : δ < A) :
    Nonempty (ListMarker N (v :: l) R δ) := by
  have Suffix : Nonempty (ListSuffix N (v :: l) R δ) := by
    rcases lt_or_ge δ ω with F | G
    · obtain ⟨m, rfl⟩ := lt_omega0.1 F
      exact ⟨list_finite_suffix hR N (v :: l) m⟩
    · exact list_infinite_suffix hR N (v :: l) G D
  obtain ⟨S⟩ := Suffix
  refine ⟨⟨(fun x p t => ∃ j, FullWords R (v :: l) x j t ∧ S.readPat x j p t),
    ?_, ?_, ?_, ?_, list_baseline hR, ?_⟩⟩
  · rintro x p t ⟨j, O, I⟩
    obtain ⟨X, _, _, RT⟩ := full_words_bounds Tags O
    obtain ⟨JP, PT, RP⟩ := S.bounds I
    exact ⟨X.trans_le JP, PT, RP, RT⟩
  · rintro x p t ⟨j, O, I⟩
    obtain ⟨U, X, J, T, BU, M⟩ := full_words_support Tags O
    obtain ⟨V, X', J', P, T', BV, M'⟩ := S.support (full_words_bounds Tags O).1.le I
    have i {y} (H : y ∈ U) : y ∈ U ∪ V := Finset.mem_union_left _ H
    have k {y} (H : y ∈ V) : y ∈ U ∪ V := Finset.mem_union_right _ H
    refine ⟨U ∪ V, i X, k P, i T, ?_, ?_⟩
    · intro y Y
      rcases Finset.mem_union.1 Y with Y | Y
      · exact BU y Y
      · exact BV y Y
    · intro f C
      exact ⟨f j, M f (cover_restrict C (fun _ Y => i Y)),
        M' f (cover_restrict C (fun _ Y => k Y))⟩
  · intro a r H L W
    have HH := H
    obtain ⟨v', l', hEq, DT, OK, DA, AH, E, Q⟩ := H
    injection hEq with hv hl
    subst hv; subst hl
    refine ⟨listAnchor R a (listMode a (v :: l) δ) 0 (v :: l),
      full_words_realize hR AH E Q (list_actual_bar_top hR HH W) DT OK Tags
        (list_baseline_anchor_top hR HH L),
      S.realize HH L W⟩
  · rintro a ξ p t v' l' hEq DT OK DA AH E Cut Q U ⟨j, O, I⟩
    injection hEq with hv hl
    subst hv; subst hl
    obtain ⟨Low, Start⟩ := full_words_read hR AH E Cut Q U DT OK Tags O
    have Read (Sml : muVal R a ≤ listMode a (v :: l) δ) :
        nuVal R a ξ + listGrid a (v :: l) δ ≤ p :=
      S.read rfl DT OK DA AH E Low Sml Q U
        (Start (Sml.trans_lt (list_mode_before_bump E (List.cons_ne_nil _ _) OK DA))) I
    refine ⟨le_of_not_gt fun X => ?_, fun Eq => Read Eq.le⟩
    exact X.ne (list_terminal_at_grid hR AH E DT OK DA Low X.le Q (Read X.le) (S.bounds I).2.2).1
  · rintro x p t ⟨j, O, I⟩
    obtain ⟨s, C, L⟩ := full_words_anchor Tags O
    exact ⟨s, C, L.trans (S.bounds I).1⟩

def SignedListPacket {N : ℕ} {w : List Place} {R : Rows} {δ : O}
    (M : ListMarker N w R δ) (Y Z : Finset O) (x t : O) : Prop :=
  ∃ p, M.test x p t ∧
    (∃ f : O → O, SeedMap R Y f ∧ ∀ u ∈ Y, p < f u ∧ f u ≤ t) ∧
    (∃ g : O → O, SeedMap R Z g ∧ ∀ u ∈ Z, x < g u ∧ g u ≤ t)

theorem signedList_support {N : ℕ} {w : List Place} {R : Rows} {δ t x : O}
    {P : ListMarker N w R δ} {Y Z : Finset O}
    (J : SignedListPacket P Y Z x t) :
    ∃ D : Finset O, x ∈ D ∧ t ∈ D ∧ (∀ p ∈ D, x ≤ p ∧ p ≤ t) ∧
      (∀ f : O → O, IsCovering R D f → SignedListPacket P Y Z (f x) (f t)) := by
  obtain ⟨p, W, ⟨f, FY, BY⟩, g, G, Q⟩ := J
  obtain ⟨xp, _, _, _⟩ := P.bounds W
  obtain ⟨U, UX, UP, UT, UB, M⟩ := P.support W
  let S := (U ∪ Z.image g) ∪ Y.image f
  have I {q : O} (Hq : q ∈ U) : q ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _ Hq)
  have gS (u) (Hu : u ∈ Z) : g u ∈ S :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ Hu))
  have fS (u) (Hu : u ∈ Y) : f u ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ Hu)
  refine ⟨S, I UX, I UT, ?_, ?_⟩
  · intro u U0
    simp only [S, Finset.mem_union, Finset.mem_image] at U0
    rcases U0 with ((U0 | ⟨u, U0, rfl⟩) | ⟨u, U0, rfl⟩)
    · exact UB _ U0
    · exact ⟨(Q _ U0).1.le, (Q _ U0).2⟩
    · exact ⟨xp.le.trans (BY _ U0).1.le, (BY _ U0).2⟩
  · intro h C
    refine ⟨h p, M h (cover_restrict C (fun _ U => I U)), ⟨h ∘ f, cover_compose_seed C FY fS, ?_⟩,
      h ∘ g, cover_compose_seed C G gS, ?_⟩
    · intro u U
      exact ⟨C.1 _ (I UP) _ (fS u U) (BY u U).1, cover_mono_le C (fS u U) (I UT) (BY u U).2⟩
    · intro u U
      exact ⟨C.1 _ (I UX) _ (gS u U) (Q u U).1, cover_mono_le C (gS u U) (I UT) (Q u U).2⟩

theorem actual_signedList {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {δ a r : O} (M : ListMarker N w R δ)
    (H : ListHost N w R δ a) (L : lhVal (listRes w δ) ≤ r) (W : ListRoom w R a δ r)
    (Y Z : Finset O) (YB : ∀ y ∈ Y, 0 < y ∧ y ≤ r) (ZB : ∀ z ∈ Z, 0 < z ∧ z < a) :
    ∃ x, 0 < x ∧ SignedListPacket M Y Z x (listCrest R a w δ + r) := by
  have HH := H
  obtain ⟨v, l, rfl, DT, OK, D, AH, E, Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  let qv := nuVal R a (listMode a (v :: l) δ)
  let p := listCrest R a (v :: l) δ
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have vp : 0 < qv := a1.pos.trans_le (K.symm.trans_le V.1.1)
  have DV : a ∣ qv := (congrArg (fun x : O => x ∣ qv) K).mp V.2.1
  have DP : a ∣ p := dvd_add DV (dvd_mul_right a _)
  refine ⟨qv, vp, p, M.realize HH L W,
    ⟨(p + ·), shift_positive_seed_at_grid hR AA E K DP
      (fun y U => ⟨(YB y U).1, (YB y U).2.trans_lt W.1⟩), ?_⟩,
    (qv + ·), shift_positive_seed_at_grid hR AA E K DV ZB, ?_⟩
  · intro y U
    exact ⟨lt_add_of_pos_right _ (YB y U).1, (add_le_add_iff_left _).2 (YB y U).2⟩
  · intro z U
    have e0 : 0 < listGridExp a (v :: l) δ := by
      have hfl := (list_wall_data E DT OK).1
      exact ((mul_pos a1.pos a1.pos).trans_le hfl).trans_le (le_self_add.trans le_self_add)
    have V0 : a ≤ listGrid a (v :: l) δ := by
      simpa only [listGrid, mul_one] using mul_le_mul_right (one_le_iff_pos.2 e0) a
    exact ⟨lt_add_of_pos_right _ (ZB z U).1,
      ((add_le_add_iff_left _).2 ((ZB z U).2.le.trans V0)).trans le_self_add⟩

theorem signedList_normalizes {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {v : Place} {l : List Place} {a δ guard u x t r : O} {Y Z : Finset O}
    (DT : 2 ≤ v.degree)
    (DegOK : (v :: l).Pairwise (fun u₁ u₂ => u₂.degree < u₁.degree) ∧
      ∀ q ∈ v :: l, 0 < q.degree ∧ q.degree ≤ N ∧ 0 < q.coeff)
    (M : ListMarker N (v :: l) R δ)
    (CGuard : listCoeffMax (v :: l) ≤ guard) (DGuard : δ ≤ guard) (RGuard : r ≤ guard)
    (GA : guard + 1 < A) (TH : t < nativeChainIndex 1) (X : u < x)
    (H : SignedListPacket M Y Z x t)
    (RankY : SeedRank R Y r) (RankZ : SeedRank R Z (lhVal (guard + 1))) :
    ∃ b < t, guard < b ∧ (b < a → ListHost N (v :: l) R δ b ∧ ListRoom (v :: l) R b δ r) := by
  obtain ⟨p, Read, ⟨f, FY, BY⟩, g, G, GB⟩ := H
  obtain ⟨XP', PT, _, RT⟩ := M.bounds Read
  obtain ⟨s0, C, JP⟩ := M.anchor Read
  obtain ⟨y0, z0, w0, d0, e0, F, DE, ES, _, _⟩ := C
  obtain ⟨Norm⟩ := normalized_layer_fan hR TH X (show GridFan R x y0 z0 w0 0 d0 from F)
    ((DE.trans ES).le.trans (JP.trans PT)) RT
  let b := Norm.a
  let sh := Norm.shift
  let ξ := Norm.ξ
  let qv := nuVal R b ξ
  let L := Norm.local_iso
  have BH : b ≤ nativeChainIndex 1 := (Norm.base_lt.trans TH).le
  have E := Norm.phase.2.1
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1, bi⟩ := admissible_epsilon E
  have XP := XP'.le
  have XT := XP.trans PT
  have G' := seed_map_through_local_chart L G (fun q hq => ⟨(GB q hq).1.le, (GB q hq).2⟩)
  have Pos (q) (hq : q ∈ Z) : 0 < g q - sh := zero_le.trans_lt
    ((L x (g q) le_rfl XT (GB q hq).1.le (GB q hq).2).1.2 (GB q hq).1)
  have Up (q) (hq : q ∈ Z) : g q - sh ≤ t - sh := L.le (GB q hq).1.le (GB q hq).2 le_rfl
  have D0 := RankZ _ G' Pos _ Up
  have Gbound : guard < b := by
    by_contra! Neg
    exact (lhVal_strictMono (Neg.trans_lt (lt_add_one guard)) GA).not_ge (D0.trans Norm.endpoint)
  have OKb : DigitsOK b N (v :: l) := ⟨DegOK.1, fun q hq =>
    ⟨(DegOK.2 q hq).1, (DegOK.2 q hq).2.1, (DegOK.2 q hq).2.2,
      ((coeff_le_listCoeffMax hq).trans CGuard).trans_lt Gbound⟩⟩
  have DA := DGuard.trans_lt Gbound
  refine ⟨b, Norm.base_lt, Gbound, ?_⟩
  intro _
  obtain ⟨U, _, _, _, Bounds, Map⟩ := M.support Read
  have Read' : M.test qv (p - sh) (t - sh) := by
    rw [show qv = x - sh from Norm.start]
    exact Map (· - sh) ⟨
      (fun p P q Q J => (L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J => (L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J => (L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  obtain ⟨Q, Low⟩ := M.read rfl DT OKb DA BH E Norm.phase.2.2 Norm.admitted Norm.endpoint Read'
  refine ⟨⟨v, l, rfl, DT, OKb, DA, BH, E, Q⟩, ?_⟩
  rcases Q.lt_or_eq with High | Exact
  · exact list_higher_all_room hR BH E DT OKb DA High (RGuard.trans_lt Gbound)
  · have P0 := M.bounds Read'
    have Dp := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Norm.admitted).1 P0.2.2.1
    have LC : (ω : O) ^ prefixValue b 0 (v :: l) ≤ muVal R b :=
      ((isNormal_opow one_lt_omega0).monotone le_self_add).trans Q
    have G0 : p - sh = listCrest R b (v :: l) δ :=
      (list_terminal_at_grid hR BH E DT OKb DA LC Exact.symm.le Norm.admitted
        (Low Exact.symm) P0.2.2.1).2.2
    have FX := seed_map_through_local_chart L FY
      (fun q hq => ⟨XP.trans (BY q hq).1.le, (BY q hq).2⟩)
    have FB (q) (hq : q ∈ Y) : p - sh < f q - sh ∧ f q - sh ≤ t - sh :=
      ⟨(L p (f q) XP PT (XP.trans (BY q hq).1.le) (BY q hq).2).1.2 (BY q hq).1,
        L.le (XP.trans (BY q hq).1.le) (BY q hq).2 le_rfl⟩
    have W := list_wall_before_next_cell hR BH E DT OKb DA Exact.symm
    have Cap : (t - sh) - (p - sh) < b := (add_lt_add_iff_left (p - sh)).1
      ((Ordinal.add_sub_cancel_of_le P0.2.1).trans_lt (Norm.endpoint.trans_lt (G0.symm ▸ W)))
    have R0 := seeded_rank_read_inside_any_grid_cell hR AA E K Dp.2 P0.2.1 Cap FX FB RankY
    refine ⟨R0.trans_lt Cap, ?_⟩
    rw [← G0]
    exact (((add_le_add_iff_left _).2 R0).trans_eq (Ordinal.add_sub_cancel_of_le P0.2.1)).trans Norm.endpoint

/-! ## Part 5: Reflection and full two-way successor recurrence for arbitrary finite lists -/

theorem reflect_signedList {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {a t L δ : O} {M : ListMarker N w R δ} {Y Z : Finset O}
    (H : R 1 a L) (T : t < L) (J : ∃ x, 0 < x ∧ SignedListPacket M Y Z x t) :
    ∃ e < a, ∃ x, 0 < x ∧ SignedListPacket M Y Z x e := by
  obtain ⟨x, X, P⟩ := J
  obtain ⟨D, DX, DT, B, F⟩ := signedList_support P
  let D' := insert (0 : O) D
  have I {p : O} (h : p ∈ D) : p ∈ D' := Finset.mem_insert_of_mem h
  have V (p : O) (U : p ∈ D') : p < L := by
    rcases Finset.mem_insert.1 U with rfl | U
    · exact zero_le.trans_lt T
    · exact (B p U).2.trans_lt T
  obtain ⟨f, C, FA, FL⟩ := covering_lt_of_rowOne hR H V
  have Z0 : (0 : O) ∈ D' := Finset.mem_insert_self _ _
  have f0 := (FL _ Z0).antisymm zero_le
  have fx : 0 < f x := by simpa only [f0] using C.1 _ Z0 _ (I DX) X
  exact ⟨f t, FA _ (I DT), f x, fx, F f ⟨(fun p U q V => C.1 p (I U) q (I V)),
    (fun p U q V => C.2.1 p (I U) q (I V)), (fun p U q V => C.2.2 p (I U) q (I V))⟩⟩

theorem list_room_successor_reflects {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {a δ r : O} (M : ListMarker N w R δ) (H : ListHost N w R δ a)
    (RC : r ∈ canonicalRange 2) (Floor : lhVal (listRes w δ) ≤ r) (W : ListRoom w R a δ (r + 1)) :
    ∀ z < a, ∃ b, z < b ∧ b < a ∧ ListHost N w R δ b ∧ ListRoom w R b δ r := by
  intro z ZA
  have HH := H
  obtain ⟨v, l, rfl, DT, OK, D, AH, E, Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have hcm : listCoeffMax (v :: l) < a :=
    listCoeffMax_lt (one_lt_of_eps E).pos fun u U => (OK.2 u U).2.2.2
  let bound := max (max (listCoeffMax (v :: l)) δ) (max z r)
  have ca : bound < a := max_lt (max_lt hcm D) (max_lt ZA ((lt_add_one r).trans W.1))
  have c1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt ca
  have L := (lhVal_lt_kappaVal_of_lt hR c1 AA).trans_eq K
  obtain ⟨V, VB, VR⟩ := canonical_positive_seed_rank hR (lhVal_mem (c1.trans AA)) L
  obtain ⟨Y, YB, YR⟩ := canonical_positive_seed_rank hR RC (lt_add_one r)
  have J := actual_signedList hR M HH Floor
    (list_room_mono W (lt_add_one r).le) Y V
    (fun p P => ⟨(YB p P).1, Order.lt_add_one_iff.1 (YB p P).2⟩) VB
  have Reach : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR AA).2.1.1
  rw [K] at Reach
  have TL : listCrest R a (v :: l) δ + r < lhVal a :=
    ((add_lt_add_iff_left _).2 (lt_add_one r)).trans_le W.2
  obtain ⟨t, TA, x, X, P⟩ := reflect_signedList hR Reach TL J
  have CC : listCoeffMax (v :: l) ≤ bound := (le_max_left _ _).trans (le_max_left _ _)
  have DC : δ ≤ bound := (le_max_right _ _).trans (le_max_left _ _)
  have ZC : z ≤ bound := (le_max_left _ _).trans (le_max_right _ _)
  have RC' : r ≤ bound := (le_max_right _ _).trans (le_max_right _ _)
  have DegOK : (v :: l).Pairwise (fun u₁ u₂ => u₂.degree < u₁.degree) ∧
      ∀ q ∈ v :: l, 0 < q.degree ∧ q.degree ≤ N ∧ 0 < q.coeff :=
    ⟨OK.1, fun q hq => ⟨(OK.2 q hq).1, (OK.2 q hq).2.1, (OK.2 q hq).2.2.1⟩⟩
  obtain ⟨b, BT, CB, V0⟩ := signedList_normalizes hR DT DegOK M CC DC RC'
    (c1.trans AA) (TA.trans_le AH) X P YR VR
  exact ⟨b, ZC.trans_lt CB, BT.trans TA, V0 (BT.trans TA)⟩

/-- **Full uniform two-way successor recurrence for arbitrary finite decreasing polynomial lists:**
for every `ListHost N w R δ a`, `TagsOK R w`, and `listRes w δ ≤ x < a`, terminal room
`kappaVal R (x + 1)` at `a` holds iff earlier hosts `b < a` with room `kappaVal R x` are
cofinal below `a`. -/
theorem list_wall_index_successor_iff_cofinal {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {a δ x : O} (T : ListMarker N w R δ) (M : ListHost N w R δ a)
    (X : x < a) (Base : listRes w δ ≤ x) :
    ListRoom w R a δ (kappaVal R (x + 1)) ↔
      ∀ z < a, ∃ b, z < b ∧ b < a ∧ ListHost N w R δ b ∧ ListRoom w R b δ (kappaVal R x) := by
  have MM := M
  obtain ⟨v, l, rfl, DT, OK, DA, AH, E, Q⟩ := M
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have XX := X.trans AA
  have LX := (lhVal_lt_kappaVal_of_lt hR X AA).trans_eq K
  rw [kappaVal_succ hR ((Lim.add_one_lt X).trans AA)]
  have FL : lhVal (listRes (v :: l) δ) ≤ lhVal x := by
    rcases Base.lt_or_eq with F | F
    · exact (lhVal_strictMono F XX).le
    · rw [F]
  constructor
  · intro hR1 z Z
    obtain ⟨b, Bz, Ba, B, WR⟩ := list_room_successor_reflects hR T MM (lhVal_mem XX) FL hR1 z Z
    exact ⟨b, Bz, Ba, B, list_room_mono WR (kappaVal_le_lhVal hR XX)⟩
  · intro C
    have donors (z s : O) (za : z < a) (sr : s ≤ lhVal x) :
        ∃ b, z < b ∧ b < a ∧ ListHost N (v :: l) R δ b ∧ ListRoom (v :: l) R b δ s := by
      obtain ⟨b, Z, B, H, T0⟩ := C z za
      have XB := (le_kappaVal hR XX).trans_lt T0.1
      exact ⟨b, Z, B, H, list_room_mono ((list_room_at_kappa_iff_wall hR H XB).1 T0) sr⟩
    have Lower (s : O) : s ≤ lhVal x → ListRoom (v :: l) R a δ s := by
      induction s using Ordinal.lt_wf.induction with
      | h s IH =>
        intro sr
        rcases Ordinal.zero_or_succ_or_isSuccLimit s with rfl | ⟨j, rfl⟩ | LimS
        · exact list_room_mono (list_baseline hR MM) zero_le
        · have U : j ≤ lhVal x := (Order.lt_succ j).le.trans sr
          simpa only [Order.succ_eq_add_one] using list_room_successor_of_cofinal hR MM
            (IH j (Order.lt_succ j) U) (fun z Z => donors z j Z U)
        · refine ⟨sr.trans_lt LX, ?_⟩
          rw [(isNormal_add_right (listCrest R a (v :: l) δ)).apply_of_isSuccLimit LimS]
          exact Ordinal.iSup_le fun q => (IH q.1 q.2 (q.2.le.trans sr)).2
    exact list_room_successor_of_cofinal hR MM (Lower _ le_rfl) (fun z Z => donors z _ Z le_rfl)

/-- Marker-free packaging of the full two-way successor recurrence for any `TagsOK` list `w`. -/
theorem list_wall_index_successor_iff_cofinal_of_tags {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {a δ x : O} (Tags : TagsOK R w) (M : ListHost N w R δ a)
    (X : x < a) (Base : listRes w δ ≤ x) :
    ListRoom w R a δ (kappaVal R (x + 1)) ↔
      ∀ z < a, ∃ b, z < b ∧ b < a ∧ ListHost N w R δ b ∧ ListRoom w R b δ (kappaVal R x) := by
  have MM := M
  obtain ⟨v, l, rfl, _, _, DA, AH, _, _⟩ := M
  obtain ⟨T⟩ := all_list_markers (N := N) hR Tags (DA.trans (AH.trans_lt (nativeChainIndex_lt_A 1)))
  exact list_wall_index_successor_iff_cofinal hR T MM X Base

#print axioms exists_tags_for_terms
#print axioms list_finite_suffix
#print axioms list_infinite_suffix
#print axioms all_list_markers
#print axioms actual_signedList
#print axioms signedList_normalizes
#print axioms list_room_successor_reflects
#print axioms list_wall_index_successor_iff_cofinal
#print axioms list_wall_index_successor_iff_cofinal_of_tags
end
end LogicUnity.CrossRepo.DotWilkenListTerminalPacket
