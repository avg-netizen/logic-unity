import LogicUnity.CrossRepo.DotWilkenThirdDiagonalForward
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalInfinity
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalAnchor
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalBoundary

/-!
# Closure of all mode classes below regular endpoints

This extends `DotWilkenBridgeMixedRoomOrder` with a separate case for
mode zero and the continuous limit at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenThirdDiagonalLocation
open DotWilkenThirdDiagonalForward DotWilkenThirdDiagonalInfinity DotWilkenThirdDiagonalRecurrence DotWilkenThirdDiagonalPackets
open DotWilkenThirdDiagonalClosed
open DotWilkenBridgeNoAlignedTerminalLimit (terminal_limit_no_successor_grid)
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalBoundary
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapAll
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeMixedCapRealize
open DotWilkenBridgeMixedRoomOrder (mixed_host_closed)
open DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder
open RnCanonicalValueLimit
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5000000


open FiniteArityVeblen (Sec sec_props)
open RnTernaryVeblen
theorem tower_one : tower 1=nextG := by
  rw [←plane_zero,←post_zero]
  funext i
  rw [plane_V,post_eq_V,Nat.cast_one]

theorem threshold_zero_iff {R : Rows} {a : O} :
    a∈nativeThreshold R 0 ↔ Diagonal R a := by
  constructor
  · rintro ⟨AH,E,Q⟩
    rw [edge_one] at Q
    change diagonalPower a≤muVal R a at Q
    exact ⟨AH,E,(diagonal_power_eq E).symm.trans_le Q⟩
  · rintro ⟨AH,E,Q⟩
    refine ⟨AH,E,?_⟩
    rw [edge_one]
    change diagonalPower a≤muVal R a
    rwa [diagonal_power_eq E]

theorem forward_bands {R : Rows} (hR : presents (·≤2) false R)
    {T : O} (TA : T<A)
    (B : ∀ a≤T,a∈nativeThreshold R 0→a∈Set.range (tower 1)) :
    ∀ n : ℕ,∀ δ a : O,a≤T→BandHost n R δ a→a∈Set.range (plane (n+1) δ) := by
  intro n
  induction n with
  | zero => exact forward_at_level 0 B
  | succ n IH =>
    exact forward_at_level (n+1) fun a AT H=>
      threshold_step_range H (fun δ _=>IH δ a AT)
where
  forward_at_level (n : ℕ)
      (Base : ∀ a≤T,a∈nativeThreshold R n→a∈Set.range (tower (n+1))) :
      ∀ δ a : O,a≤T→BandHost n R δ a→a∈Set.range (plane (n+1) δ) := by
    intro δ
    induction δ using Ordinal.lt_wf.induction with
    | h δ IH =>
      intro a AT H
      rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨γ,rfl⟩|L
      · rw [plane_zero]
        exact Base a AT (band_host_threshold H)
      · have J := Order.lt_succ γ
        obtain ⟨M⟩ := all_band_markers hR n (J.trans (H.1.trans_le AT) |>.trans TA)
        have S := (band_next_iff_strict hR H.2.1 H.2.2.1 n).1
          (by simpa only [←Order.succ_eq_add_one] using H.2.2.2)
        have H0 : BandHost n R γ a := ⟨J.trans H.1,H.2.1,H.2.2.1,S.le⟩
        obtain ⟨i,I⟩ := IH γ J a AT H0
        obtain ⟨k,_,⟨e⟩⟩ := DotWilkenThirdDiagonalRecurrence.exists_cycle_order n R γ a
        let b : BandCycleUpTo n R γ a := ⟨a,le_rfl,H0⟩
        have P : (e b).1=a := (DotWilkenThirdDiagonalRecurrence.cycle_overshoot_iff_position_eq_base hR M e b).1 S
        have PI := position_le_coordinate (plane_normal (n+1) γ).strictMono b e I
          (fun c CA HC=>IH γ J c (CA.trans AT) HC)
        have IA : i≤a := ((plane_normal (n+1) γ).strictMono.id_le i).trans_eq I
        have Eq := IA.antisymm (P ▸ PI)
        rw [Order.succ_eq_add_one]
        exact (plane_next (n+1) γ a).2 (Eq ▸ I)
      · apply (mem_range_veblenWith (tower_normal (n+1)) L.pos.ne').2
        intro γ J
        have K := L.add_one_lt J
        exact (plane_next (n+1) γ a).1 (IH (γ+1) K a AT
          ⟨K.trans H.1,H.2.1,H.2.2.1,((band_strict n a) K).le.trans H.2.2.2⟩)

theorem positive_is_mode {s : O} (P : 0<s) : ∃ δ≤s,modeExp δ=s := by
  rcases lt_or_ge s ω with W|W
  · obtain ⟨k,rfl⟩ := lt_omega0.1 W
    cases k with
    | zero => simp at P
    | succ m =>
      exact ⟨(m:O),by rw [Nat.cast_succ]; exact (lt_add_one _).le,
        by rw [modeExp,if_pos (natCast_lt_omega0 m),Nat.cast_succ]⟩
  · exact ⟨s,le_rfl,by rw [modeExp,if_neg W.not_gt]⟩

theorem classify_below_edge {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) {n : ℕ}
    (D : Diagonal R a) (U : muVal R a<(ω:O)^edge a (n+1)) :
    ∃ k : ℕ,∃ δ<a,muVal R a=bandMode k a δ := by
  obtain ⟨u,_,HU⟩ := muVal_exists_opow hR AA E
  have F := (isNormal_opow one_lt_omega0).strictMono
  have L : diagonalExp a≤u := F.le_iff_le.1 (((diagonal_power_eq E).trans_le D.2.2).trans_eq HU)
  obtain ⟨k,s,SA,S⟩ := after_diagonal L (F.lt_iff_lt.1 (HU.symm.trans_lt U))
  have SP : 0<s := by
    rcases eq_zero_or_pos s with rfl|P
    · rw [add_zero] at S
      have Eq : (ω:O)^edge a (k+1)=muVal R a := (congrArg ((ω:O)^·) S).symm.trans HU.symm
      exact (terminal_limit_no_successor_grid hR AA E (edge_limit E k) Eq ⟨_,(edge_carry E k).2.1⟩).elim
    · exact P
  obtain ⟨δ,J,M⟩ := positive_is_mode SP
  exact ⟨k,δ,J.trans_lt SA,by rw [bandMode,bandExp,M,←S,HU]⟩

theorem continue_below_first {R : Rows} (hR : presents (·≤2) false R)
    {T : O} (TA : T<nativeChainIndex 1) (n : ℕ)
    (N : ∀ b<T,IsEps b→muVal R b<(ω:O)^edge b (n+1)) :
    Continue R T := by
  intro a AT E Q ι F FL FC FS
  have AH := AT.trans TA
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  obtain ⟨k,δ,D,U⟩ := classify_below_edge hR AA E ⟨AH.le,E,Q⟩ (N a AT E)
  obtain ⟨M⟩ := all_band_markers hR k (D.trans AA)
  exact DotWilkenThirdDiagonalRecurrence.build_anchor hR M AH E D U FL FC FS

theorem first_location {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    IsLeast (nativeThreshold R n) (vertex (n+1)) := by
  have V := vertex_admits hR n
  let a := sInf (nativeThreshold R n)
  have J : IsLeast (nativeThreshold R n) a := isLeast_csInf ⟨_,V⟩
  have AH := (J.2 V).trans_lt (vertex_lt (n+1))
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  have Small (b : O) (BA : b<a) (E : IsEps b) : muVal R b<(ω:O)^edge b (n+1) :=
    lt_of_not_ge fun Bad=>BA.not_ge (J.2 ⟨(BA.trans AH).le,E,Bad⟩)
  have C : Continue R a := continue_below_first hR AH n Small
  have D : Diagonal R a := threshold_zero_iff.1
    ⟨J.1.1,J.1.2.1,((isNormal_opow one_lt_omega0).monotone
      ((edge_strict J.1.2.1).monotone (Nat.succ_le_succ (Nat.zero_le n)))).trans J.1.2.2⟩
  have Base (b : O) (BA : b≤a) (H : b∈nativeThreshold R 0) : b∈Set.range (tower 1) := by
    rw [tower_one]
    exact (diagonal_iff_of_continue hR AH D C b BA).1 (threshold_zero_iff.1 H)
  have Range : a∈Set.range (tower (n+1)) := by
    cases n with
    | zero => exact Base a le_rfl J.1
    | succ n => exact threshold_step_range J.1 (fun δ _ H=>forward_bands hR AA Base n δ a le_rfl H)
  obtain ⟨i,I⟩ := Range
  have VA : vertex (n+1)≤a := by
    rw [vertex,plane_zero]
    exact ((tower_normal _).monotone zero_le).trans_eq I
  rwa [VA.antisymm (J.2 V)]

theorem all_positive_finite_vertices {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    let a := vertex (n+1)
    IsLeast {b : O | b≤nativeChainIndex 1 ∧ IsEps b ∧ b^(ω+((n+1:ℕ):O))≤muVal R b} a ∧
      muVal R a=(ω:O)^(edge a (n+1)+1) ∧ lhVal a=peak R a n ∧ Agreement R a := by
  apply vertex_first hR
  intro b B E
  exact lt_of_not_ge fun Q=>B.not_ge ((first_location hR n).2 ⟨(B.trans (vertex_lt _)).le,E,Q⟩)

#print axioms forward_bands
#print axioms continue_below_first
#print axioms first_location
#print axioms all_positive_finite_vertices
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalLocation
