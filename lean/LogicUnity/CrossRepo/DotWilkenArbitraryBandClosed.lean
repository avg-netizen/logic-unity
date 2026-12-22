import LogicUnity.CrossRepo.DotWilkenArbitraryBandClimb
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalBoundary

/-!
# Closure of all mode classes below regular endpoints

This extends `DotWilkenBridgeMixedRoomOrder` with a separate case for
mode zero and the continuous limit at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenArbitraryBandClosed
open DotWilkenArbitraryBandCaps DotWilkenArbitraryBandRoom DotWilkenArbitraryBandCopy DotWilkenArbitraryBandClimb DotWilkenMovingCoefficientRaw DotWilkenMovingCoefficientCaps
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


open DotWilkenBridgeNoAlignedTerminalLimit (terminal_limit_no_successor_grid)
def OuterHost (c : O) (R : Rows) (a : O) : Prop :=
  0<c ∧ c<a ∧ a≤nativeChainIndex 1 ∧ IsEps a ∧ (ω:O)^movingExp a c≤muVal R a

theorem arbMode_strict (c a : O) : StrictMono (arbMode c a) := by
  have F : StrictMono (admOffset c) := by
    intro x y H
    unfold admOffset
    split
    · have P := (mode_strict a) H
      change (ω:O)^(diagonalExp a+modeExp x)<(ω:O)^(diagonalExp a+modeExp y) at P
      exact (add_lt_add_iff_left _).1 ((isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 P)
    · exact H
  exact (isNormal_opow one_lt_omega0).strictMono.comp ((isNormal_add_right _).strictMono.comp F)

theorem arbMode_next {R : Rows} (hR : presents (·≤2) false R)
    {a c δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) :
    arbMode c a (δ+1)≤muVal R a ↔ arbMode c a δ<muVal R a := by
  refine ⟨((arbMode_strict c a) (lt_add_one δ)).trans_le,?_⟩
  intro S
  obtain ⟨e,_,M⟩ := muVal_exists_opow hR (AH.trans_lt (nativeChainIndex_lt_A 1)) E
  let F := (isNormal_opow one_lt_omega0).strictMono
  have X : arbExp c a δ<e := F.lt_iff_lt.1 (S.trans_eq M)
  have Y : admOffset c (δ+1)=admOffset c δ+1 := by
    unfold admOffset
    split
    · rw [exp_succ]
    · rfl
  rw [arbMode,arbExp,Y,←add_assoc,M]
  exact F.monotone (add_one_le_of_lt X)

theorem arb_base_iff {R : Rows} (hR : presents (·≤2) false R) {a c : O} :
    ArbHost c R 0 a ↔ OuterHost c R a := by
  constructor
  · rintro ⟨CP,CA,_,AH,E,Q⟩
    exact ⟨CP,CA,AH,E,((isNormal_opow one_lt_omega0).monotone le_self_add).trans Q⟩
  · rintro ⟨CP,CA,AH,E,Q⟩
    refine ⟨CP,CA,(one_lt_of_eps E).pos,AH,E,?_⟩
    rcases eq_zero_or_pos (logend c) with Z|Z
    · have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
      have W := moving_base_raw_eq E CP CA
      have Lt : (ω:O)^movingExp a c<muVal R a := Q.lt_of_ne fun Eq=>
        (terminal_limit_no_successor_grid hR AA E (moving_exp_limit E c) Eq)
          ⟨_,by rw [W,Z,add_zero]⟩
      obtain ⟨e,_,M⟩ := muVal_exists_opow hR AA E
      let F := (isNormal_opow one_lt_omega0).strictMono
      rw [arbMode,arbExp,admOffset,if_pos Z,modeExp,if_pos omega0_pos,zero_add,M]
      exact F.monotone (add_one_le_of_lt (F.lt_iff_lt.1 (Lt.trans_eq M)))
    · simpa only [arbMode,arbExp,admOffset,if_neg Z.ne',add_zero] using Q

theorem arb_host_closed {R : Rows} (hR : presents (·≤2) false R) (c : O) :
    ∀ δ : O,∀ {a : O},0<a → OuterHost c R a →
      (∀ z<a,∃ b,z<b ∧ b<a ∧ ArbHost c R δ b) → ArbHost c R δ a := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro a AP A C
    obtain ⟨b,_,BA,B⟩ := C 0 AP
    have DA := B.2.2.1.trans BA
    obtain ⟨CP,CA,AH,E,M⟩ := A
    refine ⟨CP,CA,DA,AH,E,?_⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with Z|⟨γ,rfl⟩|Lim
    · rw [Z]
      exact ((arb_base_iff hR).2 ⟨CP,CA,AH,E,M⟩).2.2.2.2.2
    · have A0 : OuterHost c R a := ⟨CP,CA,AH,E,M⟩
      have C0 : ∀ z<a,∃ b,z<b ∧ b<a ∧ ArbHost c R γ b := by
        intro z Z
        obtain ⟨b,ZB,BA,P0,C0,D0,BH,BE,Q⟩ := C z Z
        have L := (arbMode_next hR (δ:=γ) BH BE).1 (by rwa [←Order.succ_eq_add_one])
        exact ⟨b,ZB,BA,P0,C0,(Order.lt_succ γ).trans D0,BH,BE,L.le⟩
      have H := IH γ (Order.lt_succ γ) AP A0 C0
      rw [Order.succ_eq_add_one]
      apply (arbMode_next hR AH E).2
      apply (arb_host_overshoot_iff_all_room hR H).2
      intro r
      induction r using Ordinal.lt_wf.induction with
      | h r J =>
        intro RA
        rcases Ordinal.zero_or_succ_or_isSuccLimit r with U|⟨s,rfl⟩|L
        · rw [U]
          exact ArbRoom_zero hR AH E CP CA H.2.2.1 H.2.2.2.2.2
        · have SA := (Order.lt_succ s).trans RA
          rw [Order.succ_eq_add_one]
          refine arb_room_successor_of_cofinal hR H (J s (Order.lt_succ s) SA) ?_
          intro z Z
          obtain ⟨b,BZ,BA,P0,C0,D0,BH,BE,Q⟩ := C (max z s) (max_lt Z SA)
          have VS := (arbMode_next hR (δ:=γ) BH BE).1 (by rwa [←Order.succ_eq_add_one])
          exact ⟨b,(le_max_left z s).trans_lt BZ,BA,⟨P0,C0,(Order.lt_succ γ).trans D0,BH,BE,VS.le⟩,
            bandHigher_all_room hR BH BE P0 C0 ((Order.lt_succ γ).trans D0) VS
              ((le_max_right z s).trans_lt BZ)⟩
        · refine ⟨RA,?_⟩
          rw [(isNormal_add_right (arbCrest c R a γ)).apply_of_isSuccLimit L]
          exact Ordinal.iSup_le fun u=>(J u.1 u.2 (u.2.trans RA)).2
    · have W : ω≤δ := omega0_le_of_isSuccLimit Lim
      let F := fun r : O=>(ω:O)^(movingExp a c+r)
      have NF : IsNormal F := (isNormal_opow one_lt_omega0).comp (isNormal_add_right _)
      have G : arbMode c a δ=F δ := by
        rw [arbMode,arbExp,admOffset]
        split
        · rw [modeExp,if_neg W.not_gt]
        · rfl
      rw [G,NF.apply_of_isSuccLimit Lim]
      apply Ordinal.iSup_le
      intro u
      have D : u.1≤admOffset c u.1 := by
        unfold admOffset
        split
        · unfold modeExp
          split
          · exact (lt_add_one _).le
          · exact le_rfl
        · exact le_rfl
      exact (NF.monotone D).trans (IH u.1 u.2 AP ⟨CP,CA,AH,E,M⟩ (fun z Z=>by
        obtain ⟨b,BZ,BA,PC,CA,D,BH,BE,Q⟩ := C z Z
        exact ⟨b,BZ,BA,PC,CA,u.2.trans D,BH,BE,((arbMode_strict c b) u.2).le.trans Q⟩)).2.2.2.2.2

theorem moving_exp_succ (a c : O) : movingExp a (c+1)=movingExp a c+a := by
  rw [movingExp,movingExp,←add_assoc,mul_add,mul_one]

theorem outer_host_closed {R : Rows} (hR : presents (·≤2) false R) :
    ∀ (c : O) {a : O},0<a → a≤nativeChainIndex 1 →
      (∀ z<a,∃ b,z<b ∧ b<a ∧ OuterHost c R b) → OuterHost c R a := by
  intro c
  induction c using Ordinal.lt_wf.induction with
  | h c IH =>
    intro a AP AH Coh
    obtain ⟨b,_,BA,P,CA,_,_,_⟩ := Coh 0 AP
    have ACA := CA.trans BA
    have D : Diagonal R a := diagonal_closed hR AP AH (fun z Z=>by
      obtain ⟨b,BZ,BA,⟨BP,BC,BH,BE,Q⟩⟩ := Coh z Z
      have F : diagonalExp b≤movingExp b c := by
        rw [diagonalExp,cutExp,moving_exp_form]
        exact (add_le_add_iff_left _).2 ((mul_one b).symm.trans_le
          (mul_le_mul_right (one_le_iff_pos.2 BP) _))
      exact ⟨b,BZ,BA,BH,BE,(diagonal_power_eq BE).symm.trans_le
        (((isNormal_opow one_lt_omega0).monotone F).trans Q)⟩)
    have E := D.2.1
    refine ⟨P,ACA,AH,E,?_⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit c with rfl|⟨d,Y⟩|L
    · exact (lt_irrefl _ P).elim
    · have DC := (Order.lt_succ d).trans_eq Y
      have U : c=d+1 := Y.symm.trans (Order.succ_eq_add_one _)
      rcases eq_zero_or_pos d with rfl|DP
      · rw [U,zero_add,movingExp,mul_add,mul_one]
        exact (diagonal_power_eq E).trans_le D.2.2
      have C0 (z : O) (Z : z<a) : ∃ b,z<b ∧ b<a ∧ OuterHost d R b := by
        obtain ⟨b,ZB,BA,P,CB,BH,BE,Q⟩ := Coh z Z
        have L : movingExp b d≤movingExp b c := by
          rw [U,moving_exp_succ]
          exact le_self_add
        exact ⟨b,ZB,BA,DP,DC.trans CB,BH,BE,((isNormal_opow one_lt_omega0).monotone L).trans Q⟩
      have O0 := IH d DC AP AH C0
      let F := fun r : O=>(ω:O)^(movingExp a d+r)
      have NF : IsNormal F := (isNormal_opow one_lt_omega0).comp (isNormal_add_right _)
      rw [U,moving_exp_succ]
      change F a≤muVal R a
      rw [NF.apply_of_isSuccLimit (NativeMuFirstLevel.eps_limit E AP)]
      apply Ordinal.iSup_le
      intro u
      have R : u.1≤admOffset d u.1 := by
        unfold admOffset
        split
        · unfold modeExp
          split
          · exact (lt_add_one _).le
          · exact le_rfl
        · exact le_rfl
      have J := arb_host_closed hR d u.1 AP O0 (fun z Z=>by
        obtain ⟨b,ZB,BA,P,CB,BH,BE,Q⟩ := Coh (max z u.1) (max_lt Z u.2)
        have D0 := (le_max_right z u.1).trans_lt ZB
        have M : arbExp d b u.1≤movingExp b c := by
          rw [U,moving_exp_succ,arbExp]
          exact (add_le_add_iff_left _).2 (admOffset_lt BE D0).le
        exact ⟨b,(le_max_left _ _).trans_lt ZB,BA,DP,DC.trans CB,D0,BH,BE,
          ((isNormal_opow one_lt_omega0).monotone M).trans Q⟩)
      exact (NF.monotone R).trans J.2.2.2.2.2
    · let F := fun r : O=>(ω:O)^movingExp a r
      have NF : IsNormal F := (isNormal_opow one_lt_omega0).comp
        ((isNormal_mul_right AP).comp (isNormal_add_right ω))
      change F c≤muVal R a
      rw [NF.apply_of_isSuccLimit L]
      apply Ordinal.iSup_le
      intro u
      let d := max 1 u.1
      have DC : d<c := max_lt (by simpa only [zero_add] using L.add_one_lt L.pos) u.2
      have DP : 0<d := zero_lt_one.trans_le (le_max_left _ _)
      have F0 := IH d DC AP AH (fun z Z=>by
        obtain ⟨b,ZB,BA,P,BC,BH,BE,Q⟩ := Coh z Z
        have U : movingExp b d≤movingExp b c :=
          mul_le_mul_right ((add_le_add_iff_left _).2 DC.le) _
        exact ⟨b,ZB,BA,DP,DC.trans BC,BH,BE,((isNormal_opow one_lt_omega0).monotone U).trans Q⟩)
      exact (NF.monotone (le_max_right _ _)).trans F0.2.2.2.2

#print axioms arb_base_iff
#print axioms arb_host_closed
#print axioms outer_host_closed
end
end LogicUnity.CrossRepo.DotWilkenArbitraryBandClosed
