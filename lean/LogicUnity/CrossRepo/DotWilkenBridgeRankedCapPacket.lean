import LogicUnity.CrossRepo.DotWilkenBridgeRankedCapPressure
import LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakNormalize

namespace LogicUnity.CrossRepo.DotWilkenBridgeRankedCapPacket
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan
open DotWilkenBridgeLimitWeakNormalize DotWilkenBridgeLimitCapMarker
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2700000

def CapPacket (R : Rows) (Y Z : Finset O) (x t : O) : Prop :=
  ∃ y z s d p, BeyondCyclePat R x y z s d ∧ d < p ∧ p < t ∧ R 2 x p ∧ R 1 p t ∧ R 1 x t ∧
    ∃ f : O→O, SeedMap R Y f ∧ (∀ u∈Y,p < f u ∧ f u ≤ t) ∧
      ∃ g : O→O, SeedMap R Z g ∧ ∀ u∈Z,x < g u ∧ g u ≤ t

theorem reflect_ranked_packet {R : Rows} (hR : presents (·≤2) false R)
    {a t L : O} {Y Z : Finset O} (H : R 1 a L) (T : t < L) (J : ∃ x,0 < x ∧ CapPacket R Y Z x t) :
    ∃ e < a,∃ x,0 < x ∧ CapPacket R Y Z x e := by
  obtain ⟨x,X,y,z,s,d,p,F,DP,PT,RP,RE,RT,f,FY,Q,g,FZ,Q₀⟩ := J
  let D : Finset O := {0,x,y,z,s,d,p,t}
  let S := (D ∪ Y.image f) ∪ Z.image g
  have incl {u : O} (U : u∈D) : u∈S :=
    Finset.mem_union_left _ (Finset.mem_union_left _ U)
  have mem0 : (0:O)∈S := incl (by simp [D])
  have memx : x∈S := incl (by simp [D])
  have memy : y∈S := incl (by simp [D])
  have memz : z∈S := incl (by simp [D])
  have mems : s∈S := incl (by simp [D])
  have memd : d∈S := incl (by simp [D])
  have memp : p∈S := incl (by simp [D])
  have memt : t∈S := incl (by simp [D])
  have fS (u) (U : u∈Y) : f u∈S := Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ U))
  have gS (u) (U : u∈Z) : g u∈S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ U)
  have DL (u : O) (U : u∈D) : u < L := by
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at U
    have D0 := DP.trans (PT.trans T)
    have S1 := F.2.2.2.1.trans D0
    have Z1 := F.2.2.1.trans S1
    have Y1 := F.2.1.trans Z1
    rcases U with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact X.trans (F.1.trans Y1)
    · exact F.1.trans Y1
    · exact Y1
    · exact Z1
    · exact S1
    · exact D0
    · exact PT.trans T
    · exact T
  have SL (u : O) (U : u∈S) : u < L := by
    simp only [S,Finset.mem_union,Finset.mem_image] at U
    rcases U with (U|⟨u,U,rfl⟩)|⟨u,U,rfl⟩
    · exact DL _ U
    · exact (Q u U).2.trans_lt T
    · exact (Q₀ u U).2.trans_lt T
  obtain ⟨h,C,HA,HL⟩ := covering_lt_of_rowOne hR H SL
  have h0 := (HL _ mem0).antisymm zero_le
  have hx : 0 < h x := by simpa only [h0] using C.1 _ mem0 _ memx X
  have M {u v : O} (U : u∈S) (V : v∈S) (L : u ≤ v) : h u ≤ h v := by
    rcases L.lt_or_eq with J|rfl
    · exact (C.1 _ U _ V J).le
    · exact le_rfl
  refine ⟨h t,HA _ memt,h x,hx,h y,h z,h s,h d,h p,?_,C.1 _ memd _ memp DP,C.1 _ memp _ memt PT,
    C.2.2 _ memx _ memp RP,C.2.1 _ memp _ memt RE,C.2.1 _ memx _ memt RT,
    h∘f,⟨?_,?_,?_⟩,?_,h∘g,⟨?_,?_,?_⟩,?_⟩
  · exact ⟨C.1 _ memx _ memy F.1,C.1 _ memy _ memz F.2.1,C.1 _ memz _ mems F.2.2.1,
      C.1 _ mems _ memd F.2.2.2.1,C.2.2 _ memx _ memy F.2.2.2.2.1,
      C.2.2 _ memx _ memz F.2.2.2.2.2.1,C.2.2 _ memx _ memd F.2.2.2.2.2.2.1,
      C.2.1 _ memy _ mems F.2.2.2.2.2.2.2⟩
  · intro u U v V L
    exact C.1 _ (fS u U) _ (fS v V) (FY.1 u U v V L)
  · intro u U v V L R
    exact C.2.1 _ (fS u U) _ (fS v V) (FY.2.1 u U v V L R)
  · intro u U v V L R
    exact C.2.2 _ (fS u U) _ (fS v V) (FY.2.2 u U v V L R)
  · intro u U
    exact ⟨C.1 _ memp _ (fS u U) (Q u U).1,M (fS u U) memt (Q u U).2⟩
  · intro u U v V L
    exact C.1 _ (gS u U) _ (gS v V) (FZ.1 u U v V L)
  · intro u U v V L R
    exact C.2.1 _ (gS u U) _ (gS v V) (FZ.2.1 u U v V L R)
  · intro u U v V L R
    exact C.2.2 _ (gS u U) _ (gS v V) (FZ.2.2 u U v V L R)
  · intro u U
    exact ⟨C.1 _ memx _ (gS u U) (Q₀ u U).1,M (gS u U) memt (Q₀ u U).2⟩

theorem ranked_packet_normalizes {R : Rows} (hR : presents (·≤2) false R)
    {η guard x t : O} {Y Z : Finset O} (ηP : 0 < η) (ηG : η ≤ guard) (ηA : guard+1 < A)
    (TH : t < nativeChainIndex 1) (X : 0 < x) (H : CapPacket R Y Z x t)
    (RankY : SeedRank R Y (lhVal η)) (RankZ : SeedRank R Z (lhVal (guard+1))) :
    ∃ b < t,guard < b ∧ b ≤ nativeChainIndex 1 ∧ IsEps b ∧ rankedIndex b η ≤ muVal R b := by
  obtain ⟨y,z,s,d,p,F,DP,PT,RP,RE,RT,f,FY,Q,g,FZ,Q₀⟩ := H
  obtain ⟨N⟩ := normalized_layer_fan hR TH X (show GridFan R x y z s 0 d from F)
    (DP.trans PT).le RT
  let b := N.a
  let k := N.shift
  let ξ := N.ξ
  let v := nuVal R b ξ
  obtain ⟨BH,E,Cut⟩ := N.phase
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  have bp := b1.pos
  have L := N.local_iso
  have XD := (F.1.trans (F.2.1.trans (F.2.2.1.trans F.2.2.2.1))).le
  have XP := XD.trans_lt DP
  have XT := (XP.trans PT).le
  have RP0 : R 2 v (p-k) := by
    change R 2 (nuVal R N.a N.ξ) (p-N.shift)
    rw [N.start]
    exact (L x p le_rfl XT XP.le PT.le).2.2.2 RP
  have PE := (L p t XP.le PT.le XT le_rfl).1.2 PT
  have RE0 := (L p t XP.le PT.le XT le_rfl).2.1.2 RE
  have DP0 := (L d p XD (DP.trans PT).le XP.le PT.le).1.2 DP
  have PP := ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi N.admitted).1 RP0)
  obtain ⟨j,P0⟩ := on_grid (native_kappa_gt_one hR AA E).pos
    (nuVal_mem_nuSet hR b1 AA bi N.admitted).2.1 PP.2 (in_bar_lower PP.1)
  have P0' : p-k=v+b*j := by rwa [K] at P0
  have Lower := fan_top_grid_lower hR AA E N.admitted N.fan
  change v+kappaVal R b*(phaseExp b 0+1) ≤ d-k at Lower
  rw [K] at Lower
  have J0 : b*ω < j := by
    have Q := (add_lt_add_iff_left v).1 ((Lower.trans_lt DP0).trans_eq P0')
    have J := (mul_lt_mul_iff_right₀ bp).1 Q
    have C : b*ω < phaseExp b 0 := by
      simpa only [phaseExp,Nat.cast_zero,add_zero] using (lt_add_one (b*ω))
    exact (C.trans (lt_add_one (phaseExp b 0))).trans J
  have FZ' := seed_map_through_local_chart L FZ (fun u U=>⟨(Q₀ u U).1.le,(Q₀ u U).2⟩)
  have gp (u) (U : u∈Z) : 0 < g u-k := zero_le.trans_lt
    ((L x (g u) le_rfl XT (Q₀ u U).1.le (Q₀ u U).2).1.2 (Q₀ u U).1)
  have GD (u) (U : u∈Z) : g u-k ≤ t-k := L.le (Q₀ u U).1.le (Q₀ u U).2 le_rfl
  have D0 := RankZ _ FZ' gp _ GD
  have βB : guard < b := by
    by_contra! N'
    exact (lhVal_strictMono (N'.trans_lt (lt_add_one guard)) ηA).not_ge (D0.trans N.endpoint)
  have FY' := seed_map_through_local_chart L FY (fun u U=>⟨XP.le.trans (Q u U).1.le,(Q u U).2⟩)
  have FP (u) (U : u∈Y) : p-k < f u-k ∧ f u-k ≤ t-k := by
    exact ⟨(L p (f u) XP.le PT.le (XP.le.trans (Q u U).1.le) (Q u U).2).1.2 (Q u U).1,
      L.le (XP.le.trans (Q u U).1.le) (Q u U).2 le_rfl⟩
  exact ⟨b,N.base_lt,βB,BH,E,rank_pressure_forces_ranked_index hR BH E ηP (ηG.trans_lt βB) Cut N.admitted
    J0 PE N.endpoint RE0 P0 RP0 FY' FP RankY⟩

#print axioms reflect_ranked_packet
#print axioms ranked_packet_normalizes
end
end LogicUnity.CrossRepo.DotWilkenBridgeRankedCapPacket
