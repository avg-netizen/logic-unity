import LogicUnity.CrossRepo.WilkenLocationReflect

/-!
# The successor recurrence and closure of the diagonal carriers
-/

namespace LogicUnity.CrossRepo.WilkenLocation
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

theorem wall_index_successor_iff_cofinal {R : Rows} (hR : presents (·≤2) false R)
    {a δ x : O} (T : Marker R δ) (good : RegularBelow R a) (M : Host R δ a) (X : x<a) (Base : logend δ≤x) :
    Room R a δ (kappaVal R (x+1)) ↔
      ∀ z<a,∃ b,z<b ∧ b<a ∧ Host R δ b ∧ Room R b δ (kappaVal R x) := by
  have AA := M.2.1.trans_lt (nativeChainIndex_lt_A 1)
  have Lim := NativeMuFirstLevel.eps_limit M.2.2.1 (one_lt_of_eps M.2.2.1).pos
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR M.2.1 M.2.2.1
  have XX := X.trans AA
  have LX := (lhVal_lt_kappaVal_of_lt hR X AA).trans_eq K
  rw [kappaVal_succ hR ((Lim.add_one_lt X).trans AA)]
  have FL : lhVal (logend δ)≤lhVal x := by
    rcases Base.lt_or_eq with F|F
    · exact (lhVal_strictMono F XX).le
    · rw [F]
  constructor
  · intro R z Z
    obtain ⟨b,Bz,Ba,B,Room⟩ := room_successor_reflects hR T good M (lhVal_mem XX) FL R z Z
    exact ⟨b,Bz,Ba,B,room_mono Room (kappaVal_le_lhVal hR XX)⟩
  · intro C
    have donors (z s : O) (za : z<a) (sr : s≤lhVal x) :
        ∃ b,z<b ∧ b<a ∧ Host R δ b ∧ Room R b δ s := by
      obtain ⟨b,Z,B,H,T⟩ := C z za
      have XB := (le_kappaVal hR XX).trans_lt T.1
      exact ⟨b,Z,B,H,room_mono ((room_at_kappa_iff_wall hR H XB).1 T) sr⟩
    have Lower (s : O) : s≤lhVal x → Room R a δ s := by
      induction s using Ordinal.lt_wf.induction with
      | h s IH =>
        intro sr
        rcases Ordinal.zero_or_succ_or_isSuccLimit s with rfl|⟨c,rfl⟩|Lim
        · exact room_zero hR M.2.1 M.2.2.1 M.1 M.2.2.2
        · have U : c≤lhVal x := (Order.lt_succ c).le.trans sr
          simpa only [Order.succ_eq_add_one] using room_successor_of_cofinal hR M
            (IH c (Order.lt_succ c) U) (fun z Z=>donors z c Z U)
        · refine ⟨sr.trans_lt LX,?_⟩
          rw [(isNormal_add_right (crest R a δ)).apply_of_isSuccLimit Lim]
          exact Ordinal.iSup_le fun q=>(IH q.1 q.2 (q.2.le.trans sr)).2
    exact room_successor_of_cofinal hR M (Lower _ le_rfl) (fun z Z=>donors z _ Z le_rfl)

theorem exp_succ (δ : O) : modeExp (δ+1) = modeExp δ+1 := by
  unfold modeExp
  rcases lt_or_ge δ ω with W|W
  · rw [if_pos W,if_pos (isSuccLimit_omega0.add_one_lt W)]
  · rw [if_neg W.not_gt,if_neg (W.trans (lt_add_one δ).le).not_gt]

theorem next_iff_strict {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) :
    mode a (δ+1)≤muVal R a ↔ mode a δ<muVal R a := by
  refine ⟨((mode_strict a) (lt_add_one δ)).trans_le,?_⟩
  intro LT
  obtain ⟨e,_,U⟩ := muVal_exists_opow hR (AH.trans_lt (nativeChainIndex_lt_A 1)) E
  have Z : diagonalExp a+modeExp δ<e :=
    (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (LT.trans_eq U)
  rw [mode,exp_succ,←add_assoc,U]
  exact (isNormal_opow one_lt_omega0).monotone (add_one_le_of_lt Z)

theorem mode_zero (a : O) : mode a 0 = diagonalNext a := by
  rw [mode,modeExp,if_pos omega0_pos,zero_add,diagonalNext]

theorem diagonal_of_host {R : Rows} {δ a : O} (H : Host R δ a) : Diagonal R a := by
  have V : diagonalPower a ≤ mode a δ := (isNormal_opow one_lt_omega0).monotone le_self_add
  exact ⟨H.2.1,H.2.2.1,(diagonal_power_eq H.2.2.1).symm.trans_le (V.trans H.2.2.2)⟩

theorem diagonal_closed {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AP : 0<a) (AH : a≤nativeChainIndex 1)
    (C : ∀ z<a,∃ b,z<b ∧ b<a ∧ Diagonal R b) : Diagonal R a := by
  have S0 : PhaseCycle R 0 a := phase_cycle_closed hR 0 AP AH (by
    intro z Z
    obtain ⟨b,ZB,BA,H⟩ := C z Z
    have L : phaseExp b 0≤cutExp b b := by
      simp only [phaseExp,cutExp,Nat.cast_zero,add_zero]
      exact (add_le_add_iff_left _).2 (one_lt_of_eps H.2.1).le
    exact ⟨b,ZB,BA,H.1,H.2.1,((isNormal_opow one_lt_omega0).monotone L).trans
      ((diagonal_power_eq H.2.1).trans_le H.2.2)⟩)
  have E := S0.2.1
  have W : (ω:O)<a := by
    have Y := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps E)
    rwa [opow_one,E] at Y
  refine ⟨AH,E,?_⟩
  have Lim := NativeMuFirstLevel.eps_limit E AP
  have N : IsNormal (mixedIndex a) :=
    (isNormal_opow one_lt_omega0).comp (isNormal_add_right (a*ω))
  rw [←diagonal_power_eq E]
  change mixedIndex a a≤muVal R a
  rw [N.apply_of_isSuccLimit Lim]
  apply Ordinal.iSup_le
  intro u
  let γ := max ω u.1
  have G : γ<a := max_lt W u.2
  have T : MixedHost R γ a := mixed_host_closed hR γ (le_max_left _ _) AP AH (by
    intro z Z
    obtain ⟨b,B,BA,H⟩ := C (max z γ) (max_lt Z G)
    have GB := (le_max_right z γ).trans_lt B
    have L : mixedIndex b γ ≤ diagonalPower b :=
      (isNormal_opow one_lt_omega0).monotone ((add_le_add_iff_left _).2 GB.le)
    exact ⟨b,(le_max_left z γ).trans_lt B,BA,GB,H.1,H.2.1,
      L.trans ((diagonal_power_eq H.2.1).trans_le H.2.2)⟩)
  exact (N.monotone (le_max_right _ _)).trans T.2.2.2

#print axioms wall_index_successor_iff_cofinal
#print axioms exp_succ
#print axioms next_iff_strict
#print axioms mode_zero
#print axioms diagonal_of_host
#print axioms diagonal_closed
end
end LogicUnity.CrossRepo.WilkenLocation
