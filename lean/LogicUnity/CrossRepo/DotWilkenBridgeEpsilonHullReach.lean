import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullWalls

namespace LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullReach
open Ordinal Order
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_between rel1_le rel1_laws rel1_refl proper_rel1_dvd)
open RnKappaIndex (root root_mem root_min root_le)
open RnCarlsonRecurrence (exists_add_opow_last)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RelativeMinShift
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open NativeMuFirstLevel
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgeRelativeKappaLast
open DotWilkenBridgeEpsilonHullWalls

noncomputable section
set_option maxHeartbeats 850000

theorem wall_below_principal {a x h : O} (A : (ω:O)^a=a) (X : x<(ω:O)^h)
    (B : (ω:O)^h≤nextEps a) : relativeWallIndex a x<(ω:O)^h := by
  by_cases Z : x=0
  · have ap : 0<a := by rw [←A]; exact opow_pos _ omega0_pos
    rw [Z,relativeWall_lt_base A ap]
    exact opow_pos _ omega0_pos
  · have H := wall_preserves_head_interval A (X.trans_le B)
    exact H.trans_le ((isNormal_opow one_lt_omega0).monotone
      (add_one_le_of_lt ((opow_lt_opow_iff_right one_lt_omega0).1 ((opow_log_le_self _ Z).trans_lt X))))

/-- Below the next epsilon, every nonzero relative component has a
width strictly smaller than its own root. This permits well-founded
recursion on actual row-one targets, not just on formal expressions. -/
theorem relative_width_lt_root {a i : O} (A : (ω:O)^a=a) (I : i<nextEps a) (P : 0 < i) :
    relativeWallIndex a i-relKappa a i<relKappa a i := by
  obtain ⟨u,e,E,_⟩ := exists_add_opow_last _ P
  let p : O := (ω:O)^e
  have PP : Wilken2021.IsAddPrincipal p := ⟨isPrincipal_add_omega0_opow _,(opow_pos _ omega0_pos).ne'⟩
  have Pc : p<nextEps a := le_add_self.trans_lt (E.symm.trans_lt I)
  have K := relativeKappa_add_principal A PP (E.symm.trans_lt I)
  have ap := (addIndec_of_eps A).pos
  have pk : p≤relKappa a i := le_add_self.trans_eq (K.symm.trans (congrArg (relKappa a) E.symm))
  have kp : 0<relKappa a i := (opow_pos e omega0_pos).trans_le pk
  have W := relativeWall_add A (E.symm.trans_lt I)
  change relativeWallIndex a (u+p)=relativeWallIndex a u+relativeWallIndex a p at W
  rcases lt_trichotomy p a with L|J|L
  · rw [relativeWall_lt_base A L,←K] at W
    rw [E,W,Ordinal.sub_eq_zero_iff_le.2 le_rfl]
    exact (congrArg (relKappa a) E ▸ kp)
  · have Jw : relativeWallIndex a p=p := by simpa only [J] using wall_mark A
    rw [Jw,←K] at W
    rw [E,W,Ordinal.sub_eq_zero_iff_le.2 le_rfl]
    exact (congrArg (relKappa a) E ▸ kp)
  · have h : a<e := (opow_lt_opow_iff_right one_lt_omega0).1
      (by simpa only [A] using L)
    have eP : e-a<p := by
      have le := Ordinal.right_le_opow e one_lt_omega0
      apply (Ordinal.sub_le_self _ _).trans_lt
      refine lt_of_le_of_ne le ?_
      intro Ee
      exact Pc.not_ge ((nextEps_le_of_lt_eps h Ee.symm).trans_eq Ee)
    have B := wall_below_principal A eP Pc.le
    have Q : relativeWallIndex a p=p+relativeWallIndex a (e-a) := wall_pow A h.le Pc
    rw [Q,←add_assoc,←K] at W
    rw [E,W,Ordinal.add_sub_cancel]
    exact (B.trans_le pk).trans_eq (congrArg (relKappa a) E)

theorem initial_root {a x : O} (A : (ω:O)^a=a) (X : x<nextEps a) :
    ∃ i < nextEps a, relKappa a i≤x ∧ x≤relativeWallIndex a i := by
  have ap := (addIndec_of_eps A).pos
  let u := root (rel1 a) x
  obtain ⟨i,I,H⟩ := exists_isKappaIndex_of_min1 (root_min (rel1_laws ap) x)
  have U : u≤x := root_le (rel1_laws ap) x
  have J := I.trans_lt (U.trans_lt X)
  have K : relKappa a i=u := relKappa_eq_of_isKappaIndex H
  have B := (has_below_nextEps (addIndec_of_eps A) (nextEps_spec a) J).2
  refine ⟨i,J,K.trans_le U,(relLh_spec ap B).2 ?_⟩
  rw [K]
  exact root_mem (rel1_laws ap) x

theorem initial_reach_iff {a i x y : O} (A : (ω:O)^a=a) (I : i<nextEps a)
    (L : relKappa a i≤x) (X : x≤relativeWallIndex a i) (Y : x≤y) :
    rel1 a x y ↔ y≤relativeWallIndex a i ∧
      (x=relKappa a i ∨ rel1 a (x-relKappa a i) (y-relKappa a i)) := by
  let u := relKappa a i
  let w := relativeWallIndex a i
  have ap := (addIndec_of_eps A).pos
  obtain ⟨H,B⟩ := has_below_nextEps (addIndec_of_eps A) (nextEps_spec a) I
  have W : RnKappaIndex.IsLh (rel1 a) u w := relLh_spec ap B
  have U : rel1 a u x := rel1_between L X W.1
  have uy : u≤y := L.trans Y
  by_cases F : x=u
  · have J : rel1 a x y ↔ y≤w := ⟨fun E=>W.2 (F ▸ E),fun E=>F.symm ▸ rel1_between uy E W.1⟩
    exact J.trans ⟨fun E=>⟨E,Or.inl F⟩,And.left⟩
  · have ux : u<x := L.lt_of_ne (Ne.symm F)
    have D : a∣u := proper_rel1_dvd ap ux U
    have dp : 0<x-u := pos_iff_ne_zero.2 (fun N=>ux.not_ge (Ordinal.sub_eq_zero_iff_le.1 N))
    have S := (min1_shift ap D (relKappa_min1 H) (y-u) (x-u) dp).1
    rw [Ordinal.add_sub_cancel_of_le L,Ordinal.add_sub_cancel_of_le uy] at S
    exact ⟨fun E=>⟨W.2 ((rel1_laws ap).trans U E),Or.inr (S.1 E)⟩,
      fun E=>S.2 (E.2.resolve_left F)⟩

theorem within_initial_offset_decreases {a i x y : O} (A : (ω:O)^a=a) (I : i<nextEps a)
    (X : relKappa a i<x) (XY : x≤y) (Y : y≤relativeWallIndex a i) :
    y-relKappa a i<y := by
  have ap := (addIndec_of_eps A).pos
  have I0 : 0 < i := by
    apply pos_iff_ne_zero.2
    intro E
    subst i
    rw [relKappa_zero] at X
    unfold relativeWallIndex at Y
    rw [relKappa_zero,relLh_zero ap] at Y
    exact X.not_ge (XY.trans Y)
  have H := relative_width_lt_root A I I0
  exact ((Ordinal.sub_le.2 (Y.trans_eq (Ordinal.add_sub_cancel_of_le (X.le.trans (XY.trans Y))).symm)).trans_lt H).trans (X.trans_le XY)

#print axioms relative_width_lt_root
#print axioms initial_reach_iff
#print axioms within_initial_offset_decreases
end
end LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullReach
