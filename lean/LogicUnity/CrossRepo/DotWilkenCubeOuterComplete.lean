import LogicUnity.CrossRepo.DotWilkenCubeOuterLocation
import LogicUnity.CrossRepo.DotWilkenCubeOuterExact
import LogicUnity.CrossRepo.DotWilkenCubeInnerOuterCut

/-! Exact comparison for every proper positive-outer quaternary coordinate. -/
namespace LogicUnity.CrossRepo.DotWilkenCubeOuterComplete
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenCubeOuterRaw DotWilkenCubeOuterRoom DotWilkenCubeOuterBadge
open DotWilkenCubeOuterLocation DotWilkenCubeOuterExact DotWilkenCubeOuterArithmetic
open DotWilkenCubeInnerOuterCut (cubeOuterVertex cubeOuter_eq below_cube_outer_vertex cubeOuterVertex_lt)
open WilkenLocation (Agreement ExactWall grid_of_cap)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
noncomputable section
set_option maxHeartbeats 4800000

theorem q_outer_native_exact {R : Rows} (hR : presents (·≤2) false R)
    {c δ i : O} (CP : 0<c) (B : qOuterPlane c δ i≤nativeChainIndex 1)
    (C : c<qOuterPlane c δ i) (D : δ<qOuterPlane c δ i) (I : i<qOuterPlane c δ i) :
    let a := qOuterPlane c δ i
    muVal R a=qArbMode c a δ ∧ lhVal a=qArbCrest c R a δ+lhVal (qArbResid c δ)+lhVal (logend i) := by
  let a := qOuterPlane c δ i
  have H := q_outer_admitted hR CP B C D
  obtain ⟨T⟩ := all_q_outer_markers hR CP (C.trans_le B |>.trans (nativeChainIndex_lt_A 1))
    (D.trans_le B |>.trans (nativeChainIndex_lt_A 1))
  let f := qOuterPlane c δ
  have N := qOuterPlane_normal c δ
  have T0 : c≤qOuterTower c 0 :=
    (FiniteArityVeblen.sec_props 1 DotWilkenQuaternaryCubeArithmetic.cube_family_normal
      (one_lt_of_eps (DotWilkenQuaternaryCubeArithmetic.cube_family_eps 0)).pos c).2.2.2
  have C0 : c≤f 0 := by
    rcases eq_zero_or_pos δ with rfl|P
    · change c≤qOuterPlane c 0 0
      rw [qOuterPlane_fun,veblenWith_zero]
      exact T0
    · have J := veblenWith_veblenWith_of_lt (qOuterTower_normal c) P (0:O)
      rw [veblenWith_zero] at J
      exact T0.trans (((qOuterTower_normal c).monotone zero_le).trans_eq
        (J.trans (congrFun (qOuterPlane_fun c δ).symm 0)))
  have Help {g : O→O} (G : IsNormal g) {j : O} (J : g j=a) (Ja : j<a)
      (L : logend j=logend i) (Above : ∀ x,c<g x) (GRange : ∀ x,g x∈Set.range f)
      (Forward : ∀ b<a,QArbHost c R δ b→b∈Set.range g) :
      muVal R a=qArbMode c a δ ∧ lhVal a=qArbCrest c R a δ+lhVal (qArbResid c δ)+lhVal (logend i) := by
    have X := exact_q_outer_phase_at_proper_index hR T G J Ja H Forward
      (fun x Dx Hx=>(q_outer_phase_iff hR (Hx.trans B) CP (Above x) Dx).2 (GRange x))
    rwa [L] at X
  rcases C0.lt_or_eq with C1|C1
  · exact Help N rfl I rfl (fun j=>C1.trans_le (N.monotone zero_le)) (fun x=>⟨x,rfl⟩)
      (fun b L J=>(q_outer_phase_iff hR (L.le.trans B) J.1 J.2.1 J.2.2.1).1 J)
  · have Ip : 0 < i := by
      apply pos_iff_ne_zero.2
      intro J
      exact C.ne (C1.trans (congrArg f J.symm))
    obtain ⟨j,J⟩ := exists_add_of_le (one_le_iff_pos.2 Ip)
    let g := fun x : O=>f (1+x)
    apply Help (N.comp (isNormal_add_right 1)) (congrArg f J.symm)
      (le_add_self.trans_lt (J.symm.trans_lt I)) (by rw [J,DotWilkenFinitePlanesWall.logend_one_add])
    · intro x
      exact C1.trans_lt (N.strictMono (zero_lt_one.trans_le le_self_add))
    · exact fun x=>⟨1+x,rfl⟩
    · intro b L Q
      obtain ⟨k,K⟩ := (q_outer_phase_iff hR (L.le.trans B) Q.1 Q.2.1 Q.2.2.1).1 Q
      have P : 0 < k := N.strictMono.lt_iff_lt.1 (C1.symm.trans_lt (Q.2.1.trans_eq K.symm))
      obtain ⟨x,X⟩ := exists_add_of_le (one_le_iff_pos.2 P)
      exact ⟨x,(congrArg f X.symm).trans K⟩

theorem q_outer_agreement_iff_residuals {R : Rows} (hR : presents (·≤2) false R)
    {c δ i : O} (CP : 0<c) (B : qOuterPlane c δ i<nativeChainIndex 1)
    (C : c<qOuterPlane c δ i) (D : δ<qOuterPlane c δ i) (I : i<qOuterPlane c δ i) :
    Agreement R (qOuterPlane c δ i) ↔
      lhVal (qArbResid c δ)+lhVal (logend i)=
      (trackingPair [] (qArbResid c δ)).total+(trackingPair [] (logend i)).total := by
  let a := qOuterPlane c δ i
  obtain ⟨Q,U⟩ := q_outer_native_exact hR CP B.le C D I
  obtain ⟨M,T⟩ := q_outer_repaired_wall CP (B.trans_eq HeightChainUpper.host) C D I
  have G := grid_of_cap hR B (qOuterPlane_eps c δ i) (Q.trans M.symm)
  have V := G.2.2 (qArbMode c a δ) Q.ge
  constructor
  · intro H
    have W := H.2.2.2
    rw [U,T,qArbCrest,V,M,add_assoc _ (lhVal _),add_assoc _ (trackingPair [] _).total] at W
    exact add_left_cancel W
  · intro W
    refine ⟨G.1,G.2.1,G.2.2,?_⟩
    rw [U,T,qArbCrest,V,M,add_assoc _ (lhVal _),add_assoc _ (trackingPair [] _).total,W]

theorem q_outer_agreement_of_earlier {R : Rows} (hR : presents (·≤2) false R)
    {c δ i : O} (CP : 0<c) (B : qOuterPlane c δ i<nativeChainIndex 1)
    (C : c<qOuterPlane c δ i) (D : δ<qOuterPlane c δ i) (I : i<qOuterPlane c δ i)
    (Earlier : ∀ b<qOuterPlane c δ i,ExactWall b) : Agreement R (qOuterPlane c δ i) :=
  (q_outer_agreement_iff_residuals hR CP B C D I).2
    (congrArg₂ (·+·) (Earlier _ (qArbResid_lt (qOuterPlane_eps c δ i) C D))
      (Earlier _ ((logend_le_self _).trans_lt I)))

theorem first_outer_vertex_eq : cubeOuterVertex=qOuterPlane 1 0 0 := cubeOuter_eq 0

theorem first_outer_vertex_agreement {R : Rows} (hR : presents (·≤2) false R) :
    Agreement R cubeOuterVertex := by
  have X := first_outer_vertex_eq
  have E := qOuterPlane_eps 1 0 0
  rw [X]
  apply q_outer_agreement_of_earlier hR one_pos (X ▸ cubeOuterVertex_lt) (one_lt_of_eps E)
    (one_lt_of_eps E).pos (one_lt_of_eps E).pos
  exact fun b B=>(below_cube_outer_vertex hR b (B.trans_eq X.symm)).2.1

theorem through_first_outer_vertex {R : Rows} (hR : presents (·≤2) false R) :
    ∀ a≤cubeOuterVertex,kappaVal R a=fixedOps.kappa [] a ∧ ExactWall a ∧ (IsEps a→Agreement R a) := by
  intro a H
  rcases H.lt_or_eq with B|rfl
  · exact below_cube_outer_vertex hR a B
  · have X := first_outer_vertex_agreement hR
    exact ⟨X.1,X.2.2.2,fun _=>X⟩

#print axioms q_outer_native_exact
#print axioms q_outer_agreement_iff_residuals
#print axioms through_first_outer_vertex
end
end LogicUnity.CrossRepo.DotWilkenCubeOuterComplete

