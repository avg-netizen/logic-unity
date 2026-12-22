import LogicUnity.CrossRepo.DotWilkenQuartExactNative

namespace LogicUnity.CrossRepo.DotWilkenQuartExactProper
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenLeadingInnerMode DotWilkenLeadingInnerMarker
open DotWilkenLeadOrderArithmetic DotWilkenLeadOrderLocation
open DotWilkenQuartExactNative (exact_leading_phase_at_proper_index)
open RnTernaryVeblen (F F_normal F_pos)
open FiniteArityVeblen (sec_props)
noncomputable section
set_option maxHeartbeats 8500000

theorem quart_params_le_start (k c δ : O) : max k c ≤ quartPhase k c δ 0 := by
  have K0 : k ≤ quartBase k 0 := (sec_props 2 F_normal F_pos k).2.2.2
  have C0 : c ≤ quartOuter k c 0 :=
    (sec_props 1 (quart_base_normal k) (quart_base_pos k) c).2.2.2
  have L : quartBase k 0 ≤ quartOuter k c 0 := by
    have Q := RnSmallVeblenOrdinal.sec_le_of_le 1 (quart_base_normal k) (quart_base_pos k) (zero_le : 0 ≤ c) 0
    change quartOuter k 0 0 ≤ quartOuter k c 0 at Q
    rwa [quart_outer_zero] at Q
  have U : quartOuter k c 0 ≤ quartPhase k c δ 0 := by
    rcases eq_zero_or_pos δ with rfl|P
    · rw [quart_phase_fun,veblenWith_zero]
    · have J := veblenWith_veblenWith_of_lt (quart_outer_normal k c) P (0:O)
      rw [veblenWith_zero] at J
      exact ((quart_outer_normal k c).monotone zero_le).trans_eq
        (J.trans (congrFun (quart_phase_fun k c δ).symm 0))
  exact (max_le (K0.trans L) C0).trans U

theorem quart_native_exact {R : Rows} (hR : presents (· ≤ 2) false R)
    {k c δ i : O} (K2 : (2:O) ≤ k) (B : quartPhase k c δ i ≤ nativeChainIndex 1)
    (K : k < quartPhase k c δ i) (C : c < quartPhase k c δ i)
    (D : δ < quartPhase k c δ i) (I : i < quartPhase k c δ i) :
    let a := quartPhase k c δ i
    muVal R a=leadingMode a k c δ ∧ lhVal a=leadingCrest k c R a δ+lhVal (leadingResid k c δ)+lhVal (logend i) := by
  let a := quartPhase k c δ i
  have H := quart_admitted hR K2 B K C D
  have KP : 0 < k := (by norm_num : (0:O) < 2).trans_le K2
  obtain ⟨T⟩ := all_leading_markers hR KP (K.trans_le B |>.trans (nativeChainIndex_lt_A 1))
    (C.trans_le B |>.trans (nativeChainIndex_lt_A 1)) (D.trans_le B |>.trans (nativeChainIndex_lt_A 1))
  let f := quartPhase k c δ
  have N := quart_phase_normal k c δ
  have C0 : max k c ≤ f 0 := quart_params_le_start k c δ
  have Help {g : O→O} (G : IsNormal g) {j : O} (J : g j=a) (Ja : j < a)
      (L : logend j=logend i) (Above : ∀ x,max k c < g x) (GRange : ∀ x,g x∈Set.range f)
      (Forward : ∀ b < a,LeadingHost k c R δ b→b∈Set.range g) :
      muVal R a=leadingMode a k c δ ∧ lhVal a=leadingCrest k c R a δ+lhVal (leadingResid k c δ)+lhVal (logend i) := by
    have X := exact_leading_phase_at_proper_index hR T G J Ja H Forward
      (fun x Dx Hx=>(quart_native_phase_iff hR (Hx.trans B) K2
        ((le_max_left k c).trans_lt (Above x)) ((le_max_right k c).trans_lt (Above x)) Dx).2 (GRange x))
    rwa [L] at X
  rcases C0.lt_or_eq with C1|C1
  · exact Help N rfl I rfl (fun j=>C1.trans_le (N.monotone zero_le)) (fun x=>⟨x,rfl⟩)
      (fun b L J=>(quart_native_phase_iff hR (L.le.trans B) J.1 J.2.1 J.2.2.1 J.2.2.2.1).1 J)
  · have Ip : 0 < i := by
      apply pos_iff_ne_zero.2
      intro J
      exact (max_lt K C).ne (C1.trans (congrArg f J.symm))
    obtain ⟨j,J⟩ := exists_add_of_le (one_le_iff_pos.2 Ip)
    let g := fun x : O=>f (1+x)
    apply Help (N.comp (isNormal_add_right 1)) (congrArg f J.symm)
      (le_add_self.trans_lt (J.symm.trans_lt I)) (by rw [J,DotWilkenFinitePlanesWall.logend_one_add])
    · intro x
      exact C1.trans_lt (N.strictMono (zero_lt_one.trans_le le_self_add))
    · exact fun x=>⟨1+x,rfl⟩
    · intro b L Q
      obtain ⟨s,S⟩ := (quart_native_phase_iff hR (L.le.trans B) Q.1 Q.2.1 Q.2.2.1 Q.2.2.2.1).1 Q
      have P : 0 < s := N.strictMono.lt_iff_lt.1 (C1.symm.trans_lt ((max_lt Q.2.1 Q.2.2.1).trans_eq S.symm))
      obtain ⟨x,X⟩ := exists_add_of_le (one_le_iff_pos.2 P)
      exact ⟨x,(congrArg f X.symm).trans S⟩

#print axioms quart_native_exact
end
end LogicUnity.CrossRepo.DotWilkenQuartExactProper
