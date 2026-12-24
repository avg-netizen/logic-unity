
import LogicUnity.CrossRepo.DotIClosureSignedSpliceGapCut

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureShiftNative DotIClosureLinked
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {c q t u0 : Ω} {U : Ultrafilter (Ω→Ω)}
variable {W : List Ω} {l : ℕ} {w : (Ω→Ω)→Ω}

/-- In a fixed-prefix gap the lower Answer at the limit cut is
genuine, not missing. Its proper row is fixed, the actual image
lower Answers recur at that cut, and their non-Suitable shape
gives the native lower fact there. Only the full completion can
remain unstable. -/
theorem fixed_gap_answer (E : EvReplyEscape c q U W l u0)
    (G : GapCut c q t U w) (row : ∀ z∈W,z<t)
    (J : ∀ᶠ f in U.toFilter,ImageOneReply c q W l u0 (w f) f)
    (tc : t<c) (tq : t<q) :
    Answer (BelowR Fact q) (W++[q]) l [u0] [t] ∧
    (∀ᶠ f in U.toFilter,¬ImageOneReply c q W l u0 t f) := by
  classical
  obtain ⟨s,R,A,N⟩:=E
  have len : W.length=2*l := by have := s.1;simp at this;omega
  have wide := s.2
  have i : l<W.length := by omega
  have j : 0<(W.drop l).length := by simp [len];omega
  have mp : W[l]'i∈(W++[q]).drop l := by
    rw [List.drop_append_of_le_length (by omega)]
    apply List.mem_append_left
    have eq : (W.drop l)[0]'j=W[l]'i := List.getElem_drop ..
    exact eq ▸ List.getElem_mem j
  have ut : u0<t := ((R.2.2 u0 (by simp)).2 _ mp).trans (row _ (List.getElem_mem i))
  have fixW (f : Ω→Ω) : W.map (spliceAt c id f)=W :=
    (List.map_congr_left (g:=id) (fun z hz=>if_pos ((row _ hz).trans tc))).trans (List.map_id _)
  have fixU (f : Ω→Ω) : spliceAt c id f u0=u0 := if_pos (ut.trans tc)
  have D (f : Ω→Ω) (P : ImageOneReply c q W l u0 (w f) f) :
      Fact (truncPair W l u0++[w f]) (l+1) := by
    have A := (answer_one_iff (by simpa using len : (W.map (spliceAt c id f)).length=2*l)).mp P.1
    rw [←truncPair_append]
    simpa only [fixW f,fixU f] using A.2.2
  have recu : Recurs t (truncPair W l u0) (l+1) := by
    intro F lo
    have L : ∀ᶠ f in U.toFilter,∀ z∈F,z<w f := by
      apply (eventually_all_finset F).mpr
      intro z hz
      exact (G.2.1 _ (lo _ hz)).mono fun f Q=>by
        have zc := (lo _ hz).trans tc
        simpa only [spliceAt,if_pos zc,id] using Q
    have H : ∀ᶠ f in U.toFilter,w f < t :=
      (G.2.2 _ le_rfl G.1).mono fun f Q=>by simpa only [spliceAt,if_pos tc,id] using Q
    obtain ⟨f,P,h,k⟩:=(J.and (H.and L)).exists
    exact ⟨_,h,k,D _ P⟩
  have sz : (truncPair W l u0).length=2*l+1 := truncPair_len len
  have lower := recu.nonsuitable (fun H=>by have := H.1;simp [sz] at this;omega)
  refine ⟨(answer_one_iff len).mpr ⟨row,tq,by rw [truncPair_append]; exact lower⟩,?_⟩
  exact (N {t} (by simpa using tq)).mono fun f H C=>H _ C
    (by rw [Finset.image_singleton,Finset.mem_singleton,spliceAt,if_pos tc];rfl)

#print axioms fixed_gap_answer
end LogicUnity.CrossRepo.DotIClosureSignedSplice
