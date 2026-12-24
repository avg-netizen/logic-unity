
import LogicUnity.CrossRepo.DotIClosureSignedSpliceGainTrace
import LogicUnity.CrossRepo.DotIClosureShiftNativeAnchored

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureShiftNative DotIClosureLinked
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {b c q t u0 : Ω} {U : Ultrafilter (Ω→Ω)}
variable {W : List Ω} {l : ℕ} {w : (Ω→Ω)→Ω}

/-- Order cut of one escaping image value relative to the entire
eventual source embedding. The cut is chosen in the ordinary
well-order, not in an ill-founded ultrapower. -/
def GapCut (c q t : Ω) (U : Ultrafilter (Ω→Ω)) (w : (Ω→Ω)→Ω) : Prop :=
  t≤q ∧ (∀ z<t,∀ᶠ f in U.toFilter,spliceAt c id f z<w f) ∧
    ∀ z,t≤z→z≤q→∀ᶠ f in U.toFilter,w f<spliceAt c id f z

theorem gap_cut (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (roof : ∀ᶠ f in U.toFilter,w f<spliceAt c id f q)
    (escape : ∀ z<q,∀ᶠ f in U.toFilter,w f≠spliceAt c id f z) :
    ∃ t,GapCut c q t U w := by
  classical
  let X : Set Ω := {z|z≤q ∧ ∀ᶠ f in U.toFilter,w f<spliceAt c id f z}
  have ne : X.Nonempty := ⟨q,le_rfl,roof⟩
  let t := wellFounded_lt.min X ne
  have M : t∈X := wellFounded_lt.min_mem X ne
  refine ⟨t,M.1,?_,?_⟩
  · intro z zt
    have Z : ¬ (∀ᶠ f in U.toFilter,w f<spliceAt c id f z) :=
      fun J=>wellFounded_lt.not_lt_min X ⟨zt.le.trans M.1,J⟩ zt
    have K := (U.em (fun f=>w f<spliceAt c id f z)).resolve_left Z
    exact (K.and (escape z (zt.trans_le M.1))).mono fun _ ⟨lt,eq⟩=>
      (le_of_not_gt lt).lt_of_ne eq.symm
  intro z tz _
  rcases tz.eq_or_lt with eq|lt
  · subst z;exact M.2
  exact (M.2.and (splice_mono_event reg u v {t,z})).mono fun _ ⟨h,M⟩=>
    h.trans (M _ (by simp) _ (by simp) lt)

/-- A gap wholly in the fixed prefix has a limit cut; it cannot
hide at a discrete successor. -/
theorem fixed_gap_no_predecessor (G : GapCut c q t U w) (tc : t<c) :
    ∀ r,¬r⋖t := by
  intro r R
  obtain ⟨f,L,H⟩:=((G.2.1 r R.1).and (G.2.2 t le_rfl G.1)).exists
  have rc := R.1.trans tc
  simp [spliceAt,rc,tc] at L H
  exact R.2 L H

/-- An eventual escaped successful reply gives a single actual
selector whose relative source cut lies strictly above every
proper row point. -/
theorem reply_gap (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (E : EvReplyEscape c q U W l u0) :
    ∃ w : (Ω→Ω)→Ω, ∃ t,GapCut c q t U w ∧
      (∀ z∈W,z<t) ∧
      (∀ᶠ f in U.toFilter,ImageOneReply c q W l u0 (w f) f) := by
  classical
  obtain ⟨s,R,A,N⟩:=E
  let w (f : Ω→Ω) := if P : ∃ w,ImageOneReply c q W l u0 w f then P.choose else q
  have T : ∀ᶠ f in U.toFilter,ImageOneReply c q W l u0 (w f) f :=
    A.mono fun f h=>by simp only [w,dif_pos h];exact h.choose_spec
  have len : W.length=2*l := by have := s.1;simp at this;omega
  have roof : ∀ᶠ f in U.toFilter,w f<spliceAt c id f q :=
    T.mono fun f h=>((answer_one_iff (by simpa using len :
      (W.map (spliceAt c id f)).length=2*l)).mp h.1).2.1
  have escape (z) (zq : z<q) : ∀ᶠ f in U.toFilter,w f≠spliceAt c id f z :=
    ((N {z} (by simpa)).and T).mono fun f ⟨K,J⟩ e=>
      K _ J (e.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
  obtain ⟨t,G⟩:=gap_cut reg u v roof escape
  refine ⟨w,t,G,?_,T⟩
  intro z hz
  by_contra! tz
  have zq : z≤q := by
    obtain ⟨f,J,M⟩:=(T.and (splice_mono_event reg u v (W++[q]).toFinset)).exists
    have v : spliceAt c id f z<spliceAt c id f q :=
      (((answer_one_iff (by simpa using len :
        (W.map (spliceAt c id f)).length=2*l)).mp J.1).1 _ (List.mem_map_of_mem hz)).trans
      ((answer_one_iff (by simpa using len :
        (W.map (spliceAt c id f)).length=2*l)).mp J.1).2.1
    by_contra! qz
    exact v.asymm (M _ (List.mem_toFinset.mpr (by simp)) _ (List.mem_toFinset.mpr (List.mem_append_left _ hz)) qz)
  obtain ⟨f,J,K⟩:=(T.and (G.2.2 z tz zq)).exists
  exact K.asymm (((answer_one_iff (by simpa using len :
    (W.map (spliceAt c id f)).length=2*l)).mp J.1).1 _ (List.mem_map_of_mem hz))

#print axioms gap_cut
#print axioms fixed_gap_no_predecessor
#print axioms reply_gap
end LogicUnity.CrossRepo.DotIClosureSignedSplice
