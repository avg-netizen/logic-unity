
import LogicUnity.CrossRepo.DotIClosureSignedSpliceDownReach

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureEdgeLifetime
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {a b c q : Ω} {xs : List Ω} {l k : ℕ} {U : Ultrafilter (Ω→Ω)}
variable {F : Finset Ω}

theorem high_multiple_pin (T : Fact xs l)
    (hd : xs.head?=some b) (pos : 0<k) (len : k*l+2≤xs.length) :
    Pin b (xs[k*l]'(by omega)) := by
  have ne : xs≠[] := by intro e;simp [e] at len
  have R := multiple_triple T (List.getLast?_eq_some_getLast ne) pos len
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
  rw [hd] at R
  exact ⟨_,R⟩

/-- Actual downward mixed failures with an external proper label
and a crossed complete stride pivot force eventual PINNING of the
threshold by its downward images. Both sign directions are covered,
and the whole signed-limit copy support remains in the statement. -/
theorem down_mixed_pinning (u : BlockSplit reg b c U)
    (v : SignedLimit b S U) (ab : a<b)
    (down : ∀ z<c,∀ᶠ f in U.toFilter,f z<b)
    (hd : xs.head?=some b) (len : l+2≤xs.length)
    (external : q∈xs.dropLast) (qS : S≤q)
    (pos : 0<k) (idx : k*l+2≤xs.length)
    (high : c≤xs[k*l]'(by omega))
    (C : ∀ᶠ f in U.toFilter,Changed c xs l id f) :
    Reach b S ∧ (∀ᶠ f in U.toFilter,Pin (f b) b) := by
  classical
  have bS := u.lt.trans u.internal
  have cq := u.internal.le.trans qS
  by_cases T : Fact xs l
  · have R := down_true_reach reg v ab bS u.lt down len hd external qS T
    exact ⟨R,down_eventually_pinned reg u v down R ⟨_,high,high_multiple_pin T hd pos idx⟩⟩
  have G : ∀ᶠ f in U.toFilter,Fact (xs.map (spliceAt c id f)) l :=
    C.mono fun f N=>Classical.byContradiction
      (fun Q=>N ⟨fun h=>(T h).elim,fun h=>(Q h).elim⟩)
  have R := down_gain_reach reg v bS u.lt cq len hd external qS G
  obtain ⟨f,T',hf⟩:=(G.and (u.high _ high)).exists
  have hdf : (xs.map (spliceAt c id f)).head?=some b := by simp [List.head?_map,hd,spliceAt,u.lt]
  have P := high_multiple_pin T' hdf pos (by simpa using idx)
  rw [List.getElem_map,spliceAt,if_neg (not_lt.mpr high)] at P
  exact ⟨R,down_eventually_pinned reg u v down R ⟨_,hf,P⟩⟩

/-- Such actual pinned images are cofinal strictly below b, so
a first or sparse head cannot witness this downward defect. -/
theorem pinned_image_cofinal (v : SignedLimit b S U)
    (K : ∀ᶠ f in U.toFilter,Pin (f b) b) :
    ∀ t<b,∃ r,t<r ∧ r<b ∧ Pin r b := by
  intro t tb
  obtain ⟨f,P,e,h⟩:=(K.and ((v.fix_before reg tb).and (v.preserve_lt reg tb))).exists
  exact ⟨f b,e.symm.trans_lt h,P.lt,P⟩

theorem pinned_image_not_sparse (v : SignedLimit b S U)
    (K : ∀ᶠ f in U.toFilter,Pin (f b) b) : ¬Sparse b := by
  classical
  rintro ⟨L,low,N⟩
  rcases L.eq_empty_or_nonempty with e|ne
  · obtain ⟨f,P⟩:=K.exists
    obtain ⟨z,T⟩:=P
    exact N _ (triple_shape T).1 (by simp [e]) z T
  obtain ⟨r,lr,rb,P⟩:=pinned_image_cofinal reg v K _ (low _ (L.max'_mem ne))
  obtain ⟨z,T⟩:=P
  exact N r rb (fun x hx=>(L.le_max' _ hx).trans_lt lr) z T

#print axioms high_multiple_pin
#print axioms down_mixed_pinning
#print axioms pinned_image_cofinal
#print axioms pinned_image_not_sparse
end LogicUnity.CrossRepo.DotIClosureSignedSplice
