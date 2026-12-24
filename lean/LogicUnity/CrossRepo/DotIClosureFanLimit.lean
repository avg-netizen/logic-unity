import LogicUnity.CrossRepo.DotIClosureFanPeak

namespace LogicUnity.CrossRepo.DotIClosureLinked
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {P : Ω→Prop} {t c a q : Ω} {W xs : List Ω} {m l : ℕ}

/-- All finite reflection tests below a genuine limit roof fit at
some earlier roof in a cofinal family with a fixed proper prefix. -/
theorem reflection_limit (nonempty : ∃ b<t,P b)
    (cof : ∀ r<t,∃ b<t,r<b ∧ P b)
    (h : ∀ b<t,P b→Fact (W++[b]) m) :
    Refl (BelowR Fact t) W t m := by
  classical
  intro F low
  obtain ⟨b,bt,p,fit⟩ : ∃ b<t,P b ∧ ∀ x∈F,x<b := by
    by_cases e : F.Nonempty
    · obtain ⟨b,bt,h,p⟩:=cof (F.max' e) (low _ (F.max'_mem e))
      exact ⟨b,bt,p,fun x i=>(F.le_max' x i).trans_lt h⟩
    · obtain ⟨b,bt,p⟩:=nonempty
      exact ⟨b,bt,p,fun x i=>(e ⟨x,i⟩).elim⟩
  have w := (fact_unfold (c:=b) (by simp) (h b bt p)).1.2.1
  rw [List.dropLast_concat] at w
  obtain ⟨f,k,fix,pin,pos⟩:=w F fit
  refine ⟨f,k,fix,pin,?_⟩
  intro ys n h onF
  have hb : BelowR Fact b ys n :=
    ⟨h.1,fun y e=>fit _ (onF _ (List.mem_of_getLast? e))⟩
  obtain ⟨r,l⟩:=pos ys n hb onF
  exact ⟨r,fun y e=>(l y e).trans bt⟩

theorem even_roof_limit (wide : 4≤m) (len : W.length+1=2*m)
    (nonempty : ∃ b<t,P b) (cof : ∀ r<t,∃ b<t,r<b ∧ P b)
    (h : ∀ b<t,P b→Fact (W++[b]) m) :
    Fact (W++[t]) m := by
  obtain ⟨b,bt,p⟩:=nonempty
  have sh := fact_shape (h b bt p)
  have ss : ShapedFacts.Shape (W++[t]) m := by
    refine ⟨List.pairwise_append.mpr ⟨(List.pairwise_append.mp sh.1).1,by simp,?_⟩,?_⟩
    · intro x i y j
      rw [List.mem_singleton.mp j]
      exact ((List.pairwise_append.mp sh.1).2.2 _ i b (by simp)).trans bt
    exact ⟨sh.2.1,by simpa using sh.2.2⟩
  exact fact_of_basic (c:=t) (by simp) ⟨ss,by
    rw [List.dropLast_concat]
    exact reflection_limit (P:=P) ⟨b,bt,p⟩ cof h,by omega⟩
    (by intro s;have := s.1;simp at this;omega)

/-- At the least unbounded limit of valid singleton replies, the
limit is itself a valid native answer whenever it lies below the roof.
Only the final completed-row height can jump. -/
theorem peak_answer (w : 3≤l) (len : xs.length=2*l) (tc : t<c)
    (peak : HeightPeak (fun b=>Answer (BelowR Fact c) (xs++[c]) l [a] [b])
      (fun b n=>OneDepth c n (extendPair xs l a b) (l+1)) q t) :
    Answer (BelowR Fact c) (xs++[c]) l [a] [t] := by
  let P := fun b=>Answer (BelowR Fact c) (xs++[c]) l [a] [b]
  let W := xs.take l ++ [a] ++ xs.drop l
  have eq (b : Ω) : extendPair xs l a b=W++[b] := rfl
  have lenW : W.length+1=2*(l+1) := by
    have h := extendPair_len (a:=a) (b:=a) len
    rw [eq] at h
    simpa using h
  obtain ⟨b,bt,h,_⟩:=peak.unbounded 0
  refine (answer_one_iff len).mpr ⟨fun x j=>(((answer_one_iff len).mp h).1 _ j).trans bt,tc,?_⟩
  rw [eq]
  refine even_roof_limit (P:=P) (by omega) lenW ⟨b,bt,h⟩ ?_ ?_
  · intro r rt
    obtain ⟨b,bt,rb,h,_⟩:=peak.tail r rt 0
    exact ⟨b,bt,rb,h⟩
  · intro b bt h
    rw [←eq]
    exact ((answer_one_iff len).mp h).2.2

#print axioms reflection_limit
#print axioms even_roof_limit
#print axioms peak_answer
end LogicUnity.CrossRepo.DotIClosureLinked
