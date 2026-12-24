import LogicUnity.CrossRepo.DotIClosureFanBasicJump

namespace LogicUnity.CrossRepo.DotIClosureLinked
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {reg : Reg Ω} {d p q b x : Ω} {xs : List Ω} {l : ℕ} {Y B : ℕ→Ω}

/-- For the *actual* cofinal gap matrix, the depth-zero limit failure
forces one finite support defeating every candidate's attempted
positive lowering of the limiting pin. If Basic holds at the limit,
the genuine negative singleton induction instead begins with a request. -/
theorem matrix_dichotomy (m : ReplyMatrix reg d p xs l x q b Y B) :
    (∃ F : Finset Ω,(∀ z∈F,z<q) ∧
      ∀ i,¬Fact [B i,b,q] 1 ∧
        ∀ f, PosCopy (B i) (F∪(xs.take l++[x]++xs.drop l).toFinset∪{b}) f →
          f b=B i → ∃ z∈F,q≤f z) ∨
    (Basic (BelowR Fact q) q (extendPair xs l x b++[q]) (l+1) ∧
      ∃ a,ReqAt (extendPair xs l x b++[q]) (l+1) [a] ∧
        ∀ y,Answer (BelowR Fact q) (extendPair xs l x b++[q]) (l+1) [a] [y] →
          BadOne q (extendPair (extendPair xs l x b) (l+1) a y) (l+2)) := by
  classical
  let W := xs.take l++[x]++xs.drop l
  have eq (z : Ω) : extendPair xs l x z=W++[z] := rfl
  have len := m.test.size
  have wide := m.test.wide
  have lenW : W.length+1=2*(l+1) := by
    have e:=extendPair_len (a:=x) (b:=b) len
    rw [eq] at e
    simpa using e
  have ne : W≠[] := by intro h;simp [h] at lenW;omega
  have endpoint := ((answer_one_iff len).mp m.endpoint).2.2
  rw [eq] at endpoint
  have wlt : ∀ z∈W,z<b := fun _ j=>before_last endpoint _ j
  have sh : ShapedFacts.Shape (W++[b]++[q]) (l+1) := by
    have hh := fact_shape endpoint
    refine ⟨List.pairwise_append.mpr ⟨hh.1,by simp,?_⟩,hh.2.1,?_⟩
    · intro z i y j
      rw [List.mem_singleton.mp j]
      rcases List.mem_append.mp i with t|t
      · exact (wlt _ t).trans m.inside
      exact (List.mem_singleton.mp t).trans_lt m.inside
    simp;omega
  by_cases bad : Basic (BelowR Fact q) q (extendPair xs l x b++[q]) (l+1)
  · refine Or.inr ⟨bad,?_⟩
    have k := BadOne.complete m.absent
    cases k with
    | basic no=>exact (no bad).elim
    | ask s r k=>exact ⟨_,r,k⟩
  left
  have k : ¬Basic (BelowR Fact q) q (W++[b]++[q]) (l+1) := by rwa [←eq]
  obtain ⟨F,low,fail⟩:=basic_jump_support (by omega : 3≤l+1) lenW ne m.inside wlt sh k
  refine ⟨F,low,?_⟩
  intro i
  have r := m.test.lower_reply reg (m.levels i).1.le (m.correct i)
  have good := (fact_unfold (c:=q) (by simp) r.2).1
  change Basic (BelowR Fact q) q (extendPair xs l x (B i)++[q]) (l+1) at good
  rw [eq] at good
  have below : ∀ z∈W,z<B i := by
    have t := ((answer_one_iff len).mp r.1).2.2
    rw [eq] at t
    exact before_last t
  have no := fail _ (m.bounded i) below good
  refine ⟨?_,no⟩
  intro h
  let H := F∪W.toFinset∪{b}
  have lowH : ∀ z∈H,z<q := by
    intro z j
    rcases Finset.mem_union.mp j with u|u
    · rcases Finset.mem_union.mp u with v|v
      · exact low _ v
      exact (wlt _ (List.mem_toFinset.mp v)).trans m.inside
    exact (Finset.mem_singleton.mp u).trans_lt m.inside
  obtain ⟨f,pos,val,bd⟩:=(triple_iff (m.bounded i) m.inside).mp h H (by simp [H]) lowH
  obtain ⟨z,j,no⟩:=no f pos val
  exact no.not_gt (bd _ (by simp [H,j]))

#print axioms matrix_dichotomy
end LogicUnity.CrossRepo.DotIClosureLinked
