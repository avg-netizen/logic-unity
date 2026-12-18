import LogicUnity.CrossRepo.DotWilkenHeightRelativeLaws

namespace LogicUnity.CrossRepo.DotLinkSixElementaryCuts
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 Pull Cof rel1_spec rel2_spec)
open DotWilkenHeight (relative_first_between relative_first_trans)

/-- The two finite-diagram consequences of elementary initial segments
in one ambient order, expanded by the predicate of incoming first-row
edges at its upper endpoint. -/
structure CutTransfer (ρ ambient a : O) : Prop where
  bound : a≤ambient
  pull : Pull ρ (rel1 ρ) (rel2 ρ) a ambient
    (fun y z=>rel1 ρ y ambient → rel1 ρ z ambient)
  cof : ∀ X Y : Finset O, (∀ x∈X,x<a) → (∀ y∈Y,y<a) →
    (Cof ρ (rel1 ρ) (rel2 ρ) X Y a ↔ Cof ρ (rel1 ρ) (rel2 ρ) X Y ambient)

theorem cut_first {ρ ambient a : O} (H : CutTransfer ρ ambient a) :
    rel1 ρ a ambient := by
  refine rel1_spec.2 ⟨H.bound,?_⟩
  intro X Y xa ya cl
  obtain ⟨f,F,fxy,fb,_⟩ := H.pull X Y xa ya cl
  exact ⟨f,F,fxy,fb,fun _ _=>trivial⟩

/-- Two cuts of the same expanded ambient structure form a true
relative second-row edge. The ambient predicate suffices for the
linked pull because it restricts to the smaller endpoint predicate. -/
theorem cut_second {ρ ambient a b : O} (p : 0<ρ)
    (A : CutTransfer ρ ambient a) (B : CutTransfer ρ ambient b) (ab : a≤b) :
    rel2 ρ a b := by
  refine rel2_spec.2 ⟨ab,?_,?_⟩
  · intro X Y xa ya _ _ _ co
    exact (B.cof X Y (fun x hx=>(xa x hx).trans_le ab)
      (fun y hy=>(ya y hy).trans_le ab)).2 ((A.cof X Y xa ya).1 co)
  · intro X Y xa ya cl
    obtain ⟨f,F,fxy,fb,side⟩ := A.pull X Y xa
      (fun y hy=>⟨(ya y hy).1,(ya y hy).2.trans_le B.bound⟩) cl
    refine ⟨f,F,fxy,fb,fun y hy R=>?_⟩
    exact relative_first_between (fb y hy).le A.bound
      (side y hy (relative_first_trans p R (cut_first B)))

#print axioms cut_first
#print axioms cut_second
end LogicUnity.CrossRepo.DotLinkSixElementaryCuts
