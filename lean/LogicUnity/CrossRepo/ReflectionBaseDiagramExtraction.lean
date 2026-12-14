import LogicUnity.CrossRepo.ReflectionBaseExtraction
import LogicUnity.CrossRepo.ReflectionDiagramRecursion

/-! The necessity direction applies to the full canonical diagram
system: its images never exceed the earlier source cap. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.BaseExtraction

open DiagramRecursion BaseConstruction

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

theorem diagram_ordered : OrderedTriples (system : Sys Ω) := by
  intro x y z f
  have inc := (fact_shape (show Fact [x,y,z] 1 from f)).1.1
  exact ⟨(List.pairwise_iff_getElem.mp inc 0 1 (by simp) (by simp) (by decide)),
    (List.pairwise_iff_getElem.mp inc 1 2 (by simp) (by simp) (by decide))⟩

theorem diagram_bounded : BoundedTriples (system : Sys Ω) := by
  intro x y z f F before
  obtain ⟨h,hb,hm,hf,hp,hk⟩ := reflect_fact_bounded [x,y] z 1 f F before
  have xy := (diagram_ordered f).1
  refine ⟨h,hb,hm,?_,fun hy => hp 0 x y rfl rfl hy,?_⟩
  · intro w hw wx
    exact hf w hw (by simp; exact ⟨wx,wx.trans xy⟩)
  · intro p hp q hq r hr old
    exact hk [p,q,r] 1 old (by
      intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl <;> assumption)

end LogicUnity.CrossRepo.ReflectionCertificates.BaseExtraction

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.BaseExtraction.diagram_bounded
