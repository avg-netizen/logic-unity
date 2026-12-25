import LogicUnity.CrossRepo.DotRankRelativeMacroRootUnits
import LogicUnity.CrossRepo.DotRankMovingHeaderD2Reduction

/-! Keep several independent donor projections in one sampled world.
No equality of their sites is imposed: each certified concrete
literal interval and its own moving names survive the projection. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

def dotProductWorld (w v:World):World where
  Ctx:=w.Ctx×v.Ctx
  top x:=max (w.top x.1) (v.top x.2)
  real x P:=w.real x.1 P ∧ v.real x.2 P
  mor x y f:=w.mor x.1 y.1 f ∧ v.mor x.2 y.2 f
  high x:=(w.high x.1).trans (le_max_left _ _)
  fix:=fun h=>⟨w.fix fun u hu=>h u (hu.trans (le_max_left _ _)),v.fix fun u hu=>h u (hu.trans (le_max_right _ _))⟩
  comp:=fun a b=>⟨w.comp a.1 b.1,v.comp a.2 b.2⟩

theorem dot_product_per {w v:World} (pw:Persistent w) (pv:Persistent v):
    Persistent (dotProductWorld w v) := by
  intro x U P h pre
  exact ⟨pw _ _ _ h.1 pre,pv _ _ _ h.2 pre⟩

theorem dot_product_left {w v:World} (x:w.Ctx) (y:v.Ctx):
    View w x (dotProductWorld w v) (x,y) := by
  refine ⟨fun a b=>a=b.1,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ b rfl;exact le_max_left _ _
  · rintro _ b P rfl h;exact h.1
  · rintro _ b c f rfl m;exact ⟨c.1,m.1,rfl⟩

theorem dot_product_right {w v:World} (x:w.Ctx) (y:v.Ctx):
    View v y (dotProductWorld w v) (x,y) := by
  refine ⟨fun a b=>a=b.2,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ b rfl;exact le_max_right _ _
  · rintro _ b P rfl h;exact h.2
  · rintro _ b c f rfl m;exact ⟨c.2,m.2,rfl⟩

#print axioms dot_product_left
#print axioms dot_product_right
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
