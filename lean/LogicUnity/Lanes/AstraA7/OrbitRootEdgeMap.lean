import LogicUnity.Lanes.AstraA7.OrbitColumnRibbon

/-! Named predecessor obligations reduce to two rooted
chains and the restored base edge. The number of live
names does not occur in the proof. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

variable {Z : Pat} {B : List ℕ} {a : ℕ} {f : ℕ→ℕ}

theorem Edges.drop (H : List ℕ) (r : Edges Z a (H++B)) : Edges Z a B := by
  induction H with
  | nil => exact r
  | cons u H ih => exact ih r.2

theorem Edges.predecessor_mem (e : Edges Z a B) {j : ℕ} (m : j∈B) :
    predecessor Z j∈a::B := by
  induction B with
  | nil => contradiction
  | cons u B ih =>
    rcases List.mem_cons.mp m with rfl|m
    · rw [e.1]
      cases B <;> simp
    · have old := ih e.2 m
      simp only [List.mem_cons] at old ⊢
      exact old.imp_right Or.inr

theorem Edges.map_equality (e : Edges Z a B) (r : Edges Z (f a) (B.map f)) :
    ∀ x∈B,predecessor Z (f x)=f (predecessor Z x) := by
  induction B with
  | nil => simp
  | cons u B ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · rw [e.1]
      have ok := r.1
      change predecessor Z (f x)=(B.map f).headD (f a) at ok
      rw [ok]
      cases B <;> rfl
    · exact ih e.2 r.2 _ m

theorem named_of_rooted_edges {t : Row×ℕ} {l o : Site}
    (image : CapMap t l.c=o.c) (image_b : CapMap t l.b=o.b)
    (old : predecessor Z l.c=l.b) (new : predecessor Z o.c=o.b)
    (e : Edges Z l.c B) (r : Edges Z o.c (B.map (CapMap t)))
    (fitB : Admitted t l.b) (fit : ∀ y∈l.c::B,Admitted t y) :
    NamedStops t Z (l.c::B) := by
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · rw [old,image,image_b,new]
    exact ⟨fitB,le_rfl⟩
  · exact ⟨fit _ (e.predecessor_mem m),(e.map_equality (image.symm ▸ r) x m).le⟩

#print axioms named_of_rooted_edges
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
