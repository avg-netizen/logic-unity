import LogicUnity.Lanes.AstraA7.ParamRead
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {w : World} {x y z : w.Ctx}

/-- Quantifying over all maps forces unused names out of the support.
Move such a name into the forbidden gap of a shifted block. -/
theorem Moves.avoid {A : Check w} (q : Moves w A x i j E) (hi : w.top x< i) (ij : i<j)
    (cc : Clear h b D) (bi : b≤ i)
    (free : ∀ a,h<a → a<b → 3<a ∧
      ∀ f : ℕ → ℕ,(∀ u,u≠a → f u=u) → w.mor x x f) : Clear h b (D++E) := by
  apply clear_add cc (q.get hi ij).1 bi (by omega)
  intro t ht a ha _
  by_contra! bad
  obtain ⟨aa,r⟩ := free a bad.1 bad.2
  let f := fun u => if u=a then i+1 else if u<j then u else u+1
  have eq : f i=i := by simp [f,show i≠a by omega,ij]
  have top : f j=j+1 := by simp [f,show j≠a by omega]
  have low (u) (le : u≤3) : f u=u := by simp [f,show u≠a by omega,show u<j by omega]
  let g := fun u => if u=a then i+1 else u
  have m : w.mor x x g := r g (by intro u ne;simp [g,ne])
  have fix : w.mor x x (sh j 1) := w.fix fun u le=>if_pos (by omega)
  have rel : w.mor x x f := by
    rw [show f=g ∘ sh j 1 by funext u;simp [sh,g,f];split_ifs <;> omega]
    exact w.comp fix m
  have k : Map w x x i j f := by
    refine ⟨⟨low,by omega,?_⟩,rel,by omega,by omega⟩
    intro u le
    rw [top]
    simp [f,show u≠a by omega,show ¬u<j by omega]
  have mm : mapRow f t ∈ tr f E := List.mem_map_of_mem ht
  have n := ((q.2 x f k).1 _ mm).1 (f a) (List.mem_map_of_mem ha)
  rw [eq,top,show f a=i+1 by simp [f]] at n
  omega

theorem free_above (hh : w.top x<h) (b) :
    ∀ a,h<a → a<b → 3<a ∧ ∀ f : ℕ → ℕ,(∀ u,u≠a → f u=u) → w.mor x x f := by
  have := w.high x
  exact fun a _ _=>⟨by omega,fun f e=>w.fix fun u _=>e u (by omega)⟩

theorem free_level (l : Level w) :
    ∀ a,l.h<a → a<l.b → 3<a ∧ ∀ f : ℕ → ℕ,(∀ u,u≠a → f u=u) → w.push.mor l l f := by
  intro a ha ab
  have := l.bc
  exact ⟨(free_above l.hh _ a ha ab).1,fun f e=>
    ⟨(free_above l.hh _ a ha ab).2 f e,e _ (by omega),e _ (by omega),e _ (by omega)⟩⟩

#print axioms Moves.avoid
#print axioms free_above
#print axioms free_level
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param

