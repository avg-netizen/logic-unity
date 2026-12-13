import LogicUnity.Lanes.AstraA7.OrbitGap
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {w : World} {x y z : w.Ctx}

def ParentTest (w : World) : Check w := fun x b i E =>
  ∀ h D,w.top x<h → h<b → b+D.length=i → Block w x h b D → Red w x h b (D++E)

theorem join (q : Block w x h b D) (r : Moves w (ParentTest w) x b i E) (ad : b+D.length=i) :
    Block w x h b (D++E) := by
  have p := q.1
  refine ⟨by simp;omega,fun y f a=>?_⟩
  rw [tr_add]
  have m := r.map (a.inner (by omega))
  have hi := a.pos.trans a.lt
  have bi := (a.inner (by omega : b< i)).lt
  exact ⟨m.avoid hi bi (q.2 _ _ a).1 le_rfl (free_above a.pos _),
    (m.get hi bi).2 _ _ a.pos a.lt (by rw [tr_len,←a.add,ad]) (q.map a)⟩

theorem joinMany (q : Block w x h b D) (r : Moves w (ParentTest w) x b i E)
    (ad : b+D.length=i) (hi : w.top x<b) (n) : Block w x h b (D++copies i E n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact join ih (r.slide hi (by have := q.1;omega) _) (by rw [List.length_append,copies_len];omega)

theorem parent_rules (per : Persistent w) : Rules w (ParentTest w) := by
  constructor
  · intro x b i h D hh hb _ q
    have := w.high x
    apply Red.step
    intro U _ l v _
    exact ⟨_,read (by omega) l v,fun m=>⟨D,count m,by rw [count_eq],q⟩⟩
  intro x b i E e h D hh hb ad q
  apply Red.step
  intro U ctx l v s
  rw [←List.append_assoc] at v s
  obtain ⟨p,u,r⟩ := e (U++D) (per _ _ _ ctx (List.prefix_append ..))
    (by rw [List.length_append];omega) v s
  apply single _ (by rw [←List.append_assoc];exact u)
  intro m
  obtain ⟨F,n,a,y⟩ := r m
  exact ⟨_,by rw [a,List.append_assoc],joinMany q y ad (by omega) (n+1)⟩

theorem child (per : Persistent w) (q : Block w x h b D) (r : Block w x b i E)
    (ad : b+D.length=i) : Block w x h b (D++E) :=
  join q ⟨r.1,fun _ _ a=>⟨(r.2 _ _ a).1,(r.2 _ _ a).2 _ (parent_rules per)⟩⟩ ad

#print axioms join
#print axioms joinMany
#print axioms parent_rules
#print axioms child
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
