import LogicUnity.Lanes.AstraA7.OrbitCuts
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {l o : Site} {z : Deck}
variable {L : List ℕ}

theorem levels.source (y : levels n l L S) (m : i∈L) :
    l.c< i ∧ ∃ A,A <+: S ∧ l.c+A.length=i ∧ Rich l A := by
  induction n generalizing L S with
  | zero => rw [y.1] at m;contradiction
  | succ n ih =>
    cases L with
    | nil => exact False.elim y
    | cons c L =>
      obtain ⟨h,_,A,B,rfl,e,t,q⟩ := y
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨h,A,List.prefix_append ..,e,t.rich⟩
      exact ih (q.more e t) m

/-- Expose a block at k aiming at j. The next row may depend on
the whole saved block. -/
def Bound (n : ℕ) : Env
  | l,k::j::L,S => l.c<k ∧ (∀ a∈j::L,a<k) ∧ ∃ A D,S=A++D ∧ l.c+A.length=k ∧
      levels n l (j::L) A ∧ Block arena l j k D
  | _,_,_ => False

theorem Allows.bind (q : Allows (Bound n) l (k::j::L) i T)
    (d : Block arena l j k D) (ad : k+D.length=i) :
    Allows (levels n) l (j::L) k (D++T) := by
  have := d.1
  refine ⟨by simp;omega,fun o f a t h low S e y=>?_⟩
  rw [tr_add,←List.append_assoc]
  have u : f k+D.length=f i := by rw [←t.add,ad]
  have hj := (levels.source y (show f j∈(j::L).map f by simp)).1
  have jk := low _ (List.mem_cons_self ..)
  have r := d.map (show Map arena l o j k f from ⟨t,a,hj,jk⟩)
  exact q.2 _ _ a (t.after (by omega)) (by omega)
    (by intro x m;rcases List.mem_cons.mp m with rfl|m;omega;have := low _ m;omega)
    _ (by rw [List.length_append,tr_len];omega)
    ⟨h,by simpa using low,_,_,rfl,e,y,r⟩

theorem bound_usable (n) : Usable (push (Bound n)) := by
  constructor
  · intro l L S y
    cases L with
    | nil => exact False.elim y
    | cons i L =>
      obtain ⟨_,_,_,_,rfl,e,t,q⟩ := y
      match L with
      | [] | [_] => exact False.elim t
      | k::j::L =>
        obtain ⟨_,_,A,D,rfl,d,k',z⟩ := t
        rw [List.append_assoc]
        exact ((q.bind z (by rw [List.length_append] at e;omega)).more d k').rich
  intro l L S i T q ad k
  cases L with
  | nil => exact False.elim k
  | cons c L =>
    obtain ⟨h,b,A,B,rfl,e,y,s⟩ := k
    exact ⟨h,b,A,B++T,List.append_assoc ..,e,y,q.join s (by rw [List.length_append] at ad;omega)⟩

theorem Bound.extend (y : Bound n l (k::j::L) S) (ad : l.c+S.length=i)
    (q : Allows (Bound n) l (k::j::L) i T) : Rich l (S++T) := by
  obtain ⟨_,_,A,D,rfl,d,k',z⟩ := y
  rw [List.append_assoc]
  exact ((q.bind z (by rw [List.length_append] at ad;omega)).more d k').rich

theorem Bound.rich (y : Bound n l (k::j::L) S) : Rich l S := by
  obtain ⟨_,_,A,D,rfl,d,k',z⟩ := y
  exact k'.receive (by simp) d z

#print axioms levels.source
#print axioms Allows.bind
#print axioms bound_usable
#print axioms Bound.extend
#print axioms Bound.rich
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
