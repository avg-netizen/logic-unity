import LogicUnity.Lanes.AstraA7.ParamWorld
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {w : World} {x y z : w.Ctx}

/-- New level whose receiver already acts in the preceding world. -/
structure Level (w : World) where
  prev : w.Ctx
  h : ℕ
  b : ℕ
  c : ℕ
  hh : w.top prev<h
  hb : h<b
  bc : b<c

def Level.real (l : Level w) (V : Pat) :=
  ∃ U D, w.real l.prev U ∧ U.length+1=l.b ∧ l.b+D.length=l.c ∧
    Block w l.prev l.h l.b D ∧ U++D <+: V

def World.push (w : World) : World where
  Ctx := Level w
  top l := l.c
  real := Level.real
  mor x y f := w.mor x.prev y.prev f ∧ f x.h=y.h ∧ f x.b=y.b ∧ f x.c=y.c
  high l := by have := w.high l.prev;have := l.hh;have := l.hb;have := l.bc;omega
  fix := by
    intro l f eq
    have := l.hh;have := l.hb;have := l.bc
    exact ⟨w.fix (fun _ u=>eq _ (by omega)),eq _ (by omega),eq _ (by omega),eq _ le_rfl⟩
  comp := by
    rintro l m n f g ⟨r,i,j,k⟩ ⟨s,a,b,c⟩
    exact ⟨w.comp r s,by simp [i,a],by simp [j,b],by simp [k,c]⟩

def Lift (w : World) : Check w := fun x i j E =>
  ∀ l : Level w,l.prev=x → l.c< i → Red w.push l i j E

theorem Moves.lift (l : Level w) (e : l.prev=x) (_ci : l.c< i) (q : Moves w (Lift w) x i j E) :
    Block w.push l i j E := by
  subst x
  refine ⟨q.1,?_⟩
  intro m f a
  change Level w at m
  have u : m.c<f i := a.pos
  have r : Map w l.prev m.prev i j f :=
    ⟨a.toMove,a.rel.1,by have := m.hh;have := m.hb;have := m.bc;omega,a.lt⟩
  exact ⟨(q.2 _ _ r).1,(q.2 _ _ r).2 m rfl u⟩

/-- Realizations must persist to longer prefixes. -/
def Persistent (w : World) := ∀ x U V,w.real x U → U <+: V → w.real x V

theorem push_persistent (w : World) : Persistent w.push := by
  rintro x U V ⟨Y,D,z,a,b,d,p⟩ l
  exact ⟨Y,D,z,a,b,d,p.trans l⟩

theorem lift_rules (per : Persistent w) : Rules w (Lift w) := by
  constructor
  · intro x i j l _ _ A r
    exact r.1 _ _ _
  intro x i j D step l e ci
  subst x
  apply Red.step
  rintro V ⟨U,B,r,_,_,_,p⟩ ad v s
  obtain ⟨q,t,k⟩ := step V (per _ _ _ r ((List.prefix_append ..).trans p)) ad v s
  refine ⟨_,t,fun m=>?_⟩
  obtain ⟨E,n,a,g⟩ := k m
  exact ⟨E,n,a,g.lift l rfl ci⟩

theorem weaken (per : Persistent w) (l : Level w) (ci : l.c< i)
    (q : Block w l.prev i j E) : Block w.push l i j E :=
  Moves.lift l rfl ci ⟨q.1,fun _ _ a=>⟨(q.2 _ _ a).1,(q.2 _ _ a).2 _ (lift_rules per)⟩⟩

#print axioms Moves.lift
#print axioms push_persistent
#print axioms lift_rules
#print axioms weaken
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
