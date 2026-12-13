import LogicUnity.Lanes.AstraA7.OrbitStem
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {w v u : World} {x : w.Ctx} {y : v.Ctx} {z : u.Ctx}

/-- Projection back to a world with fewer saved names. -/
structure Projects (w v : World) (R : w.Ctx → v.Ctx → Prop) : Prop where
  size : ∀ {x y}, R x y → w.top x ≤ v.top y
  real : ∀ {x y P}, R x y → v.real y P → w.real x P
  back : ∀ {x y y' f}, R x y → v.mor y y' f → ∃ x', w.mor x x' f ∧ R x' y'

def View (w : World) (x : w.Ctx) (v : World) (y : v.Ctx) :=
  ∃ R,Projects w v R ∧ R x y

theorem View.refl (w : World) (x) : View w x w x :=
  ⟨Eq,⟨by rintro _ _ rfl;exact le_rfl,by rintro _ _ _ rfl;exact id,
    by rintro _ _ _ _ rfl a;exact ⟨_,a,rfl⟩⟩,rfl⟩

theorem View.trans (a : View w x v y) (b : View v y u z) : View w x u z := by
  obtain ⟨R,r,h⟩ := a
  obtain ⟨S,s,k⟩ := b
  refine ⟨fun x z=>∃ y,R x y ∧ S y z,⟨?_,?_,?_⟩,y,h,k⟩
  · rintro _ _ ⟨_,i,j⟩;exact (r.size i).trans (s.size j)
  · rintro _ _ _ ⟨_,i,j⟩ l;exact r.real i (s.real j l)
  rintro _ _ _ _ ⟨_,i,j⟩ l
  obtain ⟨_,t,b⟩ := s.back j l
  obtain ⟨_,q,a⟩ := r.back i t
  exact ⟨_,q,_,a,b⟩

theorem View.back {y' : v.Ctx} (a : View w x v y) (b : v.mor y y' f) :
    ∃ x',w.mor x x' f ∧ View w x' v y' := by
  obtain ⟨R,r,h⟩ := a
  obtain ⟨_,i,j⟩ := r.back h b
  exact ⟨_,i,R,r,j⟩

theorem View.size (a : View w x v y) : w.top x ≤ v.top y := by
  obtain ⟨_,r,h⟩ := a
  exact r.size h

theorem View.real (a : View w x v y) (b : v.real y P) : w.real x P := by
  obtain ⟨_,r,h⟩ := a
  exact r.real h b

def Project (w v : World) : Check w := fun x h b D =>
  ∀ y, View w x v y → v.top y<h → Red v y h b D

theorem View.moves (a : View w x v y) (k : Moves w (Project w v) x h b D) :
    Block v y h b D := by
  refine ⟨k.1,fun z f t=>?_⟩
  obtain ⟨_,m,e⟩ := a.back t.rel
  have q := k.2 _ f ⟨t.toTail,m,e.size.trans_lt t.pos,t.lt⟩
  exact ⟨q.1,q.2 _ e t.pos⟩

theorem project_rules (w v : World) : Rules w (Project w v) := by
  constructor
  · exact fun _ _ _ _ _ _ A r=>r.1 _ _ _
  intro x h b D e y a hi
  apply Red.step
  intro U ctx ad l s
  obtain ⟨q,t,k⟩ := e _ (a.real ctx) ad l s
  refine ⟨_,t,fun m=>?_⟩
  obtain ⟨_,_,r,d⟩ := k m
  exact ⟨_,_,r,a.moves d⟩

theorem View.block (a : View w x v y) (k : Block w x h b D) : Block v y h b D :=
  a.moves ⟨k.1,fun _ _ t=>⟨(k.2 _ _ t).1,(k.2 _ _ t).2 _ (project_rules w v)⟩⟩

#print axioms View.refl
#print axioms View.trans
#print axioms View.back
#print axioms View.size
#print axioms View.real
#print axioms View.moves
#print axioms project_rules
#print axioms View.block
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
